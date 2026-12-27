import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2477523 : Store4 := (node (node (node (node (node (lf 155653) (lf 216195324652584968) (lf 5973401625) (lf 3326217)) (node (lf 1302663) (lf 531458844581478422) (lf 1859683) (lf 13422362631)) (node (lf 100615985504407) (lf 55531042054213) (lf 7315742821) (lf 109963377180726)) (node (lf 1297089471455674384) (lf 62128917192781) (lf 16980549861) (lf 17047347326))) (node (node (lf 4630814725) (lf 15771984035) (lf 123709622493337) (lf 3178801)) (node (lf 11879456909) (lf 12752076954) (lf 1099004218327990436) (lf 92369177608216)) (node (lf 119307280507017) (lf 1630279) (lf 69826572574823) (lf 14228652116)) (node (lf 8264866511433774596240) (lf 6107603027) (lf 17114783927) (lf 131956428636256))) (node (node (lf 1122439) (lf 16040452267) (lf 1567305453124927564) (lf 3342667)) (node (lf 12013723795) (lf 12819292335) (lf 7584145509) (lf 11275567144)) (node (lf 14698127515) (lf 972888033719779464) (lf 7584210993) (lf 15033983072)) (node (lf 335909) (lf 396363501956268052) (lf 572024230805094462) (lf 335909))) (node (node (lf 110511187435657) (lf 417827) (lf 140202699579551) (lf 3309935)) (node (lf 117108525703317) (lf 869299194036617376) (lf 925737) (lf 12886278184)) (node (lf 6375858207) (lf 6241755205) (lf 1007667) (lf 16913072200)) (node (lf 88859811084653856798556166) (lf 4353854988144777674774) (lf 141304358772929) (lf 88859811084653856798556166)))) (node (node (node (lf 1204357) (lf 97318121824393) (lf 48933972287513) (lf 3260687)) (node (lf 927837191354318982) (lf 9076653869361651925142) (lf 15504023779) (lf 14228185172)) (node (lf 118209782210711) (lf 97926681079912863791333380) (lf 139104127639781) (lf 117659958689846)) (node (lf 106113677910169) (lf 62128917192721) (lf 1040503) (lf 126458065109076))) (node (node (lf 10000375941) (lf 303117) (lf 1008925627905638552) (lf 3326271)) (node (lf 14026940553) (lf 69823216672799) (lf 7449927751) (lf 13087473688)) (node (lf 119309428007049) (lf 7896134315035445444742) (lf 132507192090855) (lf 15436611686)) (node (lf 6644097059) (lf 14430150867) (lf 1144050110474928310) (lf 131956697071716))) (node (node (lf 1122313) (lf 8781505959783715651750) (lf 69825498701915) (lf 3342685)) (node (lf 1220629) (lf 17114325151) (lf 925799) (lf 1597596)) (node (lf 88521223397525) (lf 876635) (lf 132507192107185) (lf 16107044931)) (node (lf 827429) (lf 119311307415701) (lf 141304358953183) (lf 827429))) (node (node (lf 7379382255801213173892) (lf 12282388643) (lf 9371950412022486253726) (lf 3219847)) (node (lf 1237015) (lf 9445602264933327044768) (lf 1925227) (lf 13892911144)) (node (lf 14966595743) (lf 15906480325) (lf 549504032302579762) (lf 14362001487)) (node (lf 100617059377319) (lf 9076770979996205891734) (lf 141303419248833) (lf 100617059377319)))) (node (node (node (lf 1335431) (lf 828759099802173604) (lf 5973286937) (lf 3277079)) (node (lf 2214731785) (lf 106115288719529) (lf 15504007331) (lf 15301640199)) (node (lf 18143619768341) (lf 125908377215173) (lf 139104127590605) (lf 131953610063926)) (node (lf 123705863938201) (lf 132506252353737) (lf 8523800679) (lf 123159664394326))) (node (node (lf 13221666949) (lf 7449468967) (lf 1794139) (lf 3211591)) (node (lf 1543675923) (lf 12953575599) (lf 61029808136231) (lf 116558433779736)) (node (lf 7969822186296669536392) (lf 44535120453701) (lf 140203907735727) (lf 13422362691)) (node (lf 11476983971) (lf 14430134419) (lf 140754468897004) (lf 16913317990))) (node (node (lf 79791760605864921497911300) (lf 132504104607919) (lf 105784551419033653416149022) (lf 3195235)) (node (lf 1677893637) (lf 106115691389105) (lf 843817) (lf 14362574934)) (node (lf 86321998758028) (lf 1925325) (lf 1085498367919390896) (lf 17047249022)) (node (lf 92370051022980) (lf 9002984002601856041108) (lf 1153061708850118846) (lf 92370051022980))) (node (node (lf 112159850864772) (lf 3355738132) (lf 436900847076180000) (lf 11275395112)) (node (lf 47832446984211) (lf 581699) (lf 4501501009324950700074) (lf 125355600674856)) (node (lf 12819095703) (lf 647239) (lf 2007219) (lf 15301640271)) (node (lf 127005875298467) (lf 53332287348821) (lf 3195139) (lf 127005875298467)))) (node (node (node (lf 873787397950718084) (lf 828759099802157192) (lf 123709622509769) (lf 3178785)) (node (lf 5436219409) (lf 101717040758936) (lf 486444291670442020) (lf 2064391)) (node (lf 396334361072533512) (lf 125908377182341) (lf 1135039063399416012) (lf 1597632)) (node (lf 106113677861009) (lf 8265082710607389065360) (lf 7986798647) (lf 16913186902))) (node (node (lf 73735) (lf 12819243183) (lf 14698569883) (lf 3162443)) (node (lf 10134659219) (lf 106115691372703) (lf 1071983720075411622) (lf 126454038577176)) (node (lf 10671595675) (lf 114912455614661) (lf 9372026984762365821102) (lf 14228676692)) (node (lf 1351717) (lf 51132995624981) (lf 2089087) (lf 17047715966))) (node (node (lf 92919001325701) (lf 132504104607889) (lf 140202833862871) (lf 3195245)) (node (lf 86321931657363) (lf 141300197744801) (lf 7584129065) (lf 16107405424)) (node (lf 4228128799) (lf 1925315) (lf 974931) (lf 123158724870216)) (node (lf 30239724216359) (lf 47834326425623) (lf 141304359002353) (lf 30239724216359))) (node (node (lf 9961593105864873607174) (lf 279253416822489110) (lf 1013431976446263456) (lf 1572999)) (node (lf 84023517546408279781031942) (lf 1630403) (lf 16040943787) (lf 139649252048936)) (node (lf 1318945) (lf 1695943) (lf 1859795) (lf 16107823216)) (node (lf 8486322021408760414342) (lf 53332287348809) (lf 3285391) (lf 8486322021408760414342))))) (node (node (node (node (lf 286725) (lf 97318121824421) (lf 6510288981) (lf 3162383)) (node (lf 1433735) (lf 105015642742935) (lf 7181475939) (lf 13422878792)) (node (lf 118208171548823) (lf 46734143692805) (lf 13429734148749317144652) (lf 12214460470)) (node (lf 88521357631641) (lf 53331750395921) (lf 16980549845) (lf 117661971955796))) (node (node (lf 10000343173) (lf 128654538793122) (lf 119311307448473) (lf 3211583)) (node (lf 14026940557) (lf 11946770586) (lf 9003074083391570215076) (lf 100065759117336)) (node (lf 101715094446217) (lf 56630687899719) (lf 69826572574767) (lf 14362869846)) (node (lf 8265006124671624741008) (lf 5704933395) (lf 16577781975) (lf 16913268832))) (node (node (lf 1237127) (lf 12819226791) (lf 1567303803656110156) (lf 3178845)) (node (lf 14161207443) (lf 12819292319) (lf 843877) (lf 12215091254)) (node (lf 14698143899) (lf 972891882211819656) (lf 508967238280806448) (lf 15301640259)) (node (lf 2751766533) (lf 414379549934518292) (lf 572024230804963390) (lf 2751766533))) (node (node (lf 110512261177481) (lf 417811) (lf 8265145767599913156766) (lf 3342703)) (node (lf 117108257235077) (lf 1153027620231119024) (lf 7583899689) (lf 13087604776)) (node (lf 10805829787) (lf 7315628109) (lf 811091) (lf 139651399532616)) (node (lf 96218610196643) (lf 9076798002144061571270) (lf 141304224686305) (lf 96218610196643)))) (node (node (node (lf 1335429) (lf 101716168335497) (lf 5973385241) (lf 3293455)) (node (lf 1187857) (lf 9076626847213796245654) (lf 15772459235) (lf 14362402902)) (node (lf 6715326495144419672198) (lf 117111747322053) (lf 139104396091621) (lf 123157516910646)) (node (lf 123708011454623) (lf 132505178579145) (lf 974951) (lf 131955623329876))) (node (node (lf 11074117765) (lf 892965) (lf 977398781112287384) (lf 3350935)) (node (lf 11879587985) (lf 1432179319744348190) (lf 7449927719) (lf 109961363914776)) (node (lf 6789122479188201341064) (lf 8486430125394151096454) (lf 132507192090799) (lf 16107700336)) (node (lf 6644129827) (lf 14698586323) (lf 8523833451) (lf 16913301604))) (node (node (lf 22541666230281) (lf 11216124826914795094032) (lf 69825498701911) (lf 3277151)) (node (lf 1677893651) (lf 140200551833775) (lf 7584145481) (lf 13423050824)) (node (lf 86322065875085) (lf 12175328519692063703106) (lf 132507057660081) (lf 16107724912)) (node (lf 6778298373) (lf 1098997070630109380) (lf 141304358887647) (lf 6778298373))) (node (node (lf 7379454313395251101828) (lf 12282388627) (lf 1843297) (lf 10201653272)) (node (lf 30238247673875) (lf 1153027619828400288) (lf 7449976939) (lf 116559507521576)) (node (lf 10671579287) (lf 13758931085) (lf 2023669) (lf 14362992726)) (node (lf 127005338443943) (lf 9076798002144061472918) (lf 1157564759124345056) (lf 127005338443943)))) (node (node (node (lf 1335443) (lf 792726454291169416) (lf 123709622509781) (lf 3326231)) (node (lf 5435957257) (lf 106115288719513) (lf 15772442787) (lf 15301927012)) (node (lf 396334361072549908) (lf 117111478853765) (lf 9298240007368016167116) (lf 16912924726)) (node (lf 106113677893777) (lf 123709085524113) (lf 8523800663) (lf 125358687682646))) (node (node (lf 13221798021) (lf 7449600047) (lf 6376104027) (lf 3227975)) (node (lf 1812127763) (lf 12953575583) (lf 131407143297191) (lf 117657945423896)) (node (lf 7969822190145161576584) (lf 4899528773) (lf 140203773485287) (lf 13423370312)) (node (lf 12013854883) (lf 14698569875) (lf 17181942004) (lf 139653412798566))) (node (node (lf 84122371432581) (lf 106114751733905) (lf 123710025195735) (lf 3211625)) (node (lf 46730922074117) (lf 106115691389089) (lf 6912811049) (lf 15033663584)) (node (lf 87971467526284) (lf 1794255) (lf 1153054011731607728) (lf 13422420040)) (node (lf 125355399856260) (lf 1098995421161226388) (lf 1153061708849987774) (lf 125355399856260))) (node (node (lf 112160656171140) (lf 1499191) (lf 436900846807679008) (lf 12214255623)) (node (lf 47832447049751) (lf 680003) (lf 16040960235) (lf 126455112319016)) (node (lf 14966579351) (lf 778319) (lf 2023651) (lf 15302516836)) (node (lf 127005875364007) (lf 48934106603593) (lf 3227907) (lf 127005875364007)))) (node (node (node (lf 1409359877) (lf 1400875) (lf 123709622509721) (lf 3277089)) (node (lf 2951695242168969035784) (lf 12013887643) (lf 1099008066820260036) (lf 2064519)) (node (lf 101715094462613) (lf 7822338331541218279556) (lf 1135039063399366860) (lf 13423345736)) (node (lf 123705863905425) (lf 8855446076609906966672) (lf 7986667575) (lf 139652339056726))) (node (node (lf 188423) (lf 16040468655) (lf 122060489244826) (lf 3195211)) (node (lf 10403094675) (lf 140200686117047) (lf 1108012517094375590) (lf 131951596797976)) (node (lf 120407194837147) (lf 119310502125765) (lf 9372022478413690945710) (lf 14362001475)) (node (lf 2751766563) (lf 51132995510293) (lf 69827243663423) (lf 2751766563))) (node (node (lf 110511187370117) (lf 1080961229026295952) (lf 140202833862815) (lf 3211631)) (node (lf 117108257235091) (lf 141300197695665) (lf 827465) (lf 2064540)) (node (lf 6375612447) (lf 1925339) (lf 974899) (lf 125357748158536)) (node (lf 56628540153895) (lf 4353854988144777773126) (lf 141304359002337) (lf 56628540153895))) (node (node (lf 1187975) (lf 531458844581576742) (lf 1153045214564909216) (lf 1597447)) (node (lf 87421443301523) (lf 1728707) (lf 15772442795) (lf 12886392886)) (node (lf 53328528793625) (lf 1827023) (lf 1859763) (lf 2064463)) (node (lf 8486322024707295297670) (lf 6510288983) (lf 3326211) (lf 8486322024707295297670))))) (node (node (node (node (lf 9518817198302440767492) (lf 101716168335525) (lf 53332287332377) (lf 3211535)) (node (lf 1433759) (lf 7010591510958326464662) (lf 6778806307) (lf 1105999)) (node (lf 118209782161559) (lf 46734412128261) (lf 132507057873125) (lf 13893025846)) (node (lf 106113677910173) (lf 62128917192777) (lf 16443547861) (lf 123159530176596))) (node (node (lf 11074084997) (lf 352293) (lf 123709622395033) (lf 3244351)) (node (lf 10805715081) (lf 1564735) (lf 1099008066820014244) (lf 12886147096)) (node (lf 119309428007061) (lf 98531217785703672605851654) (lf 69826438324327) (lf 15033958496)) (node (lf 1335331) (lf 6107619411) (lf 16577781943) (lf 139653010145376))) (node (node (lf 1368199) (lf 16040452263) (lf 1826911) (lf 3195229)) (node (lf 14161240211) (lf 17114325175) (lf 6913040457) (lf 1573020)) (node (lf 14698111123) (lf 972891882211803272) (lf 141303419363565) (lf 15302418532)) (node (lf 6778331173) (lf 119311307530437) (lf 572024230268092478) (lf 6778331173))) (node (node (lf 110512261243017) (lf 3691405331) (lf 9371954918371161129118) (lf 3252619)) (node (lf 117108525670533) (lf 1153027620231119008) (lf 598057) (lf 109962437656616)) (node (lf 10805829783) (lf 14027432133) (lf 811059) (lf 14227767375)) (node (lf 100616656707747) (lf 8191327264458147414166) (lf 141304224686273) (lf 100616656707747)))) (node (node (node (lf 1597573) (lf 97318121808009) (lf 6510288969) (lf 3326223)) (node (lf 2214731789) (lf 9076653869361651826838) (lf 15369789603) (lf 15033171975)) (node (lf 7895918115861830975622) (lf 125907840344261) (lf 132507057823949) (lf 125356540198966)) (node (lf 88521223381137) (lf 114912724066449) (lf 974935) (lf 16913170516))) (node (node (lf 13221601413) (lf 486415150853947404) (lf 1008925627905540248) (lf 3178821)) (node (lf 14027202705) (lf 1432213954964602910) (lf 6912794663) (lf 10201194520)) (node (lf 7969714099905612644488) (lf 8486466157489704943750) (lf 140203907735783) (lf 2064576)) (node (lf 11208532131) (lf 14295916691) (lf 8523833435) (lf 139653278580836))) (node (node (lf 40133852274697) (lf 106114751783081) (lf 53332690001951) (lf 3293535)) (node (lf 46730922074131) (lf 140200551833759) (lf 7584145449) (lf 1278031)) (node (lf 87971467575444) (lf 1679555) (lf 1153054011731837136) (lf 2064451)) (node (lf 125905424130211) (lf 972894631594852500) (lf 141304358887615) (lf 125905424130211))) (node (node (lf 86321394720901) (lf 1466531) (lf 53332690051105) (lf 1277959)) (node (lf 30238650343447) (lf 1597507) (lf 7449960547) (lf 117659019165736)) (node (lf 12819095707) (lf 15906480269) (lf 2007267) (lf 15033172047)) (node (lf 127005875314855) (lf 9076798001593970114710) (lf 1157564758318907584) (lf 127005875314855)))) (node (node (node (lf 1597587) (lf 828755251310133384) (lf 119311441764553) (lf 3195163)) (node (lf 3288604689) (lf 101717107875993) (lf 8634112179769926238370) (lf 15436144742)) (node (lf 396330512580509704) (lf 125907571875973) (lf 1135039063399416036) (lf 139650191573046)) (node (lf 123705863938193) (lf 132505178546321) (lf 8523800631) (lf 126458199326806))) (node (node (lf 7231862348606289805445) (lf 11879702699) (lf 14967070931) (lf 3293511)) (node (lf 3422740499) (lf 17114341567) (lf 1108016365720846534) (lf 123155503644696)) (node (lf 7969822190145161560200) (lf 40136939708425) (lf 140203773452463) (lf 1597519)) (node (lf 15235113123) (lf 8043744303020015894674) (lf 17181941996) (lf 16913399920))) (node (node (lf 92918464454789) (lf 132504104607913) (lf 140202833862875) (lf 3228009)) (node (lf 5704458261) (lf 141300197744825) (lf 925797) (lf 15302099044)) (node (lf 2214846491) (lf 1925327) (lf 1153054011597390000) (lf 116561655005256)) (node (lf 1368103) (lf 1098997070629994644) (lf 1153061708313116862) (lf 1368103))) (node (node (lf 253969) (lf 34638307680279) (lf 123710025179297) (lf 12214919222)) (node (lf 84022336846697872777953286) (lf 811075) (lf 15906726115) (lf 131952670539816)) (node (lf 14966841503) (lf 909391) (lf 2023635) (lf 15436734566)) (node (lf 6715398561535624495238) (lf 5973401685) (lf 3252619) (lf 6715398561535624495238)))) (node (node (node (lf 2483101701) (lf 11745452195) (lf 119311441666201) (lf 3211559)) (node (lf 9731940489) (lf 12752142506) (lf 1099008066820260004) (lf 17046757502)) (node (lf 88520954929289) (lf 8412634141899923931268) (lf 1957999) (lf 1572943)) (node (lf 123708011454617) (lf 1728595) (lf 17114783975) (lf 125359358771296))) (node (node (lf 319495) (lf 11745452199) (lf 53332555817045) (lf 3244363)) (node (lf 12013707411) (lf 140200686117039) (lf 1108016365720617126) (lf 16912678936)) (node (lf 10537361555) (lf 972891882211819716) (lf 1974385) (lf 14362894422)) (node (lf 303139) (lf 414379549934633028) (lf 69827243532351) (lf 303139))) (node (node (lf 110512261111941) (lf 1466419) (lf 140202699612375) (lf 3244399)) (node (lf 117108525670547) (lf 141300197695649) (lf 827433) (lf 17046929534)) (node (lf 4228112407) (lf 1053962173398220994) (lf 1007715) (lf 126457259802696)) (node (lf 56628540137507) (lf 4353854988144777773078) (lf 141304359002305) (lf 56628540137507))) (node (node (lf 1302673) (lf 531458844581576726) (lf 1153045214564843680) (lf 1105987)) (node (lf 100615582834835) (lf 1859779) (lf 1071986469458690218) (lf 12214362166)) (node (lf 53328528744465) (lf 1958095) (lf 1728691) (lf 2064591)) (node (lf 1384489) (lf 53332287348761) (lf 3350935) (lf 1384489))))) (node (node (node (node (lf 1106053) (lf 92919941079177) (lf 5973385289) (lf 3244303)) (node (lf 1695919) (lf 9076653869361651925158) (lf 106993846205060452603936802) (lf 1695879)) (node (lf 118209782145171) (lf 55531042021381) (lf 139104396091627) (lf 116560447045686)) (node (lf 123705863954589) (lf 53331750363153) (lf 2023543) (lf 125358553464916))) (node (node (lf 13221568645) (lf 401445) (lf 1008925627905638600) (lf 3277119)) (node (lf 11879456905) (lf 69823216672815) (lf 1892455) (lf 10201096216)) (node (lf 119309428072601) (lf 127008023060679) (lf 110620845065368920025317422) (lf 15302393956)) (node (lf 2617548835) (lf 5839151123) (lf 16577650871) (lf 126459138850916))) (node (node (lf 1630343) (lf 16040583343) (lf 53332690034775) (lf 3277149)) (node (lf 7748434236364146507923) (lf 17114325167) (lf 6913040425) (lf 1278019)) (node (lf 981871590655615122) (lf 876621) (lf 132507192107217) (lf 15436636262)) (node (lf 303109) (lf 119311307530389) (lf 572022031244836926) (lf 303109))) (node (node (lf 6198790635083801870468) (lf 1499315) (lf 9371954918370892693662) (lf 3187075)) (node (lf 954846693886673028) (lf 1153027620231053472) (lf 13282160192310947151912) (lf 11274936360)) (node (lf 12819112095) (lf 15906513101) (lf 679987) (lf 14228774996)) (node (lf 127004935774371) (lf 9076798002144061571222) (lf 141304224555201) (lf 127004935774371)))) (node (node (node (lf 1204359) (lf 6789194545579406164104) (lf 6510288921) (lf 3211543)) (node (lf 5435957261) (lf 9076653868811560468630) (lf 15772475619) (lf 15033491552)) (node (lf 1253401) (lf 112713432342661) (lf 139104396091597) (lf 126456051843126)) (node (lf 106113677893785) (lf 132506252353741) (lf 974903) (lf 139652204838996))) (node (node (lf 11074183301) (lf 4228243495) (lf 1008925627771322520) (lf 3195205)) (node (lf 7674638256168252833928) (lf 12953575607) (lf 61029808365639) (lf 13892780056)) (node (lf 7969822190145161576596) (lf 1646665) (lf 132507192058031) (lf 17047224446)) (node (lf 11476967587) (lf 14698602707) (lf 140754468897004) (lf 131956831289446))) (node (node (lf 40134926082057) (lf 132503030849705) (lf 69825498701855) (lf 3318163)) (node (lf 5704425491) (lf 9371810785588483047582) (lf 843849) (lf 14228357204)) (node (lf 87971467575436) (lf 1794253) (lf 1153054011731837104) (lf 2064579)) (node (lf 125905424130181) (lf 1098997070630109332) (lf 1153061708850118878) (lf 125905424130181))) (node (node (lf 112710479126669) (lf 1466515) (lf 436900847076180048) (lf 1278087)) (node (lf 47832447000599) (lf 565315) (lf 7449960491) (lf 123156577386536)) (node (lf 14966579355) (lf 663631) (lf 2007251) (lf 15034081376)) (node (lf 127005338427555) (lf 1777753) (lf 3187075) (lf 127005338427555)))) (node (node (node (lf 1597603) (lf 828759099802173576) (lf 119311441764505) (lf 3326235)) (node (lf 5436088337) (lf 106115288604825) (lf 1876069) (lf 16107233392)) (node (lf 396334361072549896) (lf 125908377247941) (lf 1080994218402152652) (lf 1572931)) (node (lf 123708011454621) (lf 132506252353681) (lf 7986798679) (lf 131955757547606))) (node (node (lf 1105927) (lf 11879702695) (lf 14967070875) (lf 3342663)) (node (lf 3025491222364862709779) (lf 106115691372719) (lf 1108016365720846502) (lf 125354526933016)) (node (lf 155037179559963) (lf 3246987285079943315464) (lf 8855513644349823500462) (lf 14227767363)) (node (lf 8338730055520019054755) (lf 1744981) (lf 16980541676) (lf 139654083887216))) (node (node (lf 110510650499205) (lf 132503030800529) (lf 123710025195679) (lf 3178861)) (node (lf 5704425477) (lf 141300197744817) (lf 7584129097) (lf 15436316774)) (node (lf 2214846487) (lf 1794243) (lf 1007735) (lf 117661166649416)) (node (lf 30239321546787) (lf 1761367) (lf 1148553160883421374) (lf 30239321546787))) (node (node (lf 385055) (lf 34638307581975) (lf 1153045214564909264) (lf 1572871)) (node (lf 84023517438318590189256710) (lf 1614019) (lf 15906726059) (lf 16912810024)) (node (lf 8191210140627843104918) (lf 1712335) (lf 2023603) (lf 16107044943)) (node (lf 8486285992611741450374) (lf 48934106603545) (lf 3260675) (lf 8486285992611741450374)))) (node (node (node (lf 4630585349) (lf 15772016811) (lf 123709622493385) (lf 3309863)) (node (lf 10805715085) (lf 12752142490) (lf 1062975421309026468) (lf 10470227992)) (node (lf 119307817394327) (lf 8412670172895966150788) (lf 69826572574827) (lf 1695936)) (node (lf 123708011454609) (lf 5839167571) (lf 17114783959) (lf 126458870415456))) (node (node (lf 581639) (lf 12819226795) (lf 53332555767885) (lf 3260747)) (node (lf 10403111059) (lf 140200686117023) (lf 9076870067985174806694) (lf 139648178307096)) (node (lf 120407060603027) (lf 936859236700815496) (lf 7584211053) (lf 15033172035)) (node (lf 6778298403) (lf 414379549934632980) (lf 572024230805094494) (lf 6778298403))) (node (node (lf 92919001391241) (lf 450611) (lf 122610245099679) (lf 3285391)) (node (lf 86321931657349) (lf 141300197630113) (lf 925769) (lf 100066832859176)) (node (lf 6375596055) (lf 6241787981) (lf 1007699) (lf 131954818023496)) (node (lf 56628540203047) (lf 4353827965996922093590) (lf 141304358904001) (lf 56628540203047))) (node (node (lf 1433745) (lf 531454995955236886) (lf 1153045214162190496) (lf 1597575)) (node (lf 118207768879251) (lf 1613893) (lf 1941613) (lf 13087719478)) (node (lf 1297054836638023696) (lf 1712209) (lf 1108019663920054450) (lf 17046683727)) (node (lf 22542605918217) (lf 5973401673) (lf 3178761) (lf 22542605918217))))))
set_option maxRecDepth 524288 in
private def p2477523 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142192c03f064903e601d80f881ef00ec07b491d858a247231cc37d0c7120962c2882491270dec449488d8b06223218dc2f7063501ae020806a80cf01040334069808201a21ccc37707310e6e1bb839a821b010c086410b8086042a3ebc23d0fad07de02281f68a6f0df429b41f5808a07d20fdc04503f511961bd8464876b0bec1da431d85ee0c7229cc37d0a71125617e849488d30dec234446386f6118a233c37b08cd0cb617c832c86530be4194453b86fa14ea0fcc04503f10cae17c832a91c70904471486586f6219248fc5a3064e12d2463c39f01de0f72434c327118d182630480788c1f0014434860e923b16842eb45f18be2001248dc5210b81246626e84e10f51245e06487ce922b15c43064239824a11ea055c0ab0471244e26a8726922304f414f463b888a170a1a5c34b0a4e18ec334865a8213169c0848288917f102c45f490f8086011434e85a1051d243615782e09217099c0218045050922fe06a88be921313cc27b890b0ba123f648488fc921715dc14e4909856a09442ef887102720a8414f857704da238c2e846198c3201e2198c46f06620f6a0bfc07902fe186630186670c31241e2d187e287d70ad42ce85330ba10f961f2857507d524162d1832707d5240e06a83be8c4f0ab431380788c13197c30448b58b1222d2480c40308161ad20edc25f03b523fe2c6858f0e110c7e17b831e91fb0ad417348fb8a5a154a47cc17905cd23de14b82ea91eb0e7c1fa83bc91e70a9414e48db83aa236a478c51d0aa523be07485c690770a241438101107523b60f4828691d7132426f875c8f6716243d948e985720adc04448e78392070437847db8fb6139426786f28fb71f6c372480b84a6202a166c2cb059a0222252c1050265127e252856d093d23961cf83de912b017444a48d38912234a1f3c0e9088a0f9a471c4f9044523862b5856d03d614bc25b48df80c6085a43bc56b0ada21da46ec3a5088e0f6a46dc2a504f5236606a817e91af019410b48d581d60452469c59d0a5a12d2468c59d092215fa467c56f0b65203e148880e919b0fa41f583af08c91906320834a9197097c13f481185160a24121881087ab15e425f411981aa04621e6c3cd0ade0f52464c3010781231e0328340918b157c1df48c381da03ac2fa48c1838a1f3a45fc2710ace0efa45ec0ef0b3609f2302c60500f122ee0f6828691730e7c1df48b7820e0a2a45ac58f0e2918f631e834a916711b408948b1831e054a3d9c58b0f6522be0828295051122b606a83c09157035413848a9831e16d4453c36d02a5229612a855491470474107463f83ca0a1a2fcc34b0bf218fa450c3150941227e44581cf042a12742508369004e0c6a44ec4890b461fea0edc59903b5226e01d803d04fd226613382af053d225e0cc8253052e0ba2313c6090cbe189a44ac1cf0429224e0b4889181560222447c317079522361d583d2904b1224412488b8b0a073c18c84a09113141c2a648878a52123c25a488588a60ebc1f1488382020222440c25f04f921fe0e9821290fb093c04447bf8b0a1efa43dc50510f3122c24d487783da12ea43ac0e307a121ce17f87f090e30964128808890df0e540444639815608ec04445ef8bde18e41a5486d820a0c9c1f4486b8a42112c2ab48698cd217c2433c4f30a72091c120829c90cb05bc21b84648b8f0e7c1ee45c58ace0f022abc5c70aae1712431c55b0ac2170a0c8c18f03221c92430c24d05c2217e121821690bb0c4424d485b8bba16c242cc32707d9215e31d834a85930b1c16448558e4e142c395485388b2167c2e9485181c2160c1d483ce909f099c426c13905860a7a40bc2b1102d212e22585c2906f0a7c1518167106d21262b585b2908f0b14144484583d20b0414248438af20f3a420c2bd057e022241fc217035a086241ec2af051120ee0f480889073093c10b4837847e022241ac3690b5d20ce0f68214906314b42e8482f853e20b62b885b290570c9c2d183e890530bac0b382e2904f1614412c3110941208e0f282690515208615d85a10ba1207e00c881d85ee0be41a0481b8b1e206612f827a902f0acc044480f83d2203c15b88158aee0a32409c1e504d20a1211cc2391023059c044480f856e0a12406c24d03d2085a405c24d0111202610c8217035a074a403c2b5053d201615a85d290070eac1e7480186860d041b2831e8fff160c2d947f38b0a15e424687f307a11ff61cf83c08ff70c9c25d46158cd218523fcc42301b604c239cc73900311fde1c883428feb1a243b380888fe7036c00c47f1873e0fd41e047ef8bb61c923f6c727033a1e723f5c425033a04ca3f4c2550aa5051e0b781468fcf01e41a586050cd218ea1e2c579078a12823f2c3a907d11f8e24484b68fc305b421d47df87520f8a3eec0db075a0f3a3edc4d10eb91f6603c80510c06199c2ff460d82720a7a2fec0790bfa18323ebc1b103f51f560c5819f0111076e0ed827a8fa70bfc1e047d184ae017c10b43b3876615fa2fac00500f217c433486048be700142fa85f28f9f097c13847cd8a1616ba3e5c005069617cc332863c8f93066417545fb800a17f42fd42c9859202223e3c1ed042d0d661ac80188f8b166c07783fd07bd1f0e1ee856704f91f061fd840f0d651efe18883ca8f7b1ef43d384c90f511ef626a84c30f5d1eee38684d50e21) (ReplayFast.packedGroup 6 0x9a40f8828a939b04bc0118132804f009c18f48b784d20be2053c211014e0852448c26b116d205624481cf039a0be425d4285902a0a120b1c163112112f62d18327097926ce0e086de890b26cc13f448389061212146c29704a60934474808902020a324e5c1050b4e105c3f249c98b3a2722441c5a5110520c64db859d106221c415e886e939314d415e85d090670a5441949c78b0616ba4e2c5d90b3a20c24e1c1bf0be527062448581093526ee0c989ba937f14a4247891e937b14a424784b681f703ec09549bb830a022247dc489113a25dc48f486f91f626dc43749b9831e23da4d3c2bb0b420b9417189a70c7125f6193897c90bb161442e49b78a5a16742e781750ba1024e049809108e526d628f85428beb097c45e41d986460f820ebc1d903ae17d24d9c1ff022926c60b9810a935f06e425049ad8b2a12ec0ea8818935703841e649a98aea0f424d3c1690ba51f9e291851f0fcd2696011802f042902c605880f493470c9446e49a184d216940f8828e870b0e14239499f87d20f8c0b980b9021526761f283e9119a15f40ba81089323264424d49998b5626624cdc39f07b526662d687e6932f038c1e88027026126562d685be90eb0c4c43a49278712249a1fec0ef07fa22f42b383dc93270c841f0499180660c6a4c7c19304a60baa4c6c4890975262e21183d0930f08f44c34989839609c24c3c1b1044521f612b887c907b099c41e49858c6618f24c1c0e1079d2606018831c92ff15842e04883852623a4143828903e6220a4bec5a7020a1f92110c221036d25ee2c28311094215b42bc83d092f3164c22585be927f164c1ed893f0b7d25de12281f492eb041c1d8882a8ffb0fdc3fe48b987ee22e24b9c56f093525c63ac83270f210e8e1d183c082bf055c0af8470890b18f424285f2929318bc4ac89490fcd25be2d2849103e212da4b6c4110ea925ae28f85c09137226c33949698912127242cc5a310b1259e1df87ca8947123425147678efa005c00680150d511cce3b387328f9b16043e6492d92c624b24b2c9290a1e1caa4b1c50b0a2225863bc8017001a005400c492d8f521dcc2878017001a24b24afc58d0b8d257636c850b0da9256e0e2827092b30aa4153860492af05740894249877e11020fcc1f904911e962ee85e70f491fbe3f7872e92ab0bec17e857e8c870dbc1b9847287030e0421f846e877f0efc1b083c0888317e4323844088a30e842fb86090c86192c228839f0fe20efc1b0844092a7179c2f287a092a30e84228494f85e60bbc1e049398b4624e24a6c76d0bc61dda316c60f0e5e1764395460f8bba17943db44338b0216da1d0c3a108660efa07cc60f01f118662fb86050c5a17c41d183bf07820d8418441818c3206024a5c37506e616fa4a4c5230b811956374800d002e005432a49478016039a2c8c5210b2216fa4a2c3a1087a0efa4a1c30d0935250628485b68e67003439949298e3e24a249fc3210a3a12d249ec705002e003400a8686927712d425d82450a7124e61938489113a12d4122853903ea13cc0d6849c926f08ec29b4935887a10fc320484b8b26212a48dc591123524ce2e689318c660c920b6c16d02ea10ea1eac3d507d924be1d180eb016d24b600a865e92570e8c1df4929802e0054006867a924f0e043f34733802e1cca492c1d903ae230a491c4a1093a0da418d49218b3a14cc25a49118f3a137437741238426048c10848fd83aa09fc074812d041604ba176c2ed0c9e17d2421c56d1085215e1378910908b09bc1e680bb053d1f5e207840d0d551d46137826d06ad1d3e0a088988e97098413185f28e8f0da41e947458e6a0a7a3a0c267058a0a7239ec577053d1ce62b8857d07a512e625c857309791cd60a283568e67005433747198ae215f413682f707a51bfe2ef88fc8dc7166c42240198d2e0062364c68f0dfd1aa634d86e28d1319ac35446878cea1b2233dc6790cf519be34487388cd31a2c33446678d2a199a332c66f0cc9197e349865e8cb31a7432c46558ce21952328c6830ca10d76343835c8c9f1a14327462b806e18aa17cc04705f10bb633e82ec87f3091c1fc467f808a1f5a196c37906590ca61bc832886570de4195432586e20bc4192435d8cfe0d7200bc01706b90036006835c802b00541ae40198e96006237fc74100311b8e3a780188d531aa400c46c98dfe006233dc719003119a639e80188ccf1d1c00c46658d92006232fc745003119663a880188cab1b8c00c46518e660062327c735003118ae33d801886af0d5c00c42f985f20062176c2ed00310bee17d8018869b0d3400c42f785ee006217ec2fd003118a631586288c2f18ac30b46138c56184a300c62b0c0101e632780788c9b193c32646358c9e18d2002c65f0009191633286548c67199431942f58cd20bd2317c66910ad17c633485f08c1719a432c46078cd21912301c6690c5d17de33385f685eb194417a40798c1601e22fbc60300f117363038078800b17dc00243f98b9a13cc2a2853886630fe4198483b852a20ea461c03b1185231e133829c913f003444f434b86ea0d2a433c3f5117120761be88668fe70bf43f94801903a20023ecc0390fb121161fb88c68233102c08c480d84ce2112243c291101903d601d80f483c300f40f042f585ea121a184c2ef0611149e1ba852688a30dcc22840518072)) (q (ReplayFast.packedGroup 6 0x26c613786c8931f26c41f1471f87521c7a043c087131d26ee0438a3080d3021c034480b810e202a0b1c08702c50a36043828c8213021c0844487810e121a437c08710dd2676043899c935f021c4dd4831810e20c2441c087110521f6043887c801b021c0064015810e005200bc087002d23a604388e88157021c05542cd810e0b32164c0870591210604388408dff021c37f483b810e20ea408c0871021233604388cc90e3021c43847d5810e1f5241bc087106d205e04388168113021c044438d80ba0c3c4f0405780ae0c3c1c6834493032054108491d864e21da457c3cb00620f3a3c0c3cb079e20d44c0477d8912205444a8a008eeb12244a0893a8edf090429c476b817a09b4343471f882a1efa382c55b12b51ba61d7894e8d5f0294033451b86220f321afc47106be11ca1eac0e906fb099c145437b8ab2156c06a88ad04e20bfc4d74377860222b2043c91d010e1c7a1aac5a704ce22ba1a9c51f09e1021e3be837b06fa021c4fd8780810f021c1aa876b06a60a9415787051102206407481d507a90d560438355055e1c121aac08706aa0a941bb86af01de22021bbc77d0bce0dda1aac353010e0a943b7886b0eea0abc382881903aa146a043c0870aee0d4c1aa829d130e146c5194087810e1ba428d8774949b179c2d946e989920d4a1eac3d514650de62fd8636810f1ba41aa898706f2021c1be829d0af609b425a81fa8dd30d4c3748291149a28ca527c2910ff52936374837906fa07b4143857b097d290e152873c8dd3290c3744a4b86460f6a524c02d07a5291e07885f0923b0dec1be85890b1e24743c0423f847e0a7a1eac37906f60df41ea4a4583821f3a1bbc37706f6067423e4a4389c20d4a3e9c2870fa60a12520c293031e0b8251fc0c9118116462af8590947b0eb417d4a3b836207d23bcc5830b6d0d4e38f83530ef21df451cc5e50b6928de2b585b0946b0a4c2d38773820a20f21a9ca3506a613743b9435386a61fbc3be4a358dd21de451a871f0bca1df251ac77906ee0df43f4871e859f16e4167491d923a1c121eac5a307a928ce264877493f70ad42ee85d4931f263c40b89fa946327cc4ff8088945f246437a42818016004c08d80e684f30a042ad8278945b16940f889a102360a1a515c6eb09ba1e1a514c39f01de0f7a1f3c3e70b85136626384d90f5d289e18583ca944305340a8809f00e1283e15a829c941b0ac415049f58e0a27d40c98675102e27d43828675030a21c450789f5141a064c16e86750e0a20dc2b885b30e25287e2a983670a9d283650689f5143e0b742da8712943f27d433a8705030a21c4507ca2105c528360a08a0d127a143c3894a0d8a0e1c4a4faca0d13ea054c037814d0e26179450e8a1e93eb1c4c2f28a1d0b6a143c49e85b30b06142c3868a0d04b2283c4fa80e71372137436f4a2580e204ec0a74a0d8cea1c1440b8a0d0e25288e0a0814e941b19d438285e50b6a0b9c506887104da1832510c5e50e25287e0a0893c943b141c2da4a1b8b8608cc2df4a198562087c14e4a178a0a127250ac141053d284e27b829c9423064c0368152941f179400585b5141b17942878507127a05042d985711413282414f4a0b8a0e24f2502c1c3037617ca4e8c50d0a0a1d9a4b9c14102a1253e0a0843a929715e44b94949852e017c09549278b2a249a436c5a710d909960668264828b003c0a2449387522742110c493044124be02280470971146e1bc837d0971145628a83510a3518664a78618924f252c4a4445186e611423f3c25f11551f0e1ba87e686df0dbc493462b8b361f0a0ebc03d03ad0ff62cd83fc85db18ac17641f785ae07da44fc1cf140901a61488068890f0a4424348318bb220c2408c9ed1021225644a889e90db1074436402585220092132c265125d1c66137871887d717741f549f5801e282a4e8c58313a1276e2ef89da844309b411049438912250a4afc3f512bd22462d388909383169c4fa49638a1627024a0c58112811fbe28489628f4b1e943f74921891e2482196c04706590cae023832a8e8b1e04006874483ef0b6c11a8285036207da035c0a500d51d163c08017002a196221ac175086a119211fc2b1054606bc1114145828a09bc009800906b61d1411f82a294170514137801300120d6c3a28a0985460ac41114a07812e02542a14a05862a05ac1cd849e940707b42d2898c93bf094c4ea47fb855e099c14347d38b4e02fa034c5a503da0c9c3e984bb04a6093403447d383da1fec2bd857303da277a243c9fb131e23a2240c4810ac61f4c25040698af60422012c48703d20934034802504210ca6023832880d301fc0348486821323a408480889403029c034821493ff099c0f482c1050d27f62be83e293f70b8c172824d137527e60058023134a00c410c84a1046e12240fd49f78922079c25b49f58762041c1f649f3851605c414349f182ea0fb24f7c26b021927b60218045051527ae1088025042d18fe134863e82d7017418a833e817f02fc0b549df93be0a1c10b806311d127a602e89e7839e08621cdc367073527961b4831e93c7147425c49e1864e0d0211fc23f0445277e0208045042d277615782e293b70af429885d08c0b16544ac8605089e170a4ecc4f30a750fde1fb872293af019410c49d580c608620b5c16b0219274e07084230799274620983ce939f) (ReplayFast.packedGroup 6 0x49e1d5894e820f041c4268088820f16940f982c1051d031e09380a9831a2042053c3b1020e031c43289c080db12440364025804a0fac2c5858f0e1e029c35c85870152162c012872880af04f406340258b1e015c012871280df041435e405780ae01bc29981050e0a2982299c0250a65015e01280570ded02a6149877280df16343cc80258b1e00942c388b511fe029c35180570dbe19d437d85dd13920a5c4f1806f057e202c175406f912e293c2e94025916a0094054806e8e0b0b1445a463f820a105c4e5899705f10b2e2b8857b03da225452f406f916a0b14012806f020a015c53086e080df009402b88b50b1a1bb41658797058a163402b86ed03da0a542c38a61050e18fc07e857b0ae219a444a806989aa1e4a012c8b500ae163405385870d661a8435282bb10420a4435d890b004a01a435b84d70d55015e037858f0e261c142c6805700de0a4c3cc85870ee51c160378533814e1af21bdc581106901be45a80570bba163c03780a914c6137438640a985760a4c485837a80df25d445a80570bba27242c78589014e161c35182bb0a66174c0548461123a16cc2b88581121e1adc044870501921a7c4d7806e923b003400b891c92eb22d402b85dd0b1a029c47f86b305760a4c48589a680af28c402b80a70d4a1074490405780ae13743934057946222d4500858f0df6015c490c4e50e35015e082832710da25d444e890512420ebc02281f303e2118417d808900ae0032029c0df00a6063409643398bb20ce241ac50b1069280605386a4916b28042c480a70d7e16343cd88b5020a161c149883c94cb0a540f680ab131a09ac1454a61852a07b4142428d83da0a32527c461011127be12c855493d707b4146821693c706640c48088939b040c04448358912258c48f854d0a9e20d4056839892db105c428491d802a1a22469c12f026a040c02f8088916f003400a80170cbd1f1e43e87c690a702b42a7433991a6142c4b1832906722982036c1f1097500d60e7806d00691ece02981348ab7018404440ab80b20a540f68285051627144d280ab025512f602c89cd026202ac017820e871b075419089e28677036433d40a988ba174a053c58701520cec2c5858f0f66178405383eb0e1e11641c640a7867602a43d9855b021e029c2f08852814f17842c384bd11fd009614881ed112201a43be8815004a029c2b88108897b07b415d8291071a0a14143845b13dd0e3615d85d286ef102c4b6433b8676163c37d433b8e5a02a42ad8589021e1cbc2ed8a65116d02a62ad85870f66162c2c780a906761c3c15d82910c7e0ddc3d8837b8bba269a1bbc00f000e199a19dc0a90b1e156c2c3838d0e26161c2ad87b301520e3415a85dd1392163c33a88ff0b0e174c230880b01120b9c0c986c281531c942c587290e5a163c37d87b3021e156c45b80a90e420cec20785590e360ddc393848906f50cee2ad81ed0f66161c19384bd124212ec29a849104461d02054c7b301520cec2c58a690f610fae2c5858d0f290cee2c780a90f660cec53487128677161c2ad87b3015224742c783eb0676208453949c58af607b425d89eb04d50fae1d484890b0a222c4e287130cea17741f58a6b0afe1d4449e49c583da0aec1488a5f050d2476054855b0b0e23fc1c6c1ed149d0cee0f683a9082a24744ba832713f60f8c25d892108ba15ec2488955071a0032166c3cf06760f4a054c58f0b1a162c3d9855b0b0e1ca439186fb0e5a0ea40f685830b960b34395852d137a24bc4b780a8859b156c3d9872d0b0e162c394858f0df6163439181ed059a21fe26f871a8b9712244458a5f0afd0b362c183a9082a0c9c25e83e30b9616ca054c5d9059a173c12b845d0aa6287c054800d10fd0b2e296892f0b1a23fc3cc81ed0bb2271425c89b705960ca443e886e916f16342c588b694e729cc3d48a7d89b61d7a53dc2c504ce0a3a539c4df09aa1d6a52fc1ed04d6263245bc58711fe1e540f682c504ce22dc14f4a5983d20222513ca6d094122de05f828e8f67156c2c388b50f6607b45278a008c1f0ea420a8a2686f716041bd426b84d622da2adc60f0b121be452c855b0dee29cc53486eb01aa297a539c60f14b2162437c8a730ded01be037815290a70ad44294a79801a005400b866894ef005400680170d91297e47382708c1f297c3074a7589ca13743ad4a55801a0742307c60f14aa29642c587890b1e1c1c41084e10f1529ce2ee8a6294e327d43884a6d86320c5c1ae8015002e0bda52ac60f14aa29b453848218bbe14b44104a7189ba1eaa537c015002e00343334a6d94b229a62c18a6694ab183c2c7858d0b16161c2c28a690e261ec452a879894d329a452c4a6b8b0a14442d74a698bba16142d945338a662082533c5dd0b65183e2c4878f0b1229643dc85890b06138430785b2908f099c4234a65858a214a531c5810b652986296854c94b3296439086e114bf03542ad81c104e1296652c872c94bb0c4c1e64a558912295252dc0170ca129663708a590b161ca252cca010b1a160c2c485870e461384316872b0a5a173c22e85af12cb1cac283896494af17642d94a558752294e133857e94a31394270875e9467143c1c5854c946316343914a018b121cba4fdc043008e0fa2166c2cd0ba6174423085310111269e4d3882093c304e42314409835a07d21bbc40906ed))) (q (q (ReplayFast.packedGroup 6 0x1bec39183fb0896160c33c86770e2e1c7425e80b702f20e141af84730e560dfc1c383d301ae0aa415384cf0bfa2664394866312f2149c28e84db09d212e4393885514da079c0f583190aa21cd4449843a81af112c40c88811096155c0798231133102de00280b70d89033e1c18004814b001420b88510d89001639687210806203412f86770e2e1c74410810f000a0aa415380a508960e7c2e3858b01e207cc21f843d04861c9c06b84830ad216ac261863d09b624c2052c80d10421c8c00282a70552097c33c86770e2e1c7425e81fd021e184c39380d703921f3c0af80cf077610fc21e83b90986120c39485690932266426d84d509fe022c38d872b0b6e029447089cc82bf1c8c15382a90806097c33b871d03e611142de81a909b609fc38d80e902bd06a620188010e46097c33b871701ae136c38d81a90be2187426181e0835307740d487290ad2168c193839d07c5057e48284c30e5100162018005071a162a07bc1a703c100163918403110203a440c825f0cee1c5c38e810f1026184c38d87270392035c3e780cf000a0774052872881af035c4c44077819e0e8a002c5fb000a17c430880f700ee01d40af86050b5624d2419c37506e6155a410c721101a097c1f7810f0e3a1c5c33b8821084e1c8c197844b0b16171c07980f104861c9c0e4827101ae0e3415381f3087e10f41dd848309861264192850113090e3622588190aae0e3425887289043107438d88138c26136c393480d80021bea1f3c3e711010e0e1d580b58b0616cc2db80b50bd90dbe136828a86970dbc293834b0cc60e0c2fe4809862a127a1c6c3f107192006067892a876709bc1d947f98a0e1cca290c5210aad0e3640c858b071a155a3b9c97f04f51c16400803306810aae2c082aa814b241441588650afa0292155c3270b46122449c8099055518de2bb89fc80af036402b4591805a0c7225ec6e106f3137439382438c261cb20f9c4710c6e11ba02bc26f01fe015a0d6c3790649041e0a0814c813312ec25a81ad12ed025604a8098815714740ea84b880af0ec402b40018e5e0004392405b8b220f72000c0010e59014e3fc80e305f100060298295000219e402d81070e460fec055405b80a60004394805b0e461b1422583fb099e1c6c0f9856b0aea260c39088ef052a112c267871b00ca04cc0c6818304860a9438241f380ca07cc074895f07ba1c841ce8583130507ce14a81f3104604c406f867a80b700042d3805b0d890cee0f685a5102a20ca083c1ed0b4a0a5408281071122298441184bd05f1016e14a805b01b20cea21cc065086b0c441a0433b852a041402d81071046037c17c41f381fa036409841d9888a0a942e1415d872a0d0a083c1051339014e392833b00a61b1439480010e5a038413385a50cf2160c4d580b70b6e21342d983cf031a0da404485ed075624a40f989bc80a71c8439686c504ce19e419d8729000210d4391844b12be03a4083805302ba032406c867b145a0a940ec884a82bb06344af80e902ba04b221ac6e1086a24821dac439076910d6082826710da241443280a5886a0a7a02dc5a7020a2674052813100b60caa39dc3110679016e02d826a814b169c0828131025e0294408463b81c21b12314c44b07b90cee39686e10c26131c393428b8b0615fa04cc09908e507662b082710c26239a053c5810941000639787250c520a54000867903b2111422587230b4e041420e882306560fb44e0857d05f6029c36241d980021ca41f7828b01d20414391833b0e42108c0ec871a8677257c391428b8d8a19e4314828b0c761c82145c0010e5218a414a83b706761c8c21380650e0a0a94409828503d219e4324867b01b20a2a382c0650cf20a542ab886b0a3a1cac396880d0c92213c43e808910120e5428585508c93016406f828b851604ac0c180888677000420e832b0c521b1414a85a704ce27b4406835505860224411828b014e0cea31dc29501c20a2c406863b0586022231dc2950516213c121428b80be063409540a781be029a121c90b14b20a12054c39d0abe18ec1f640a7820a169c14a89ed05120a2c05480a703ca090c095805900be0bec4f880888c6f025c0bf42f185e20bcc39d844b07b518a6370800109a21ca2309c5810b6e16cc28585ec8ab700ec01f83e087ab01042ad42ab8a1612720aec09d02a5055e14781b105390486432814c818f112c4af40ab8e46112c0f685a5018e157c1ea83dc80031c94397800101561c8c225829503da1694133837d13da27cc07481210f8e17b40ab842312be1c82055c29503da169408288910a6619ec00380aa82af109c3ff872c818f112c0f685a5109616fc152851d050e15ec25b40018d8a0004063872081eb192433184430692149a063c5a504ce03d408f80c681eb038439680b78b061ffc0a685ed0b6e050405ac53d12c90006392872f0dc20fbc38b871d094e09cc00080b5065e1074391844b0b16257c19286310c6e1c1431485ab1096286c0ae82aa816b248437040b1826e02da000c7250e5e0fbc2538273021e2484197841d0e46112c1cf858b12be0c940ab86310c6e180c30980b101ea0efc3f88001016a256c18446358c6a187a382c47106be10f4317458b8896266a2c3c371126514ce2d289ce87d70a540f685a5097615ec14589f302421f1a054c11f01510b0606c80df0cd1) (ReplayFast.packedGroup 6 0x298c537810702820b7c16e8a2113d223aa01ac15b0f5e138437988eb0f7a094439486670f6216044a085b70a2229bc0a286d70e9e00d407380290b160b74511466782b61ef453187b0894b1a5414b80870dad0e6e20e84a484a31ec412886b90192056c3d780250b061ca42db86d701ca0374333826d0dfe1c3c12f87cf0736072413e87a7054a25042888a1514dd1bfe060852b89c21bca1cdc15b0f5e1f3c07781c90f2a1e9c38f88ea818309b415780c11131094607086d682b71ca4449815a843f07e40c989af102e0e6a0fcc2e50eba0baa0adc7290dae056c34a8781112e205c37f825111522864295821f04ce09b40fc48a98e521a540ad86d70f02225c40b86ff04a20b8c36b815b0e520a643a78a6f01f21ec237fc7290dae1a540ad8781112e205c0448139135e1bfc172489784b2064c17582e710f30abc14c47818e521b5c0ad86f310f21a540c787b10f020a4c38788c1019222a40838a1d14dd183640b860c8f031874172875d84b2205a37fc8990531056e36b86950e52225c12a88b50eba021c0ad82e70dfe1e0440b48b589b621e244fc2970c39056e394829708d60b4c44f815b0e52225c12a87b1105a285414e8a190482287c537489f8d2a1ca44d786d6912f1ca4449c5e50f611e061ca807f0aa627643c0487990f21e9a442c2af1481220602c89e690f31ca442787b090b70ea420b83ce800b0c44211800482530cfc094833c82b701fc04281a082b303b4089815902b618aa24ec59f0ba10e6e12882e2868b08d4111413f85d60b9415c880a81870b8c17282510fa9030614881e50fa500d629e84e10de611ac01a80c10e52019434a8297031e06a453780c30cce073441f89df144a202a061c0d9027e2882060c58109c21bcc03286950a12122c43c849d039a00cc39480d9052e063c42d81350256107407e80c1018616a42bf403580ca0c5406f81cf006a20241cd889f068a1074196487d92820c64446800c90eb0c2c4e9482380ca0852029c065082e0a542d381051396208c0298130800300941d783e3110a1174000411b824a046c1f4436b805a0dac18f4807876203fc1f4461d85d60b8c0cc88168b27177415a85b30ae215ac4038a1513c2174a21cc61d0872222c0e682f883ff075440d40f783fe03da02dc59300b5007e00f872e90db0a7429b85d090d70e542a947bf891220943df888b039a28f2434c44b07c10bce13382f290a31f4c39e42878b420a1a427c5e50f99213640b8a128c5b18b43ff484787561efa41ac50b0b6d20861a7835b0a2d0fd61178626835b0fd41cf895f07b603c40d640f387ba0f6c079803e9033039406e867a9027199c261865e83370594086409b8336278c000404d809a026a406c3ab0c210ed653683b4900703a41f948018396270a3d9c01d00a1027e0a8809f0299183630680888f030e542aa44d78eb2135c3ce476b94ee141c3d0474b8fde24b428387a88e6f018c19f4287858a0a1a353c8a70b6d14de27c82410a6d18461ae80150c211a260b7843708c505660ac8956815f21f405743058b1a266a0a3c437028d078e27c898681a7034c18240af80c602ba0dbc1e3036d11462e085c304621142121c36b048518fe4c8849c861b0c3431f4677801e001c34441df84f609f40ef81dd11850ff622583fc8167032c05981128c9b13dc1514649930e0a3a31fc50d093d0ed6286849a803f009400f438381ba0394364427987060f32055c0ef076a02ac13c463b8916285a30ec311000b209c002897a8c33038c52e403380660bda27dc50f1415125607187b280df01bc3cc41b589f606d424a43b58b2a25fc45e40c5818a0ed2308c00d002e2552182c3050785181606481068b9716942e545bd8b0a16f22c8c5a514c9159613385908ab30fc42b2404f86ce16d201cc039009d0f9e01283e686970dd41a540a98ab202a22e5c29113d5171e2c1878082af09a40ab45bd8b4a172a2cbc3a90c7d16464f689ba8b17073c4fc4587800e19222b2c5930b150a362d2828c80ab15dc4e2403580aa00d22a8c41d10d11406244889489e3009446544bd8912029a130c59704c100fe01f85868907108c43a444f882a25f21e2c58507890b2e2bb82ca880b06644a443f3804a220205ac46b01690eee2d08a7a87731684423406d8b4a01b21d1c2670ed50e3628589d087070dac2c84379847a28ea183c4e10d410c0602f820e835316040d442f38b4a0a1a0ddc5ab0b5a157c0dd41f383e60782177c015001a296a131c87d13aa0222130c39f07e6292a124c5a51175090e016831a83e7193430f41bb8492231207cc50f0b69007e39680f9003e0a9439081bb06f21b8439580010e4a1a9420280d50cf219dc38b871d117e10fc21e86c504e21f3c12e85610aca159c37d88ad04860a7414f884d0e4e086c0a0887d060e0c044b2874b0e3618f42748501125213c41c5851d0aa106ee1218912835314442db401f803e03e630981c90e4d007e39080010d4a1c9420280d50cee1c5c45f82710f9e15842b3826104c6218c42588ad089e11b408c8113003e03e20afc093022d035e0ea80490425013e00e80d5038a012c02781bb0c31033e2d684490b8502de17982ef0e6e22b435340b5881e2404358400581c61fca000c72f0e4a1cb4002863b000202d4052c5831005000606780a5000a108c194871b0002)) (q (ReplayFast.packedGroup 6 0xffc0088007001e1b2434d877900b61a5c283850f0a160d74349831d0392245c446405b808e010c1c2844507da168c26580348073004433b80390222001c00786c90cf205ec0be8179003a1a2c147801b0f9e06e402d842f01d6206c090812d8ce2011402081590426095434b40eb851e004433b87cf01d6007434582730d0a00dc003800f054a04b42e682a70cb2056434b85df05ce0b9412a829882b3011426a84c90d26227434a412d83720114020867d006e281440086710d26084c44e82550a41016e00e868b0036011c02183a9082a1a0c02d83ed0b46133c01a405b803a1a2c00d84150d060a3c0088677007204443e781b9000e003c36486650cf205ec0be8179008a010402d881b024219c4109825509be1a5a090c28f0cfa1a140e1892480b70a3c0088679000e003c02d82a70cb229a434d405b810201ec003805b10ca11941a78071029d00e6003800f00221b2433b817b02fa0074345828f0b1e006c0418081008e010c13e827f054a08bc01c842f0752016c09083ed10ca1194150835b044504862bb86230d35016e34280370b72189a01cc011000e003c364867702fa05ec117801d0d160ffc00d832f082a19bc34280370bee17fc304861b051e236408a87cf00721eca00ec28f0b1e0ffc0088677000e003c3648685006e03bc00e805b01920564089817d04be17d41fa827e80b70044147867700b617d2058c3250c6a078202dc011000e003c364828f0b1e0ffc33b80ef00360f5c216842901620f74222801d0cb20a9409086950b3a175c2968697008e011402d41218022001c00786c9051e19dc077801b07ae10b421480b10f8a0a3c2c784ad119502c6147858f07fe0044003800f0d92007432c839d0162204c2c2831107a502c602380450161030e0be815e81631674497852d0d2e016e4c684d50d250076061828e8037006c064801d051e163c1ff8011025a19dc003800f0d0a00dc073825f016216e402d868b01de05642fa827f022a044c11780910c4d016e2cf805a81630a3c2c78011025a19dc003800f0d921a740d082ed0d15006e00e83ff002204b433b8007001e1b24023804300361a2c1f2844508e205e4332805b0b3e048202dc0470022001c021800f0fca0fa4337839d1205006e03d80830102016c3fa8011025a19dc14780ef003a163c1ff8007001e1b2412f85f504fe08bc0d0846d006a077405883a7003605840bd8470803719f434280370c4e0ab40be86250226045c00d85f281630a3c077825f04fe07742fa822f008e01043e283dd064611342238683016210d434980d1131111b633c8011000e003c364812d0cee068432c83d700f6020c040805b0fea0a3c2fa82a50b3a11b423185d30bba1a6a236c0a50d350686147858f07fe030e077825f04fe112c43483dd0abe25e428e84b1125e1a5202dc011025a19dc00e80d511710076008812d0cee030c00e868b0bea0a3a00ec011000e003c364812d0cee0ffc061868b08da0074064807b00b61a6c0d081530b6e068e1b6807083430044003800f0cc9016e147858f002204b433b83ff01860204003800f0d921a2c23680ef00f605e40d181a1022e1a2c0088007001e1b24147869b0b2616cc34e85e5089621a415482a70d2e024c02d8385007d11b61ff801d0106020403d80d50fea160c34d40c3808e010c061856b0ade0fa2061c04700860f9422286790d361a3c4fd859f0b6621942f286971486030a176c04700860f94222828f0fca168c2cf80350d3a219452188630aae12ac13d401d851e163c0088007001e03bc0ac81150226024423683dd0c56159c1d3827f045e1f3c00e81a705d91a3e0408047008615d453388cc8ceb1b8c07788b2882313742708693109e1a5a096c011000e003c147804100861044096813301921f3c33582970cf519ae0e086708823004400780070cca063c33d43ff8d360fbc14780410022001c021800f07fe19bc201840708161a3c341866b0cf21fac0ce8297025a19c406488c1149a160434943ff8022001c00786750d060ffc208868b0cd625b433246758de60fbc33a46f387de00440038043001e1b241fd840d0d161a0c1d4882b0e3e204a33ac04700820d0418887f70d26135434b4521806a132434b428f8cea011402182670a420a3c15786788a4319d40088007001e1484157867a8c47020c0088779053a284c11146158022001c007867a8a4319d40088007001e242c33d86750b4a00d414884d10ce112962f285b28187168c2cf80350a421a72058c043008a0044003800f0cb20eec33a867d006e0ab431286230be6185406580eb016100d63d880350f3e1ca42f380c30de616cc2c0875c8187030c25287288daf0a5c30e82e504a6205a35cc5d10ba61ae4471829d054209bc0a346b9802609b40a3829e8ccf095417340c381861b5c3c440c38f6200d43cf87290bce298c35c872901aa030c3d381c90f9e1c3c14884dd0de5030e3d8866701861bcc37f875d89ba1e9a37fc5810f611b5e3d885830ccf1ca401a8a4d0f3d030e01a879f0e52199c3d88a6301861ca401a879f0ccf179c3d840c38e521ef401a879f0d2a095406182eb05621f52314c065020a0e6c40789e28a570fec314415b855e231a01ac03502b61ef208fc9e3023e203a128c141144100d60ad87af0a561ec439486d7006a056c3d789410352) (ReplayFast.packedGroup 6 0x18e624b81c90a2e1f3c1b680c911621b622cac3130f6e0d6c27a84f702b61c445098623054a022c3da85830e9618d42ca84c30a261e5c1fd844b1036212c2ab855f0462136c0794513875205842bf431384da09bc00c411b8e56046c18985130db118d62c1862b92a616ca289c0e50a250c4e1ad87b50e960c4c53e45138e722844311411b8c561cac08d86390c6a144c39c829c8237046c31cc1490c6a284436c463581ca1b6208dc583053a0a842be811b0db118ae3da84f7001618ac1a783690e96261c47186d90b0603941e985790aea130c078462b89ee160c4b083ab0db2039452489728a270c641b48512803b1cac00e813f8bba1ed2003c007027d18a600386d68c4f001c314411f800e047a10fc007043d07e600381f88c1b001c3064625800e227a002c0070009026e003809a8aa3001c2a84623800e2132019c007006510e600384388c3b001c30e40af800e02ba131c00704c50fae00383ea851b001c146461b800e278a30ac00711a51486003852089b3001c26c44bf800e12fa043c007010d17fe003880a82c7001c0b14109800e0422243c007090d122600384888be7001c4d743a1800e0e82196c0070659175e00389548b27001c39a453b800e1d4228ac0070e310bde00382f685fb001c17e4357800e0d5a248c007103d0d66003835885f7001c17d434d800e0d321ddc00711d10b2600382c8855b001c420429b800e20ea143c0070c710a0600388708483001c41b4149800e205a0a3c0070fe5022600380888237050408d404f846e07d200ec04f0e560ad4484801d141e0a842b885770afa09b413785d30032051c21b811b81ca016e3a38960803b1cac15a801d0baa174c179817a803b001c39582b500b6013c08d8909086e05bc4b08369003a21141e6814702920384120401d800e1cac15a805b009e046c0b7801d084211d4120c2e505020b9a00ec72b056a013c08d829b0b721a242cf83a9003a14ec471862d055a161428a411b856a1cf414f85d104da238a027c72b056a016c36c87b5000e0ad442b85dd1212298c2d9804f0f52145c2b8856b0ade00741b68a0f0a76238c26d824100161d7c4d781ed05ca054c08d80e6809f001c15a85dd1212298c2c98517032e0db402782e505ce054c23f847d024a116c140c80b0531016e39587b5000e22643a082671426261c1dd8287017e16843fd85dd00b614ec2e886b914d2117424888e3135e258414088a6850f099c14982871426261c3a045cd8e561d3c36c45cb869e002c12886d88b7b079c08845a98df629c436145a5882a0f8a2d1c3950e6d16760af81a101d516464c783e88a6f14c415e85d4894f129c49b41b5894e06d2179c4a70a6d00d617980348aa31efc01a453b894e21b229ac907006914ce4438034815702ac01a452f93ee00d2124c249006914b65018034897b12f401a43eb87d600d219dc33b0069026604c803485570aac01a444f889e00d2294c53300690a3614680348a4b1f8c01a42cb859600d21bdc37b0069015602a80348a431f1c01a450b8b7a00d219cc339006901b603680348a03154401a44d98b9600d225fc591006912ee28080348973260401a44b78eea00d225ac77d006912ce25384d883ef129c0fb44ad90b200d2255c98d0069127640a80348923272401a448f935a00d2244c86f006911b648f8034889b24ec01a4447934200d221ac8fb006910464df803487ff26f401a43f592c600d21d3c9b700690e86418803486bb24fc01a432d910600d2195c97100690c9e4a18034864725a401a431d92de00d2181c8e100690bb625387da855b234401a428f90ee00d213ec825006908e644e8034845f20ac01a41ef83de00d20f5c1eb006907ee259803483cf079c01a41f183e200d20f6c32700690786297803483bb14d401a41c38a5200d20d1c491006906860f6803482f7167401a41618b4600d20afc5a500690566253867e825b129c0fd4121897e00d2088c4b9006903c625b803481d712ec01a4083896a00d2040c4a70f7901ee2968034808f123c01a4045891200d2021c4a706590106253853a8073129c1954037894e16a200ec2b50939006e06a801183921f3a007c5050a99001e0088007001e199433c801b0106020403d801d0fea1a6c2c18a4c803b0a3c2c783ff003611ac00e80c90d0a19f4022869d0376010401c87cf076e003c00380e70cf2065c01b8043054a0fcc40d85c3034e11141d0847b083610943458683073e1fc4078830312cd010e147801b003a032401c87cf076e003c00380e70cf2065c021404580720a3c00e80c90f9e0edc007800701ce006c33c81970089010601c828f003a03243e783b7001e001c073801b0cf2065c00880410cb2011615a804385ca0a5c3354041803600e41db800f000e007407380c90cf2065c147858f07fe11ac02380450cfa1a140dd80410a3a149425c8694808317042df82a5088a08e417240398cf200e400d401d803619e400e80398bce1a6a00ec01b0cf2065c03d80070d3616d40d1815280371a6c30a828f0036007402280410072032409287cf037208543354039800e003c0088665003a063c020804302560a5c2088670803b0a3c12f801d0d16004433b801b000e003c01c866f085e0a3c06a87cf0cf206e40e0812c80b7167c2ee880480730074345801b082a1a0c1d48039051e)))) (q (q (q (ReplayFast.packedGroup 6 0xbe0178764803f17642f1801e805f05943a984d7005e011c0b8850910b900be01781718ee201b426e86e6805f160c03681650ea6135c193827d0622124c0dc888d0756032401781d102e216fa036c1650ea6135c03683271282124c2a7876504fa0c441d581b9111a142c06485bf8f9e1c0a2a7c71d09ae05943a9806d12821604022854f0b2b293402a454f86e60dc420183050ed205840f685b30bba179422643278b0214441934493802e0054006864e80db1c743b885950d5a01b412a849280db01b402a840f02ca1d4c26b854f09aa1dc22cac4930b2717942c3c2550c49153e3bb83a10a8a1dfa036c71d00da05943a9837306e2153c20c841f0ed20c143b2454f82ca1d4c3b8854f032e1b322a7c5e708fe0e44249c4d50eed01b626b81650ea601b438e85e7033a18a2036c3ef0d5a102c20087650ed2160c0b081ed0752124c3f288af048202e4036864e8a4705840f680ea881b0c143b4416589be1ddc0b2877b129a1dec3e6852282cb1394373846b081a05942dc801f09be1ddc12a85458ef620cc32185e5054a23e20b2c77f08d6135c26d877109be1ddc0b2877a8a47136c3b844d9888611ba26bc4d709861dc226bc4d709921dda26bc77b109e1c7218ec2550871007e18e872d003e160c2db85b30bda14f428786c512ca2234128802d12e50c76396801f0c261c9c2c180c90b6e16cc2f681c9098615143e786c50df60c7440c404d870e01320a3c3110846051a259c56b1351128e30d81e91146203a120c16103da267a04fc09f04820532244c1e710450e9e4ed83a705021222243c2e10966053221cc29711ad0f162c2831112f60f141e943f5808a15fa15bc2b70707062414042db83da201a0b2c5d902c90a3603d85ce838b105411740558f4601540e285830b6e1c9414686350a7a1bbc1ad834f0a2e132426f80450eb2209c18881cd07062232146c7250b0618ac392853d06b60d3c2c1828d05b6145c2db42db83820c4444680c90f9e1c2c3a786d2838b01543d181c50dde134416d804707ea13543ce850910ba0a321fac7a300aa18d439242db838a1bbc53b82db09ba1e7216dc583062e14441fa83270f420a362718758838b1c942c187ff12a60a3453b84d50f3a0c5c0e2851105b60e0e1c186d285b7252c1e9428d851a0b6a1bdc29113ba0abc44c82e5049a058a19cc047038613f216dc72504d21e8426a879d0a121de2146c7790a120a32134c5e504aa141c0e1854e83e7108c21c41c58a22073425141718346057c134857e80a7014c01c89ca80ab0154392416580f60dec19c405580aa1c2c0f9878501aa05c43e7405585b61bbc0f980550f46059427087a082e30b6c0e086ee82cb1bbc3c280d50a7a0714369827104ba16d4287876b055e2852085c10b02e205941734405930e0a8a1fec149053d0b6e0f980550f0a1e8c1fe870b01aa1f3c53182da87fb015424386d283e7015435a81f30dde0cae31285ff031218a215bc21505c60adc30d41f380aa1e8c27081f30f41085614982e505d609641dd41f383fa1f3448841c5838a213c3ce40558e4a1e8c02a84e112a501563d1872512a61bbc02a870b0e4a0a4415782670992092202ac6ef00aa1ad40128785120203543d1872512a61e9412f87cf042a012408a811901da03bc1fe81f3054e132406a802507fa1f3c346876d065616fc4a8864b0c1208ac503432b8a3a1e440b080d50f9e07243ce84df008a0cac04141f3923617042e1827b0a4625440d381f287fb1cfc3b681ba842b1bbc02a87a30e4a254c10a84c900aa1ad412f80250f0a075413f80ef0f461c944a984df0f22058406a87cf0bca177419584b705b707243ce42158f0a1ad406a87cf03721bbc392821303720b6c10a40558e4a1e8c4a984c900a90a36260879c83670a5c16b85ff00af040414240558e4a0a5c01280570af615c402a83fd0366225414641b38ae215ec14b81d5036607ac30d840500ca081c02c8922880b1c2c2b8825d04fe03a4137812b0b161b221fec4d50f390a3613689b080ab0a5c146805480af1c9414b805703aa06840f5870b0c36206c15282e1053e17fc09c86d280af015c392829707fa1c2c202882309ad1016392829703721f3c06486d303221364074812b080a08340a482e089b30fcc15284bb85c20a7c259c1390bfd0ff614b81b782be1fea02bc725052e160402281b707fa12ec49181cd0d921b4c09e805705460ca4471811087fb160414b81d5034207ac385861b10360a94170829d0406261c2848322836f1c9414b806509b21c2c369819110c2183412982e1042e0a940ff411b852a068441140bb8b0e0404044405b89661bd201ac26d043a06da00ec7b500331cac00e811b0b2a00d41fe85790b060c4c2e58a090032164c05d805a8b97130c0d143fd8f521d2c2468145003100d600e87b70e56046c2ca8313006a1d2c0a280190b9a1edc2c4863508d60ff436c8a15024e0acc23343fd8e22097c2c187770e92144c1fe81c70db228541528149011625b40ef86ba87fb1f3c06485ca806b00d431c43cb889611ac1fe80ef054e0aa41f083dd018600fc1ce832f085a0f2a31cc3130b0618d435d840f092e162428b81c906d2130c2898797089618e438882af1132056c0af80bf0c9118e63e780ef01920f741ce83d2806b18e438882af02b60a4c4c384c30069) (ReplayFast.packedGroup 6 0x8b61b1843f043616042c18786843708b410d85b7054225740a0874a81eb19fc30440938b1e0fec225808f04ea156c1eb82f10402159c13082a7055214742dd868704fe03d404984df049600fc46e868484970fec22582610b1e023c2dd82a9054e080413a851d0d0e09fc07a809309aa092c2b6856b0b02160c1ae839f0f0d092e2c783fb0896023c15482a704c2080413a85bb0a3a1a1c13f80f50126023429f854109aa0f5c152822d04360a742bd85770afa09b4137808306ba0ca417c839f0f9e032416686eb0f0e06ae0e788a081270fec225855b07ae0bc412585270cba196c33186330c8a182c30385e9011a09dc1a3834b09b6024c1ec856905ea06ac11683630a05024e13b80931336237419b836109b10d2e13b84e7064a266c1ed88dd09b2158c1b1836109310d1e33185e90cba18cc1a58387134509de338847081eb023c2c783fb0896156c2b382a7055203d404bc47108de025c0bf40f5811e0aa4153858f07f6112c2ad851f0b7609d42768569073e13bc13084eb068e09dc15382a9011a17a407a424b87f602542f38621049509de1fd80f50bd2025411642018ace098404782a70552112c1fd858f0ab6138427282010bf201e401f80f30c0e198433b42018b1e0fec047844b012a024c34489790abe0f7413b82008d13112c1fd8093012a163c04782610a3a1a1c100c1c104011a1e0ea827713260442342c7c30cff05fc1af4677933623742af89790a4e0d1c0bf844308e1159e22580ef0b1e0fec1f08321011e09d413f81d504c20f742af89790a3a0442130c08f08960fec2c7826101de09d41ee83e104fe157c258897884c3134413042758ace09d41ee44af8896158c25783da84c319dc26485b9011e0a94225895f04c203a4261867f0d0a1bd442786f08d0b1a0c35d875f0db20a5c032818f02560c4e17080df062612fa341c5e50b261f3435b467f8cb21cac3e68726895f157425789788cef132433b86eb0dc21bd433ec583094919de33b85830d621c842c9878a8cef16e433c8677094a1aea33cc6590b6519de2c9878b04f700742db408f88960fec2c7884b0aae218c2af851d04f60f6c0ea832109620442046c08d011e11ca338c09708dd19be2df819d05d1025622580948cd710841e7463d8522107c003863d031617fc17142d38522095416985bf05c50b4e2df863c8303044c0c08114836f0a440d081b6813f007c50e809e843f0e440c8842508fd027e00f83a30df2027c07c8744813f1ffc2d981410b6a1cbc2b8829f0b26087c04f82d3017a288a32cc01f08f1193e18180888c9b0abc44c8a410fa5192e4a087448213169c1dd88ed021112fe2ff825302720ff21cdc39b020a026c408449b83d620e219dc4bf01fa0cea0cac19501110d9624d83650a9919260a4829c8c87061415982e68c83022c0ef463d8776067c003463b8316067c04446398a1e1fe231ac391068518be0cb82e68c57065c23e406380c6084a04fc141013d189e2a787cc89fb007c2d941d1808a070c31d887b0a0a13f40e881af0065186621b84648bb716fc0cf818b0bb511062c2863b144d0e8e26e87cd0f59003e0e1800e851b05ec14641d9928206a400a409d81921bec30986c30ffe039406e8a690d0e1c544a081a9091a24f41d5844103b226cc0a083a3006a0a8c14f83fd0be606c416b82d51446027410741d9804a09c412e8561129e076450a46138a7a1eea1b8c16107520dc2220c1b90df609c412e823f02821b0a0c0c091030100be01784408c1b00bc3e541df805e077a0ddc02f03751826017899882ff00bc0bf45fd805e24d20ebc02f03ad060601781808bf300bc4ac45ef805e17ba2fbc02f0bf117b6017862e8bd700bc32045e9805e17f203cc02f00f1179e01785f68bc700bc31e45e1805e230a2d2c02f0fb10746004801303a1166629681a111220ca22a2c4df0dc9135e20f85b4856f007c3e64215802e29520a5c2b7042902f60a5802906da039c05e81450c9a0052017c02f0ef50dd60ce812e855b0e5c1564373808a21721b8c1ed0b4900be26b802e82cb0e442aa402f805e05943a9402f805e1c72036c34306820d94006402f80da1b9c01785e509c21dda017c02f06e60dd42cc877707421dfc1b884030a8a1b3414085570b660a9448a437187220dc423bc47708fe05a40cf85db81120a04206c1e10aa50dc61b9837107de1064206459b884a067423f459980da138437341ad8b3606b20efc59903bd03ce2cd80f284a30d3c12843b5869e0ed2251c29709450ade14982b6815f01f405742db883a0b6a2e6c2930c4d001e14880068a6f177c29b409b80fe026a2e5c4230c31007e2f2801e88d711ac2f5442788d6109a217c46b085d10a62358428885b11ac216447988d617b21ccc46b07311196235846488c711ac231446788d6119a02ac47900a911f623e805488f711ec02a447788ee015223fc47f00a9067e0cf8054830f061c02a418b83160152229c45300a906760ce805488eb11d402a44138826015220dc41b00a9106620c8054884b109402a4397872e01521c9c39300a90e461c8805488b7116c02a445788ae015222ac45500a9116622c8054871f0e3c02a4195832a01522dfc5e900a9108621080548a9f178c02a450b8bb60152249c5e100a9065e0cb8054883f179c02a4171883e0152023c1c31111)) (q (ReplayFast.packedGroup 6 0x48427c876e8227044c117412182c20f8c31b8579024209061bc829c823f10940ce8134814b0ea412080a5023d05be21b816f08c50b362f282cc823f058408f42cd8722176c04842c382e2211a160c1d5130e206c15cc2a505410aa60b885508537041c06f853a8513200c095420f841e017e02f8148850b05bc30c4283891a09b42bf427f808a128213dc53b0afd09de07784f0847b19d4433421985020b9a106c5bf05ca0b8c0c582808413056c13382df0be608f4326409b8342026a101c5bf02c9047e1d48415023d07962ef85370c7611f20d9c48d104d066e2c083f4823f07b411787df02e6119208ec39f07e2112c1ae410988420dd205dc57d0aea0eb41d4819b051102a622b847c81370a4415c83bb0bfe237a029c065084a18d201cc0bb0b4e041402b8295004a099c1aa83b913fe0df416182a50e5e0684044805300be026c390839b025604cc01c871b01920fbc264872b0152232439382b70e5902ee02b8722812b0a5405d4057812a015c10682950212047408f405783660a5402b85ff042d06ce1578295012a07a430d820305c1015e15c805680ab11a402a4109812a0a54103805f07760a12071c065084a04ca04ac0e3000e0254251410184a60b82071c0e3036607a430d8295020204cc02f8209021104060d981e90c360a5408082830bfe0b820d9c2950366128c107811f80be04261dd82e081c7038c20f85bf04ee06da071c11f04ce06dc14a827f043217fc12981b3020204240f282090256109c071827a8433047c14a82e10776017c10c427f852a09fc12a89d684ff17342118065023e099c14a827f0bfe094c0d982d702020a6c0f2812b0ae615ac15482c10da10aa606481b7099202043c58873094109fe08f8295121909ee06d84cf0ca109de26487b484eb1e3407186a884c30eb417d42018d4e18420e5c1d509e106060d181e70a45044e07484f0819711f423d8391085502460b8839108fd012e03c81cb0d3e03bc1f986c505520a9c04886cf009616fc3ff86da8097072c34f80ef080201e436283f3055219b415381810196034402586c10192024436784f103aa044a0ebc8e30539044e08986d8822f16fc333411389aa132426f86d50d961614188817104fa0f4425983ad0939012e34f83f3054a13c4363827303fa075c14c804b022e05e417285bf0401024612f840101de163c1cf88ad01aa23943e78115022600842428335012216920e5c6db03961b0403c86c5033a092e20f86288397072c100c4e10db1072e36d801f14c606fe26e86d482ff160c2ca40f382860a8204bc29701ee11ac172407980f20014396803f031e1b6a03cc005012e01e436d4097800a023c39681bf007d01e6049803f01c20fec047858f04e6097c44d810f02a6001439683b70e9a0a9403c808b012e1d842dc8200812f21d42e5807080f3112c15482a7012e17e403c817f0c0e19841af84430c120d241d2897901e60e142934093807e097c2c783fb000a023c153844b0e5a1e3436d818f0396024c1fd839f08960c143a682a50b7210fc21e80c3040308043da80f70437139437b42018a7a138c23586f7052e0b92061c0c3064a25e431885ab0bd9072e01f8005011e1cb436d818f037f0a9426484d10f6a1bdc07bc29701e9030e2dd8569095e06fa01fc27304be163c1fd889b000a023c15382a908960f5c35e80ef0dc6030c27883dd07c21e3403c81d5073a157c190861f12f2147401f84b1065e10b40e580c90f9e03dc08a41cb879e210c2b58120837f13b419281ad8c66178a01fc44b01de030c1f082a7055212a401f40f584aa0b8204ac24d0c35024e13b839f077a0cc4079408d8b0609ea02cc14d0052053a002c567040202340dc858f07f6112c2ad83d705e20984049800501ea072410d40058b72112c0478261011a163c1fd83d705e20a942b382010372024c0e581bf0ab609cc2c98005012a0cbc53980450b021284191851100321e2c213831b12be01642c580e9026102560dc875f104607240ea84e709e2071c0de8a470ca500162dc844b011e0984046858f07f60f5c17882a50ace080404981cb037e156c26f84d5012a1604002409583721d6c032882303aa07ac278861b01d204cc0e381bd084606b43c3400589be023c1528261040202342c783fb0ace06e422583d705e2024c0e585930b7206fc02284a10646144417f84ff0a1202541258005111629b419481450a760d5c40e85bc849701143aa8733104606ac0a2822d83ce0d5a04ac58f07f60f5c178808f054e112c1cf8305070223d40798325087a02541c48631136a17b20e5c1b90dc2072c37a84df09aa1b9437880450b020c9c2508323062a142432a853b142a1b020e5c84f11cd06fe1fd858f0ab606e414b80f50436136c0e581bf035a1c842c1867884371c9c42a8581064503d60dc84df09aa1c6c393800501ea1c82049c3fb0b1e156c0dc86a50d42024c35d84df09aa1aac35b827d0d6203d60e381bd0359024e0e48682811b08042b38261011e0a9c15482a508960fec1eb858f05e2156c13a809312f215742af85ad0b560f6c07a8095011a09dc10d83250c6217b41af836106c6281c24c822c84370fec13b808d06420f5c2c7832f070e136c26f833308e605e411685f70bde191c32b84d90a060edc3f8821b084e03242b6856b0b0203ac37888fd0d6d) (ReplayFast.packedGroup 6 0x177415a86b8800b1b0415986c5019e164c19580bf0db2107c36e80050da2034c26a86d481a7058406981cf039a199413783b10335034e2c0804502c21b641918509089a07b426f86ca819f1b1412f869f01aa09c406986c504be1a7c06a82710816033c0dc82b30d8e19b42c08481097a071c0de822b044a0bfc03b83c3078217ec2af8a630bba107c36e83530bf9034e36c884f019f072436a409d87e603b4205881b034e163c0998289019e008449385c1087e034c04e42b385661b1216fc5bf03490ace36d82b3109e132436c42b389861b52142c3e907ca15f41d78285053e0acc23242dd8ae20a7a165c47f08fa114c215409f8f72027c36e41f984be16a20cfc149033e07e210bc2110c3a09640a4421185ca0e0c30e4127824e085a107c39511e104fe00e86f4819b0c840f685590e4502ce06688d4803b007436c408d854a19040a44087883611ea00ec72b003a1ed4046841f010d02363da820f0d7602ec388825f011a1e2c06a827103721ed405987b701761c440028797003a07243d4858104a204fc374845f0bfd04fe2c0894104a20504160821081670074395813f010d00763da80b30e560b5416e820f0d7600743c580d505221c4412f827103921ea44a081a912c2050450a80590a7502ce3da872b041e1aec00e878b01aa0a44388825f04e2298c0e487a8804303542af85ab07820efc01080b2851306ec228401d803a1de43da420f841e0a5c395420f85121cac02b871104be032413881b905960a9440d81d5041e1cac16cc2b30bfd0b2e144872b031e0c4a144c72b031e121c02b871100bf0a9402f828884670a5c04281890c2902fe2ee80be846308c4119881a85171bec01c86e0826716ac4b540b9826602e409a41478b0a15e4241814684a31d2c2db424d83da0584075846d03aa14743b941558d4a02ec0aa83070d75055612686b702aa1374350424d909e1a920aac0bb0d49030e061841f0d49030e0aa86bb0b66160426a86b68137026c061423f8722176a0aac54f14c61adc0aa839109b61aaa0aac54f14c61adc261854f0b6a143c2d985710d4a298c35b8a1d123a055412a83030bb60b9c23e817509b610dc04486ab047e0926202806282ab153c2da850f0d4a287448e85db08fa115c140869f02aa21e417542018a9e16d20ecc56b14ad06d6286836481e70acc07941b382f6177c1d341a58722166a0cac5b10ad60ffa0c3c3ff03860584194811082ff005c006801505f1055e3cd87ad04721d8a098c1a305f9049e41f812c81870b2c12440a5889625e405285570ac2157c06183da818316640d084b4817f0a5c05f861b057a0934171406980d21bea05fc2e505d60afc2ff40bb8522015c13382af02b622643e980bb1282261a05dc37b036e179404040a588922652035c187032901a639780790e4500de4298398805304bc0358130803300a400c80370e3629a43b18069128206a412887310192038407280dd0d5619440d2801704da1d3c0a08127142a1c041fe8445054a1f3c045881b07e6155c0e3809d84621782034c75b0ffe179426a875e806f00a43ff8029006e05fc2a7872b122605fc16182de806f00dc0148069003e027418881d905ea206204ec9130e5501a601b80290bca01a404e87790a2e00743bc84f702b6184a04ec5e50ef2007418881d901ca25042f28a69013a13242c1815f008a1134135880d0335023e0e681b280d31794014803700d20c440ec8779019200743e781b9099209f2034c2730bca00a4534808f00d21ea43cb841512da130c0524069805229a42f2806904e610544b680810149023e5348079011e18b2034c08f00f201a2047c4d50f5900fe01f86b2806f00a401b87ff003e1cac0d48912806f21d42c1860f02fe29a418587ff0bca02fc05d80e501ba0d343bc80c10352007401b809d054a13043d6808f0f2500de2c1860f10ea0c2c0bf87ff01760374072834d14d209b40ab803681831de406081a9003a130426686f0806f00dc145829d035206d20abc5830c1e21d4185817f0ffe02ec02183c70ef20d9c19e40bb8bca29a41a8834f0b060f4c39c857504021de40d482dd05b202ec00e84c10f5a1e4c01f870c817f1ffc2f2817f14d20c2c43a85830c1e0d441a78327017e0f4c39c85790aea08043bc82d9103a0a744c380f0817f179407280dd004a0d343e08a690b061de400e84d50d6e1eb43c983cb0c26057c44c82af017e055a014c72100320bc43c585e50f9a1e1c26180290e0e17943a786390b6900a63aa83a10f1e17943e68a2b04aa26e435880290ace1e0c0f684fd0c860c0c04485f3072a02bc1b585a28053179412a89b9032e0e44101847d0c7210dc0a6814f028a00a407342f180320bc4531830485e30bc4182c4d50f0d0bc6390853d0eaa0bc426485dd0f1e107c182878302c207b425b43058126082438342f189c21baa00cc01905e21c82104c29104120abc13384ba85e30bc42f284df0f150bc653184db0f0d04de1e981370799094643e81d904a229b20ecc87d1282160c44683d303b2005c17d401985e21de43ff85e509be006217aca6305be12341d58659129e17241b742f18ffe007c13242df83522504494426589be1caa0aac41f0c5d04de1d4842c816718342f582650c2e02cc0aa813685af18342f582650c2e04da158c2b1053d048614e829f050a))) (q (q (ReplayFast.packedGroup 6 0x5ee0bd809e83b3167c04f41d38b42027a02ac05508fd00a6004802880a7132402940c1807203020e2c56d0b6506d602281b4837f125c12841b38b1a14aa02dc01d00b506be12b886a81370a4404d41a984aa080a054c497015106962838338832f073c4044191803a28ba0a9c1af0689051e0a381f2807300e429683d7065100a606d80288283115404f403d8b0a0d441da403b807600f4278867280b31614161817106220e4439d887b02fe0ed42bc80588253116404f411b94e60204244410d8f561fb412540e784aa16fc08d40558a16015201bc0370a99034e1d5866a8197151c09440bf82a6001205ec2a502920b4410785c0815f0e544f740a98e960e343da40978e5600ac39640918e9e0012043c23f0b7e0242039c56d049a148c152824080d30eac529406380561d8202cc585111d014e27084d509be1bdc3d582a90ec1004e009810d088d010e22980868057001402c80530a9e00ac03481970b6a010c1c8847d086e053405e814e8087153c029802b032e0164034834f05960e5c0a0804280b3014c2a7802b0f9a14f40ce81a500b2106c19480050b6a16cc0a585a900c615b42b58297024a053421b813b0c560a042a382e701060a9403981db0de101ce26384c50dc901ae22b87e080c700ac029854f0b6a0bac140854b015101662a78053005606741a7847f08f60e5c21b80050087053c02c80708057153c3ff854f0f9a034c29e87270e42010c015854f0f9a1bec39081b30e4d00ae0c880690e42034c2a780530f9a1c9c0358097069e14f4021842b072206a426184dd0dc2068405f8457086e11d404480af00c600ac0e980730026039c51040bf81a6153c3e680690e4e1c8429e80430322025c035842b072206a405f80ca80d700142a787cd0e4e025c0cf839108fe01ac0d4c4c30819067e04987268323014c22983af02c710ec0abc1410009025e2a780530f9a01a43938157021e025c2da85b30a92152c2b6856b059611fc20c819082af025c2a780530f9a030c0ab83ab084202442e341578186034c2a787cd0a7a055a04bc0d30a9e1f3429e87ff0e4e058c04b80c282c7153c02985b30ade15ac2b687cd0e4e16d42a4819f08a610ec0b1824f046e1b8426380f0833f1c9c0c8c7230986137407886e103aa068413b86fa82af1c9c04bc0430e41014e029854f012e03e449440538a9e014c0ab87cd0241055e2a7853d02ae05963a585b482af014c26e84db0dca055c32a850f09ad048626184d10de1014e2a7853d0f9a014c26784c30e9604843ad405380a609a4166819f0a7a143c0c8892c80a714f40b282690352143c4968639002e003400a813105f2136c328859d00a613ec0d9c01b018506a60b2826904aa153c09085550c4e0e3c45b819189b60bba0b2c2550a9e14f426784c30e9604842aa875b071e059417741578a9e055a0b2c50706a2122c2c0863e82af0e44023412184aa059208dc19d11ed041e0e4825f0241034e04b80d30402041c22a811a824322ac00c410781a6153c0f282ad020d046e287853d125a136c26181b305dd034e29e80d308aa259410041078ba617542b585470b5d034e2a780d3051a0e44267871a81a7034c2a781d90ba5034e2a782c900fe11f405fc06b0009025e2a78a1c812b1e6403c8712805303f4014406d850219ba034c54f0ffd018603c86ec8087018404b84db0e361cac26e86e1008609cc03484c300031074032841102c207b405f800100d9010e37d80050e561b84145829500ca0f5c069804302be068424d85210fa2025413589f281a701941db849709860fac382811a812f0014395821f0127136c38d4061800a018400f872d00c213740c785bf003e1bdc10484db012e27d43b082a503fe0c72030c72b000a063c09f8005013e1cac3da841f09b61d7c00e806105260b54388807900b623043cb81ed02c2032420e82850242041c08184650c6d018609f872b0f6a107c26d875f01a601840498797083a28d409a8a3f0e21024e00e83b70126031c38880e9110a056c41e81f702bd034e00e814905c2096c0698237047608d414e857b00b603c2070c1910009034e2bb83fd0c9204e411a8088814f0384002409f838a034c35f809f0f6e137c3b184d50f5a132402281bf04be035413881b90f72029c2c0832705fe0c8c3fe8509000a055c3a281410581034e3dc81a90df2138406987b684570edc00c4225862a14020f9c585062207cc06d83ad1315083620e80bf82c202fa02fc05f05c106a63dc820d0f5a001439789410f7208343d681a9031e1d1430287b9041a1eb40d48745031e0a5c0df87cf0372050414d82c107fa12fc180420d83fa027c26a813e838b1ee400cc019000906fe3dc81bf0df21c5405d872e837f1c5439787b9000a13743d681a90e9e192a069c01f0745012e0cb800580961b5400284d50db1001636286db0bca00143ff86ce80971b6c00286cf0b0a125c3628a690b6e20d436e895d037e1b0405d86c300961b4438f86cb0996034a0dfc0050d9e1b6c2c285b7092e13844ae419f883e271a076c5bf033e0832067c3a9038902fe032818105b61242002c6db05660014361815f04ce1b140db86c1017e1b642f288cf033606fa05fc0050d860acc36281b709c21b02002c00509ba1b5405f800503fa09cc15986dd00961b4415584e50d9502fe159817b0d8a) (ReplayFast.packedGroup 6 0x55c046882e81d714f42648a73038a07b40b080eb010607ac2798256802304840408011025302ec38640818ffe1e1a008c5b5002214f43a581290b650046101810d0d6e035404e81210b6a13fc3d481970f2607643e78011049e089c28e84f3038a082453985430a2e17fc1bf808106d20b8c0f6852304160cfa0cbc0d5081e08f2094c20302ae0b72086c32b024102762da802b10420484086863d0e1a1adc3d487430d22006402585b30ae204a4539809d0a2e0db41b3800508fe11f409c841904a1027606a87cf0c46284c04582a5013904a6154816f02520b9a090c6f11232048400a419585021f220bfc329013105ce09c804b043105be125829d049e0bcc0bd416b849609340ec816e82cf04f432f416587fa04e4044416380f6154c1cb812a826b064c04441318402074c126412b82f6011c0714129848217fa08fc129049d044e03d824c81f7099c19640ef81c6093417481dd04b5038e03d81f3049902e615281348163135426484e109be000e3d580450dee1d8407d80b10d7a000c0ea81e703421c4c13b87990832044c2b783b103560bea058c4df0ec213543d584e10dee132407d80530e5902ae112820c80a7019419d8713084a0a5c0ce811f01c602e407481cb104626940e686a88007132426a87ab008a137c3b085230f3203ec27086f70d7a1cb404d87130006014c3c6400381de10042c68045073e03541df87f114520c8419280eb0c6205ec30180ab06120a9c2788003016103ee26f876109c21bdc26a87ab0992011409585230f3203ec35e858d07f61cb404d871300f203bc0bd84ab064223941ef878d073a161413e831107a6037424e40fb808a148c3cc806506761c4c09880790e5a05ec14b861b0872208c2ff849d01b203ea095c4df0ec2138437b84c903aa07ac0f381a10e26058c032872d052e186c27880e90256037c06c86a882c7132427086f709be1d8426a87ab0a7a1af40d0871303ce07ac0ea804509e2206c07480ef054a1e6423681ed026a1aa40d5819702d615bc2798367095a095c1078766826b09bc09e829e826301140f585230f3201e40bd81dd0a49042e13381e910a227fa07cc2a5055e17d438940f380ae1c4c3e780c9052e019408f80790f3210740c781348197097c0db8712815f104c0258279017d02161bb84070d55013e26886f6808f08d410f8088804f0e442df87e8802f074c100824e802b1794004807b02f60046101824c801317944168008801b261c47180f080170d6c042822301e50026006800900fa050c1fe40098056004400481ed04d200342f285b30ade058a004c5e5109200341a7867d002217943e684a50ada15c4033808303c2005c0048015052e0de40fa800b063e032c0578648802b00242f282168013005c00884a50ada020c0f08067001a19f42f2802704aa002410582071052098a004c67d005600442f287cd001a0d3c252856d010628e42a380150852019c1ad89870ade005c01382550ae20cfc4f2800902160fb421b82a2804f07841a785e50f9a07d414c800b063e16d42a4854705d61abc19f4017894a019c006835b130e056a00ac33d004e0d0a006c5e5002e0034023804f01f20052033c56d0ad603aa027c507146e14ca023c0110bca011c0fd8a33143a05fa023c017001a179402782ab0029005e00885e500ce005c0278046802f06c40fd81a51466005a033c1a30bca019c424808280cf17940e1804781f2005a006c67d002217940338131008e013c155800c809f141c0ca40478bca011c1c58a1d0019011e01585e5008e0034287830f114a15542a6804f03f6052c214833c826300442f2841101f20032033c0110bca1f3417d835902620be417b834d0cbe019c0b0846d0a4607840b281f50b460954106808902160fb40ba816905cd05962ce84dd0ca9019e33e80110056179453c8079127a052c2ce8429067a0d041ca8066819f033c0b98370802308ac2f287cd02ca00440b385e50b66136c2b886f104aa0c0c31281a786b6055c0a283fd0546064c11189470299059e2f287cd14e900462f287cd002229d437240118bca1f340b2875b055a004412a802b034e0b8c0b385e50326193c2d940118522004438041a78eaa100c39886810862001c17382eb0e020a9414b80790d5610bc3ab83af02c20f9c40d87cf034e0082156c75502ca032406a86ab031e0a2a0b2c5e5143a17940b280f905dd05962f2853d09b60592155c5e501f10aa6101872d0f4a080c015801d14c6244a14dc5c504e10a3621080a7079d09ae053885a82e705cc13540c5818a15fa145c15702990316062829e80d710ec03582cf028107fe0f683f7064207b45148722829f07fc1264005829e00120a8c151000905360a680048307060c0024185830a001206fc0df0009039607280048327064c002418d831a00120c7c18f0009036606c800481bb0374002413b8276001209cc139000904f609e8004851316e423c42858b7211aa135c5b908c909a62dc8466808316e402042578b7214e2128c5b908d1027e2e7809e849f174c04f424d8ba2027a125c5d5013d090622d809e847f124c04f4237858e027a11ac2bf013d087e15e809e841f117404f420988c2027a0eec1dd013d080e15a809e84030aec04f41ff8a62027a03dc07b013d07de162809e83e7177c04f41e58bb2027a0edc5dd013d)) (q (ReplayFast.packedGroup 6 0x10c0c1815f008a01a4043c0b10151010e11580870e5a024c0218761013a1ed427180670ded027604e807e80871cb41978183030202a400181fd0532010a049c72d010e00de0608093016205ec02287b503e601ec0ca8037013e020c054820f0651024e19780b10e5a038c3da403f807e1a8a043c22b0065010e0b8823f009611fc1c980ee80671cb401987130156029c0218421008a0304049828d04d615d409b817e808701640a3819d0842011406083b70b7e04bc0be80d308ee1f74021847b072e151c0438274815701e43cc83a902c203041db80ab01b6063413a40ab8182216a051ca51015604fa043c457065202240f78110806700cc02cc0b10f6900ce0518045007a1c4c019805901da0a641028113020a061c35481450ecd00ce0dc8045018201e43cc83a902c2021c3e780c90a2606341378033017d028e0608045020e03c40be87130342012c2df853b02ae067c06b83fd01460f2423b40d78756055c06b843a834303c41d58045018201e43cc816104f5067e0ab8004815729442a24081808a0eca000c0ab0001000e040800280a7014c000419b861a000201ec03d0001016602c8000815302a40004039807200020cbc84f0001026e04d8000832b06d40004193837e00020c8c2b7000106361418000831709fc000408f811e00020c2c19b0001060e1b9800083030b0c000417d88820002007c00f000105e61e2800082eb0744000416f867600020b5c1ab000105a6440800082cf0c9c00041638a6a00020a7c525000101160228000829712ac000414784fa000209cc435000104de28d8000826b08e40004131897a0002097c3230001049e5318000824b12e40004121871a000208fc4330001046e4a08000822b1fbc000411391160002086c505000104262848000820f12840004105839a0002080c1cf000103fe288800081e70c5c00040f186320002075c49f000103762468000819f122c00040cd8b020002063c311000103062c28000817f00042c2813680d300042c28068815f00040af809b05220302049c001028e01144458585051a024c2ba82610652079c25540938002058420b8297014e063c119812f0c2a17fc07f81eb097101fe000804502f601ec0f9812b01e2020c04f807f04b221ac2048329041e1102033c20300cd021e38f80008103125c000402980ae0a4c20b844f020a00a42948596803f16cc00f828880c7018c3af406f81b603f4084404d81ba03943544001800214f40a7401b88da0204291824504ad004e07480c700dd00460be804c800303ac00040098bca052a000c13f000202fc004802b01861cb437b801105a61c4a008c01100561cb4065804b0392004c3c68087022e0a943e788bd019202bc3cc401380360042004c0bf000204fc0098093019a00242d481b70ded0336009872d0dc21bec00f87ff0b661c8414780cd033d024e009813f002209cc03c809300121af43cc801b0f1a033c26d8760819f0ea40b081ed082a033c0a285908127004439681070d49000609f8001005604043964001817e04fc00980110392000400486f70026004426d80f30ec1000637080010df606840af82950fa21592000c011002601e43918001012504062df810081af10dc0a640758bc2045406b84f080a301d402840df830a04d202dc07b0dee1d8412a80d88027004426e80df00b6004c0a780ad0ded038e03d817b01c608d414080d90ec104062c386f681bf02fc02d8015029d011e0f980468177080c0e98291017502b612a81f3040602b417385770e7a064c14e816b02ca087447140bf89860042056c1f30406037c173824f02d204d2023c211046a0654023405f90be049a02dc14f00221cb408081e509b61c6c261817b00f6005c0d7809f02ea08dc0444055831a060c044401782f6044a009c0130242043408d823f027221241264013821a005c0338012802f0434009801105a2017a009c10d00aa0a4c090810d047e0804098811f002e0904015804b0b6a16cc17384f30ae2129c00981d680ab043411f811b023e0a64090811b021a08fc008805b00aa093a02dc05b02f50156086811b047e09340a08241021a046c090802b033a08fc173823b04b602b405080bf024a015202dc02b0982016a0a7c01109aa0642090c10d0242046c033405f89aa017a08fc1d9023d019e0a785ff0482019a0a7c23f0251017e02f801c82730b94171818b050d019e11f8067049e15dc0b7405f8986017a094c04b05cd048600884dd0ded046e101810c823308fc0ce829304020b92077c17b008e03ba086c10100221cb401584d50039040637080eb89ba0042061c0c30d79037e11b814e81b307cc435812a802300443d540bb84ce27fc0b281930201027612a805e80cf012c101811680bf08fc0b1402381920532008c72700221c3405d81208023004420f81db00f21e4c2f287a9099229cc01185b7009307b40b0856d0ae2019c236848f03c623ca011c011083e076c02f801901aa1f3c47385e50f52132453980790f2607b40c080810a2e0db41b48367067e012408c8179017e00140118166810313d4279846c80bf1adc00885e501020a5c02f80c901be03643e7865f0372046a02fc297031e053409c85ff00bd020648c86f08023048409480810022027403c8793021a1adc12f81210b6a1d0c06a87cf038e03ac3d4874b002a) (q (ReplayFast.packedGroup 6 0x882001c0010992000400184d1027d001e06680910325000e0cb80010006013c025800700b1002e2648000800f00041c885bf0352009c090810d08fa05040208247022d000e0008003000e015c02740078002013c0018059031e000414b806501ee095402f40038006001437b84d10001001615780bb0522042c06f800701ea0a12001c0030002013c00281b90d7a1f9c3894005800200140fe8403065e1a643a686bd0e26002c3b3819b09920072005c00109d2033c12f80d50f9e25140de81c7011a002c1e182ff01d6041c2b88a12801710fc2fe860d05ae180402880b2800b0514002810502020d5a002c00102ae05141ad800500160d5c2ff805d042604b44c38a0c800b055c1ad80dd006a09b40b282530491000e3c68001009e023c026808f018e03040bc83d302020982000c00d0002004c00280030322028a006c00f0002004c0028003001a00ac39584e10dc10036001800f000203340c8800d0029004e00780010006055401180030002004c00ac0cd02be00a4022826703ee031414e846d03c604d2009c02500521c8406a840b0e2e000c066800102be0114009809704ce061401e839d08620ebc48183bf018a00bc152813280270054001400f80060004066815f04ce024401e400380061cb2002c03900ca05ba001c001000a000c000800f01f601f402c8293055e01b2007c00300020a4c087815f00521e34009883c80071cb40008003000b00cc00740038e5a000400780030002006c048809b0dee070406180d508161d3414d81bb05fe021c2c480eb000a0162001c72d00060004007c1b7002d000e000872d0136057c022801b0d7a1bdc06a81c104e2158408e879908da04d40f1815a800300a40008003019a003c39086fb04be007c37081c10f9e22ac06480c30b6e03841458036803f00ac395887f019a01140b58167023616cc2db8929028a055c29d8357053e041401a83f900d615d4297400f8002000c20f8126800b03b42df8391017a003c0b9812902a60a82001c0050006005e10d8760800b1cb4000800505be0162002c003000200a43c6806f0185000e396800100ce1cb4000800301ce007a001c001000600a4012878d0e9a030c3898761010a035402587cf0376071c0de8005022e137c00e4005854a05241f985c1011608c42f040038e5a00040258053000a0cbc0fe8002800b045c2df839108ee10643cc80f90185000600b8001007e0014370819109c21caa002c00500470644132871a800b008c012817b019a01140b581670df6010c3528055023624a401680cd008a0ecc0ab853b0bae00140a6810503ce0284091404380521c840ff814b03aa079c40d80b90cf500fe39680178002005c01dc1db024d005e00b80010dee01cc019c05900f6036412c812a802f1c4c000801702f60114019832f0652020c03d801e806707f402d800380060072011c17b03ba010a00bc02504be005c00fc0b10039005e03d81f302c6236c00b401b80521e32000c00100460056066801e801b0a242d940018046005400c804701fe042400680010dfa1c4449e843100361c2404984df0e01006e2018589089615641c084df014a0c9428f81ac800300540228001031e00c401d801b09c200ca01dc015014500c608a813f03821f3c064828a800301e408480ff002a0334022801d000229e401884df0ead00c60c7829702d60194430802d13be04140a28668805b01c4044813b0009000600a801d09be05840008297019a0bbc040809f0bfe0262006c023008e042407f802900320034351893d01aa055c034825d0a7609c40dc802d026100360118047021203fc014801900f2003401f8a7901aa1f3c0dc815700d204c429d802d806200b40a8400d8046011c00a8093001a028a010c6bb027e0704455400d804600540238093021203fc2c480190806007401d84df005202dc0228161019a1aac17780d508620ebc0ab87cf031a10ec0de8021001a111415c85c2808f047c011c72d012a008c04380490b121c4c0c780610dee011c039c4e50ec1011e09c804704da01ca030c29700c20a1430e82d905c9018614b80f7054a052440d81d50fa1012601480b502c21e3434c86bd0e9a1c4c06a87cf128a06e40de81c7044e08a409780eb004215bc17f804900ee10bc3b085f107ce00442fc4023869e0d6c030807f0a3202540b08713031e05140ab80a70dee070401187ce814f0a5c12a809880ff018404a835b075e01fc389825f031e055c014819f029a090c0648271037203aa04fc3af02da0624081845f028605da04cc169045a049203fc045083a11b40f68135045e0914081825707aa05740444061805201fc3c686bd0196035413881b90052011403481570ae214ec0c5816b00c1024e022801a80ff1e3435e806f8e261bdc06a8a4480d3069c0ab82b080c3090c0188150808f058402281ed013204ba01ec5b7023603fc308403781fe04244944029845600a2019c0610dbd00a63968033005200f408c8029006d010e0f5814e80671cb40148059007a01fc14b804680531cb401e80330526057c07d81990052108403784950d5207c43fd4029807a030401487990526057c1db87fb107a07c407480fd04ea06cc354839d01e20f4a01ec22b0e5a024c021815f0182011405786f70ec2138c3da803d00d205d410a817c813b03c407280be8127) (ReplayFast.packedGroup 3 0x21324001872b03221cb4001c00b0002001400184cf00c500160058007000a00ea003c7b50002000c3b08005015a134c37b4005800213240068005000e00240008003099e1d7a003c0cd024e063c2d485e5006216da002c00d000e0014006812703f21794010400580320012006c00d00061d82006c4cf00010016000800f001a015c002400d80320034000800f80060bb2006c78d001a03041358094801b002c35e85a900061f5c0fc874d003a09543b0800d00021f3c0dc81c7037a08a4113801103be0a9c03a400d8002000c04e80c901a202fc28a808d01e60a7414f8159027a055c3548767020a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477523 : (runProg 6 (evenMask 217) (s2477523,get4 s2477523 0) p2477523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h22 h26 h28 h30 h52 h58 h60 h64 h90 h93 h110 h125 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u30 (R u26 (R u22 Z1511 22) 26) 30)
  have u14 := (R u30 (R u26 (R u22 Z1517 22) 26) 30)
  have u62 := (R u30 (R u26 (R u22 Z1518 22) 26) 30)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477523 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z991 u28 28) u148 148),(R u60 Z2233 60),Z3359⟩,⟨(R u71 Z327 71),(R (R Z1366 u28 28) u155 155),Z2488,Z3915⟩,⟨Z525,Z1726,(R u22 Z2760 22),Z4038⟩,⟨(R (R Z782 u14 14) u32 32),Z2025,(R u121 Z2977 121),Z4131⟩⟩,⟨⟨(R u1 Z45 1),(R u93 Z1067 93),Z2262,Z3545⟩,⟨(R u71 Z363 71),(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z2591 u116 116),Z3940⟩,⟨Z581,Z1765,Z2811,(R Z4070 u32 32)⟩,⟨Z806,(R u57 Z2070 57),(R u121 Z3038 121),Z4149⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1171 71),(R (R Z2353 u14 14) u62 62),Z3670⟩,⟨(R u65 Z427 65),(R u93 Z1590 93),(R u52 Z2648 52),(R Z3960 u14 14)⟩,⟨(R u93 Z635 93),(R Z1868 u116 116),(R u52 Z2866 52),Z4090⟩,⟨(R u26 (R u22 Z875 22) 26),(R (R Z2141 u58 58) u170 170),(R (R Z3233 u64 64) u191 191),(R u26 (R u22 Z875 22) 26)⟩⟩,⟨⟨Z185,(R u57 (R u26 Z1244 26) 57),Z2427,Z3824⟩,⟨Z479,(R Z1653 u94 94),(R u60 (R u52 Z2665 52) 60),(R Z3984 u32 32)⟩,⟨(R u7 Z725 7),(R u37 Z1910 37),(R u57 Z2925 57),(R Z4112 u62 62)⟩,⟨Z940,(R Z2195 u171 171),Z3300,Z940⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1002,Z2238,Z3386⟩,⟨(R u71 (R Z333 u69 69) 71),Z1390,(R u121 Z2516 121),Z3922⟩,⟨Z538,Z1735,Z2784,Z4042⟩,⟨Z790,Z2031,(R u60 (R u57 Z3000 57) 60),Z4135⟩⟩,⟨⟨(R u65 Z66 65),(R u30 (R u22 Z1093 22) 30),(R Z2272 u124 124),Z3612⟩,⟨(R u71 Z367 71),Z1572,(R u52 Z2600 52),Z3947⟩,⟨Z592,Z1813,Z2833,(R Z4074 u32 32)⟩,⟨(R u1 Z827 1),(R u121 Z2093 121),(R Z3050 u124 124),Z4154⟩⟩,⟨⟨Z141,Z1177,Z2385,Z3749⟩,⟨Z440,(R u93 Z1595 93),(R u60 (R u52 Z2652 52) 60),(R Z3967 u14 14)⟩,⟨Z679,(R u37 Z1885 37),Z2889,Z4095⟩,⟨(R u26 (R u22 Z882 22) 26),Z2158,Z3243,(R u26 (R u22 Z882 22) 26)⟩⟩,⟨⟨Z189,(R u121 Z1276 121),Z2434,Z3868⟩,⟨Z493,Z1657,Z2700,Z3989⟩,⟨(R u71 Z740 71),(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4116⟩,⟨Z948,Z2220,Z3310,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1018 u116 116),(R u60 Z2243 60),Z3427⟩,⟨(R u7 Z339 7),Z1425,(R u121 Z2529 121),Z3927⟩,⟨Z547,Z1752,Z2796,Z4046⟩,⟨Z797,Z2054,(R u57 Z3010 57),Z4140⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1148 7),Z2276,Z3644⟩,⟨(R u1 Z389 1),(R u93 Z1581 93),Z2613,Z3951⟩,⟨Z596,Z1819,Z2841,Z4079⟩,⟨(R u65 Z849 65),(R u121 Z2106 121),(R (R Z3206 u94 94) u125 125),(R Z4160 u62 62)⟩⟩,⟨⟨Z164,Z1217,Z2404,Z3767⟩,⟨(R u26 Z454 26),Z1637,(R u60 (R u52 Z2656 52) 60),(R Z3972 u14 14)⟩,⟨(R (R Z703 u94 94) u110 110),(R u101 Z1892 101),(R Z2908 u116 116),Z4102⟩,⟨(R (R Z911 u86 86) u90 90),Z2167,(R Z3259 u125 125),(R (R Z911 u86 86) u90 90)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R Z2458 u64 64) u176 176),Z3900⟩,⟨Z509,(R u37 (R u1 Z1672 1) 37),(R Z2722 u181 181),Z3993⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z2934 121),Z4120⟩,⟨Z958,Z2224,Z3319,Z958⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1022 u116 116),Z2254,Z3469⟩,⟨(R u7 Z344 7),(R (R Z1444 u90 90) u124 124),(R (R Z2566 u58 58) u178 178),(R Z3935 u62 62)⟩,⟨(R (R Z572 u28 28) u140 140),Z1758,(R Z2803 u86 86),(R Z4066 u32 32)⟩,⟨Z801,Z2059,(R u57 Z3014 57),(R Z4145 u62 62)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1163 71),(R u101 Z2320 101),Z3661⟩,⟨(R u65 Z415 65),Z1585,(R Z2643 u116 116),Z3955⟩,⟨(R u93 Z628 93),Z1845,Z2856,Z4086⟩,⟨Z864,Z2124,Z3211,(R Z4167 u62 62)⟩⟩,⟨⟨Z181,Z1228,Z2414,Z3811⟩,⟨Z467,Z1642,(R u52 Z2660 52),(R Z3976 u14 14)⟩,⟨(R u7 Z713 7),(R u101 Z1899 101),(R u57 Z2921 57),Z4107⟩,⟨Z922,Z2185,Z3292,Z922⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1362 u28 28) u155 155),(R Z2483 u110 110),(R Z3910 u32 32)⟩,⟨Z519,(R u101 (R u65 Z1698 65) 101),(R u101 Z2742 101),Z3998⟩,⟨Z758,(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121),Z4125⟩,⟨Z967,Z2228,Z3324,Z967⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z997,(R u60 Z2235 60),Z3382⟩,⟨(R u71 Z328 71),Z1384,(R u57 Z2493 57),Z3916⟩,⟨Z526,Z1727,(R Z2774 u62 62),Z4039⟩,⟨Z785,Z2026,(R u121 Z2978 121),Z4132⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1072 u69 69) u86 86),Z2264,Z3608⟩,⟨(R u71 Z364 71),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2592,Z3943⟩,⟨Z586,Z1773,Z2815,(R Z4071 u32 32)⟩,⟨Z809,(R u57 Z2074 57),(R u121 Z3039 121),(R Z4151 u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1172 71),(R (R Z2354 u14 14) u62 62),Z3742⟩,⟨(R u65 Z428 65),(R u93 Z1591 93),(R u60 (R u52 Z2649 52) 60),(R Z3963 u14 14)⟩,⟨(R u93 Z641 93),(R Z1869 u116 116),(R (R Z2883 u64 64) u184 184),Z4091⟩,⟨(R u26 Z878 26),(R (R Z2143 u58 58) u170 170),(R (R Z3234 u64 64) u191 191),(R u26 Z878 26)⟩⟩,⟨⟨Z186,(R u57 (R u26 Z1245 26) 57),Z2430,Z3825⟩,⟨Z481,(R Z1654 u94 94),(R u52 Z2666 52),Z3986⟩,⟨(R u71 Z733 71),(R u37 Z1913 37),(R u57 Z2926 57),Z4113⟩,⟨Z944,Z2217,Z3304,Z944⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1004,(R u60 Z2239 60),Z3388⟩,⟨Z334,Z1391,(R u121 Z2519 121),Z3924⟩,⟨Z540,Z1749,Z2790,Z4043⟩,⟨Z794,Z2049,(R u60 (R u57 Z3001 57) 60),Z4136⟩⟩,⟨⟨(R u65 Z67 65),(R u30 (R u22 Z1094 22) 30),(R Z2273 u124 124),Z3613⟩,⟨(R u71 Z368 71),(R (R Z1574 u29 29) u32 32),(R u52 Z2601 52),Z3948⟩,⟨Z593,Z1814,Z2836,(R Z4075 u32 32)⟩,⟨(R u1 Z830 1),(R u121 Z2096 121),(R u57 Z3116 57),(R Z4156 u62 62)⟩⟩,⟨⟨Z158,(R Z1207 u32 32),Z2388,Z3754⟩,⟨(R u26 Z443 26),Z1597,(R u52 Z2653 52),(R Z3968 u14 14)⟩,⟨Z683,(R u37 (R Z1888 u5 5) 37),Z2901,Z4096⟩,⟨(R u26 Z884 26),(R Z2164 u110 110),Z3245,(R u26 Z884 26)⟩⟩,⟨⟨Z190,(R u121 Z1277 121),Z2435,Z3896⟩,⟨Z496,(R Z1658 u94 94),(R u37 Z2703 37),Z3990⟩,⟨(R u71 Z742 71),(R u101 Z1938 101),(R u121 Z2930 121),Z4117⟩,⟨Z950,Z2221,(R Z3311 u124 124),Z950⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1019 u116 116),Z2250,Z3430⟩,⟨(R u7 Z341 7),Z1426,(R u121 Z2532 121),Z3928⟩,⟨(R (R Z569 u28 28) u140 140),Z1753,Z2800,(R Z4048 u62 62)⟩,⟨Z798,Z2055,(R u57 Z3011 57),Z4141⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1149 7),(R u37 Z2278 37),Z3645⟩,⟨(R u1 Z398 1),(R u93 Z1582 93),Z2639,Z3952⟩,⟨Z597,(R u52 Z1821 52),Z2843,Z4080⟩,⟨(R u65 Z851 65),(R u121 Z2109 121),(R (R (R Z3207 u94 94) u110 110) u125 125),Z4161⟩⟩,⟨⟨Z178,Z1225,Z2409,Z3794⟩,⟨Z455,Z1638,(R u52 Z2657 52),(R Z3973 u14 14)⟩,⟨(R (R Z704 u94 94) u110 110),(R u101 Z1895 101),(R Z2910 u116 116),Z4103⟩,⟨(R (R Z915 u86 86) u90 90),(R Z2168 u110 110),(R Z3260 u125 125),(R (R Z915 u86 86) u90 90)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z1341,(R (R Z2460 u64 64) u176 176),Z3905⟩,⟨Z512,(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101),Z3994⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121),Z4121⟩,⟨Z961,Z2225,Z3321,Z961⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1023,Z2256,Z3472⟩,⟨(R Z360 u136 136),(R u93 Z1490 93),(R Z2588 u116 116),(R Z3936 u62 62)⟩,⟨Z575,Z1760,(R Z2805 u86 86),(R Z4067 u32 32)⟩,⟨Z802,Z2061,(R u57 Z3015 57),Z4146⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1165 71),(R (R Z2325 u110 110) u125 125),Z3663⟩,⟨(R u65 Z418 65),Z1586,(R Z2644 u116 116),Z3956⟩,⟨Z629,Z1846,Z2858,Z4087⟩,⟨(R u26 Z866 26),Z2135,Z3226,(R u26 Z866 26)⟩⟩,⟨⟨Z182,(R Z1231 u86 86),Z2418,Z3820⟩,⟨Z470,Z1650,(R u60 (R u52 Z2661 52) 60),(R (R Z3978 u14 14) u62 62)⟩,⟨(R u7 Z714 7),(R u101 Z1901 101),(R u57 Z2922 57),Z4108⟩,⟨Z926,(R Z2191 u171 171),Z3293,Z926⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1363 u28 28) u155 155),(R Z2484 u110 110),Z3912⟩,⟨Z520,(R u101 (R u65 Z1703 65) 101),(R u101 Z2745 101),(R Z4035 u32 32)⟩,⟨Z765,(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121),(R Z4128 u62 62)⟩,⟨Z969,(R u60 Z2229 60),Z3327,Z969⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z998,Z2236,Z3384⟩,⟨(R u71 Z330 71),Z1388,(R u57 Z2497 57),Z3919⟩,⟨Z529,Z1730,Z2780,Z4040⟩,⟨Z787,Z2028,(R u121 Z2980 121),Z4133⟩⟩,⟨⟨(R u65 Z64 65),(R u30 (R u22 Z1081 22) 30),Z2267,Z3609⟩,⟨(R u71 Z365 71),Z1553,(R Z2593 u116 116),(R Z3945 u32 32)⟩,⟨Z588,Z1788,Z2817,(R Z4072 u32 32)⟩,⟨Z811,(R u57 Z2076 57),(R u121 Z3040 121),Z4152⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1174 71),Z2382,Z3743⟩,⟨(R u65 Z431 65),(R u93 Z1592 93),(R u52 Z2650 52),(R (R Z3965 u14 14) u32 32)⟩,⟨(R u93 Z644 93),(R Z1870 u116 116),Z2887,Z4092⟩,⟨(R u26 Z879 26),Z2145,(R (R Z3235 u64 64) u191 191),(R u26 Z879 26)⟩⟩,⟨⟨Z187,(R u57 Z1251 57),Z2432,Z3854⟩,⟨Z484,(R Z1655 u94 94),(R u60 (R u52 Z2667 52) 60),Z3987⟩,⟨(R u71 Z736 71),(R u101 Z1932 101),(R u57 Z2927 57),Z4114⟩,⟨Z945,Z2218,Z3305,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1008,(R u60 Z2240 60),Z3390⟩,⟨(R u7 Z336 7),Z1392,(R u121 Z2523 121),Z3925⟩,⟨Z541,Z1750,Z2791,Z4044⟩,⟨Z795,Z2050,(R u60 (R u57 Z3002 57) 60),(R Z4138 u62 62)⟩⟩,⟨⟨(R u65 Z68 65),(R (R u22 Z1099 22) u150 150),(R Z2274 u124 124),Z3632⟩,⟨(R u71 Z370 71),(R (R Z1577 u29 29) u32 32),(R u52 Z2604 52),Z3949⟩,⟨Z594,Z1817,Z2837,(R (R Z4077 u32 32) u62 62)⟩,⟨(R u65 Z840 65),(R u121 Z2100 121),(R u57 Z3117 57),Z4157⟩⟩,⟨⟨Z159,Z1213,Z2389,Z3755⟩,⟨Z444,Z1598,(R u52 Z2654 52),(R Z3969 u14 14)⟩,⟨(R (R Z701 u94 94) u110 110),(R u101 Z1890 101),(R Z2906 u116 116),(R Z4099 u62 62)⟩,⟨Z894,(R Z2165 u110 110),Z3246,Z894⟩⟩,⟨⟨Z284,(R u121 (R u93 Z1279 93) 121),Z2439,(R Z3897 u14 14)⟩,⟨Z499,Z1659,(R u37 Z2712 37),Z3991⟩,⟨(R u71 Z745 71),(R u101 Z1941 101),(R u121 Z2932 121),Z4118⟩,⟨Z952,Z2222,(R Z3315 u124 124),Z952⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1020 u116 116),Z2251,Z3443⟩,⟨(R u7 Z342 7),Z1428,Z2537,Z3930⟩,⟨(R (R Z570 u28 28) u140 140),Z1754,(R Z2801 u86 86),Z4049⟩,⟨Z799,Z2056,(R u57 Z3012 57),Z4142⟩⟩,⟨⟨Z87,(R u71 Z1158 71),(R u101 Z2313 101),Z3649⟩,⟨(R u1 Z401 1),(R u93 Z1583 93),(R Z2641 u116 116),Z3953⟩,⟨Z598,Z1822,Z2850,Z4083⟩,⟨(R u65 Z856 65),Z2112,(R (R (R Z3208 u94 94) u110 110) u125 125),(R Z4163 u62 62)⟩⟩,⟨⟨Z179,Z1226,Z2411,Z3795⟩,⟨(R u26 Z456 26),Z1639,(R u60 (R u52 Z2658 52) 60),(R Z3974 u14 14)⟩,⟨(R u7 Z707 7),(R u101 Z1896 101),(R Z2911 u116 116),Z4105⟩,⟨Z917,(R Z2169 u110 110),(R Z3261 u125 125),Z917⟩⟩,⟨⟨(R u7 Z304 7),Z1353,Z2468,Z3906⟩,⟨Z514,(R u37 (R u1 Z1678 1) 37),(R u101 Z2732 101),Z3995⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121),Z4123⟩,⟨Z964,(R u60 Z2226 60),Z3322,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u93 Z1060 93),Z2258,Z3500⟩,⟨(R u71 Z361 71),(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z2589 u116 116),Z3938⟩,⟨Z577,Z1761,Z2806,(R Z4068 u32 32)⟩,⟨Z803,Z2064,(R u121 Z3036 121),Z4147⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1167 71),Z2330,Z3665⟩,⟨(R u65 Z421 65),Z1588,(R Z2645 u116 116),(R Z3958 u62 62)⟩,⟨(R u93 Z631 93),(R Z1865 u116 116),Z2859,Z4088⟩,⟨(R u26 (R u22 Z869 22) 26),(R (R Z2138 u58 58) u170 170),Z3227,(R u26 (R u22 Z869 22) 26)⟩⟩,⟨⟨Z183,Z1235,Z2420,Z3821⟩,⟨Z473,Z1651,(R u60 (R u52 Z2662 52) 60),(R Z3979 u14 14)⟩,⟨(R u7 Z722 7),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4109⟩,⟨Z932,(R Z2193 u171 171),Z3294,Z932⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1364 u28 28) u155 155),(R Z2485 u110 110),Z3913⟩,⟨Z522,(R u101 (R u65 Z1704 65) 101),(R Z2748 u125 125),Z4036⟩,⟨Z776,(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121),(R Z4129 u62 62)⟩,⟨Z970,Z2230,Z3328,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z999,(R u60 Z2237 60),Z3385⟩,⟨(R u71 Z332 71),Z1389,Z2511,Z3920⟩,⟨Z535,Z1732,Z2781,Z4041⟩,⟨Z788,Z2029,Z2999,Z4134⟩⟩,⟨⟨(R u65 Z65 65),(R u30 (R u22 Z1087 22) 30),(R Z2270 u124 124),Z3610⟩,⟨(R u71 Z366 71),Z1571,Z2594,Z3946⟩,⟨Z591,Z1799,Z2829,(R Z4073 u32 32)⟩,⟨(R u1 Z814 1),(R u57 Z2080 57),(R u121 Z3041 121),Z4153⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1175 71),Z2383,Z3746⟩,⟨Z436,(R u93 Z1594 93),(R u52 Z2651 52),(R Z3966 u14 14)⟩,⟨(R Z647 u69 69),(R u37 Z1876 37),Z2888,Z4094⟩,⟨(R u26 (R u22 Z881 22) 26),Z2147,(R (R Z3236 u64 64) u191 191),(R u26 (R u22 Z881 22) 26)⟩⟩,⟨⟨Z188,(R u121 (R u93 Z1274 93) 121),Z2433,Z3866⟩,⟨(R Z490 u90 90),(R Z1656 u94 94),(R u52 Z2670 52),Z3988⟩,⟨(R u71 Z739 71),(R u101 Z1934 101),(R u57 Z2928 57),Z4115⟩,⟨Z947,Z2219,Z3306,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1017,(R u60 Z2242 60),Z3424⟩,⟨(R u7 Z338 7),Z1393,(R u121 Z2525 121),Z3926⟩,⟨Z546,Z1751,Z2793,Z4045⟩,⟨Z796,Z2051,(R u60 (R u57 Z3003 57) 60),Z4139⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1146 7),(R Z2275 u124 124),Z3633⟩,⟨Z386,(R u93 Z1580 93),Z2606,Z3950⟩,⟨Z595,Z1818,Z2839,(R Z4078 u32 32)⟩,⟨(R u65 Z843 65),(R u121 Z2102 121),(R (R Z3205 u110 110) u125 125),Z4158⟩⟩,⟨⟨Z161,Z1215,Z2392,Z3756⟩,⟨(R u26 Z450 26),Z1604,(R u60 (R u52 Z2655 52) 60),(R Z3971 u14 14)⟩,⟨(R (R Z702 u94 94) u110 110),(R u101 Z1891 101),(R Z2907 u116 116),(R Z4100 u62 62)⟩,⟨Z906,(R Z2166 u110 110),(R Z3258 u125 125),Z906⟩⟩,⟨⟨Z288,(R u121 (R u93 Z1280 93) 121),(R (R Z2456 u64 64) u176 176),(R Z3898 u14 14)⟩,⟨Z503,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37),Z3992⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1962 7) 37),(R u121 Z2933 121),Z4119⟩,⟨Z956,Z2223,Z3318,Z956⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1021 u116 116),Z2253,Z3449⟩,⟨(R u7 Z343 7),Z1437,Z2541,Z3932⟩,⟨(R (R Z571 u28 28) u140 140),Z1755,(R Z2802 u86 86),(R Z4065 u32 32)⟩,⟨Z800,Z2057,(R u57 Z3013 57),Z4143⟩⟩,⟨⟨Z88,(R u71 Z1161 71),(R u101 Z2317 101),Z3651⟩,⟨(R Z410 u137 137),Z1584,(R Z2642 u116 116),Z3954⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R Z1840 u164 164),Z2855,Z4085⟩,⟨Z859,Z2117,(R (R (R Z3209 u94 94) u110 110) u125 125),Z4164⟩⟩,⟨⟨Z180,Z1227,Z2412,Z3810⟩,⟨(R u26 Z460 26),Z1641,(R u52 Z2659 52),(R Z3975 u14 14)⟩,⟨(R u7 Z710 7),(R u101 Z1898 101),(R u57 Z2919 57),Z4106⟩,⟨Z919,Z2170,(R Z3263 u125 125),Z919⟩⟩,⟨⟨(R u7 Z314 7),Z1358,(R Z2482 u110 110),(R Z3909 u32 32)⟩,⟨Z515,(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101),(R Z3997 u62 62)⟩,⟨Z754,(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121),Z4124⟩,⟨Z966,Z2227,Z3323,Z966⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u93 Z1064 93),Z2260,Z3505⟩,⟨(R u71 Z362 71),(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z2590 u116 116),(R Z3939 u14 14)⟩,⟨Z579,Z1763,Z2808,(R Z4069 u32 32)⟩,⟨Z804,(R u57 Z2067 57),(R u121 Z3037 121),Z4148⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1169 71),Z2340,Z3666⟩,⟨(R u65 Z424 65),Z1589,Z2646,Z3959⟩,⟨Z632,(R Z1867 u116 116),(R u52 Z2860 52),Z4089⟩,⟨(R u26 Z873 26),(R (R Z2140 u58 58) u170 170),(R (R Z3232 u64 64) u191 191),(R u26 Z873 26)⟩⟩,⟨⟨Z184,(R u57 (R u26 Z1239 26) 57),Z2421,Z3823⟩,⟨Z477,Z1652,(R u60 (R u52 Z2664 52) 60),Z3982⟩,⟨(R u7 Z723 7),(R u37 Z1907 37),(R u57 Z2924 57),Z4110⟩,⟨Z935,(R Z2194 u171 171),Z3299,Z935⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1365 u28 28) u155 155),(R Z2487 u110 110),Z3914⟩,⟨Z523,Z1712,Z2753,Z4037⟩,⟨(R (R Z779 u14 14) u32 32),Z2011,(R (R u121 Z2945 121) u125 125),Z4130⟩,⟨Z973,(R u60 Z2231 60),Z3351,Z973⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477523 ok2477523)
