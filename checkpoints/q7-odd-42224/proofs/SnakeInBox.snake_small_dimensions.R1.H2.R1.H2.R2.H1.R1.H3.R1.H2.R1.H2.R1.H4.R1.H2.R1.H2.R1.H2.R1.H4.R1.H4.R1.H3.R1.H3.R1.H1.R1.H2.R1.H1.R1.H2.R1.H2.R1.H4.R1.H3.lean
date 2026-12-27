import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2470950 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301640199) (lf 155653) (lf 155653)) (lf 99517145063557) (lf 44535120453641) (lf 15906726115)) (node (node (lf 7379454313395251101828) (lf 16912908412) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707655931444491223180) (lf 14027432081) (lf 811091)) (node (node (lf 30238247673875) (lf 126458199326806) (lf 30238247673875) (lf 30238247673875)) (lf 99517749035156) (lf 549490837693284378) (lf 141304358756543)) (node (lf 3468267126628559306774) (lf 140200686117047) (lf 15504007331) (lf 3350935))) (node (node (node (lf 1409359877) (lf 10201194520) (lf 1409359877) (lf 1409359877)) (lf 88858040197222780681601030) (lf 630851) (lf 130307900350637)) (node (node (lf 1302663) (lf 109964048269376) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 1777875) (lf 1040503)) (node (lf 100615985488019) (lf 105015642841255) (lf 138553499271372) (lf 141304224555201)) (node (lf 53328528793625) (lf 35738289143840) (lf 1892455) (lf 3211601))) (node (node (node (lf 13221666949) (lf 13892911144) (lf 13221666949) (lf 13221666949)) (lf 57727649128487) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 11879456905) (lf 15033172035) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 122610110881991) (lf 1144050110474928310)) (node (lf 88520954929289) (lf 106115288703145) (lf 140202833862815) (lf 3260685)) (node (lf 123705863905425) (lf 565315) (lf 8781695141208057757862) (lf 3260783))) (node (node (node (lf 22541666230281) (lf 15033794656) (lf 22541666230281) (lf 22541666230281)) (lf 8560118005452542083208) (lf 663631) (lf 16040730801)) (node (node (lf 12013723795) (lf 138551887888456) (lf 12013723795) (lf 12013723795)) (lf 1378131176212152338) (lf 53332287234073) (lf 2072701)) (node (lf 4093911061) (lf 1564735) (lf 15101272273) (lf 3178789)) (node (lf 15235113123) (lf 13490495621) (lf 128108608659657) (lf 12214919222)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 3837319128084159971336) (lf 16040943787)) (node (node (lf 112161729937549) (lf 13087719478) (lf 112161729937549) (lf 112161729937549)) (lf 1433647) (lf 15101206673) (lf 2056439)) (node (node (lf 47832447000599) (lf 126458870415456) (lf 47832447000599) (lf 47832447000599)) (lf 30239992635415) (lf 1794203) (lf 9445881521099733975230)) (node (lf 14966595743) (lf 12819292319) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 2483134469) (lf 125354526933016) (lf 2483134469) (lf 2483134469)) (lf 100617059377319) (lf 876623) (lf 15906676909)) (node (node (lf 927837191354318982) (lf 123158187999296) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 1777861) (lf 8523800679)) (node (lf 7895918115861830975622) (lf 7010591510958326464662) (lf 53332690034719) (lf 3187075)) (node (lf 6509830169) (lf 106115691389089) (lf 56631493189671) (lf 3277139))) (node (node (node (lf 73735) (lf 126455112319016) (lf 73735) (lf 73735)) (lf 468400752277372936) (lf 7315496973) (lf 16040943791)) (node (node (lf 14027202705) (lf 15435874371) (lf 14027202705) (lf 14027202705)) (lf 97318390276241) (lf 9076798002144061571222) (lf 8389615707)) (node (lf 7969714099905612644488) (lf 864792845495992472) (lf 9371954918371161129118) (lf 3244303)) (node (lf 1008911880453079184) (lf 1614019) (lf 1908841) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 17047060606) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96218878664867) (lf 1712335) (lf 1153052362330144976)) (node (node (lf 1677893651) (lf 15033172047) (lf 1677893651) (lf 1677893651)) (lf 12148170899) (lf 14564384969) (lf 68727664902204)) (node (lf 32987093827596) (lf 69823350956079) (lf 17248821409) (lf 3326245)) (node (lf 55528088969221) (lf 1630279) (lf 128108608430249) (lf 1597447)))) (node (node (node (node (lf 1597573) (lf 92369177608216) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 128107668906183) (lf 68726792478821)) (node (node (lf 647185) (lf 117659958689846) (lf 647185) (lf 647185)) (lf 7449485359) (lf 5839151123) (lf 2056419)) (node (node (lf 84023517438318590189256710) (lf 138553766936676) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 531458844581576726) (lf 16846119067) (lf 17249067261)) (node (lf 12819095703) (lf 140200551833775) (lf 486445941139210276) (lf 3342663))) (node (node (node (lf 9463472261) (lf 11544100904) (lf 9463472261) (lf 9463472261)) (lf 127005875298467) (lf 1794253) (lf 139104127590605)) (node (node (lf 3288473609) (lf 139650862661696) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 118761350267028) (lf 7986798647)) (node (lf 13745439023113) (lf 9076653869361651826838) (lf 69825364451415) (lf 3252619)) (node (lf 35736342700049) (lf 141300197695665) (lf 4353900032388126785574) (lf 3318163))) (node (node (node (lf 1122439) (lf 12215222326) (lf 1122439) (lf 1122439)) (lf 101716705222823) (lf 14027432077) (lf 140203773485287)) (node (node (lf 1812111379) (lf 17046683715) (lf 1812111379) (lf 1812111379)) (lf 11879686289) (lf 1777753) (lf 16980599019)) (node (lf 7969822190145161560200) (lf 12819194011) (lf 53332622901328) (lf 3195157)) (node (lf 3615787041520735256611) (lf 1613893) (lf 7047274569) (lf 10201653272))) (node (node (node (lf 92919001325701) (lf 1597620) (lf 92919001325701) (lf 92919001325701)) (lf 15772000427) (lf 1712209) (lf 1153052362061512880)) (node (node (lf 10268876947) (lf 15435874383) (lf 10268876947) (lf 10268876947)) (lf 1466531) (lf 119311441666201) (lf 69827243663455)) (node (lf 4228128799) (lf 11732696719620923834398) (lf 7181475939) (lf 3211569)) (node (lf 99517145063587) (lf 98531217821735768159698950) (lf 15638012073) (lf 13422878792)))) (node (node (node (node (lf 1597587) (lf 105563317338136) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 8560262138234951729288) (lf 15906726117)) (node (node (lf 1187975) (lf 138550679928886) (lf 1187975) (lf 1187975)) (lf 4058562945784431853606) (lf 1728659) (lf 1859763)) (node (node (lf 118207768879251) (lf 139654889193596) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 1843405) (lf 17249067201)) (node (lf 2214846489) (lf 35738356260913) (lf 1062977070778040484) (lf 3260747))) (node (node (node (lf 10000375941) (lf 11274838056) (lf 10000375941) (lf 10000375941)) (lf 8486322021408760414342) (lf 1794243) (lf 9298226494919463764140)) (node (node (lf 5436219409) (lf 1597519) (lf 5436219409) (lf 5436219409)) (lf 1369129474381430800) (lf 4353854988144777773126) (lf 17114783927)) (node (lf 396334361072549896) (lf 101717107974297) (lf 123710025195735) (lf 3178761)) (node (lf 106113677910169) (lf 1153027620231053472) (lf 131407277777095) (lf 3244397))) (node (node (node (lf 1122313) (lf 13423181896) (lf 1122313) (lf 1122313)) (lf 128104984289445) (lf 1941709) (lf 17248936173)) (node (node (lf 10134659219) (lf 117661166649416) (lf 10134659219) (lf 10134659219)) (lf 12953460881) (lf 5973401673) (lf 17114816731)) (node (lf 14698143899) (lf 137451705548954) (lf 53332220182560) (lf 3277079)) (node (lf 15235063971) (lf 11953940561512599404548) (lf 7047258153) (lf 1409159))) (node (node (node (lf 110512261177481) (lf 14362771542) (lf 110512261177481) (lf 110512261177481)) (lf 97318390292645) (lf 12396576851988690042896) (lf 974899)) (node (node (lf 12147957909) (lf 17046683727) (lf 12147957909) (lf 12147957909)) (lf 101716973625493) (lf 123709622395033) (lf 572024230805094462)) (node (lf 6375596059) (lf 12953575583) (lf 15504023779) (lf 3195187)) (node (lf 125906229436579) (lf 8486466157489704943750) (lf 7315742819) (lf 14362001415))))) (node (node (node (node (node (lf 548869) (lf 15301927012) (lf 548869) (lf 548869)) (lf 125906229469349) (lf 44535120437257) (lf 16846266603)) (node (node (lf 1207006482650996740) (lf 17047126142) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1062946280693907596) (lf 15101206729) (lf 811059)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 101167217803412) (lf 1827035) (lf 140203773386943)) (node (lf 10805829787) (lf 140200686117039) (lf 15772442787) (lf 3178821))) (node (node (node (lf 2483101701) (lf 13892780056) (lf 2483101701) (lf 2483101701)) (lf 88859811084653856798556166) (lf 745549) (lf 139104127639725)) (node (node (lf 1433759) (lf 12885549120) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 14564352197) (lf 974951)) (node (lf 118209782145171) (lf 105015642841239) (lf 1826911) (lf 17248821441)) (node (lf 53330676293663) (lf 35738289045536) (lf 61029942616135) (lf 3293521))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 5436448837) (lf 13503584176538449985582)) (node (node (lf 14026940553) (lf 15033983072) (lf 14026940553) (lf 14026940553)) (lf 11879702697) (lf 135804653068439) (lf 2056315)) (node (lf 119307817394327) (lf 106115288703129) (lf 140202699612375) (lf 3326221)) (node (lf 123708011454617) (lf 581699) (lf 9076843046387410583718) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 15302230116) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034123400) (lf 647239) (lf 17248919785)) (node (node (lf 14161240211) (lf 139651399532616) (lf 14161240211) (lf 14161240211)) (lf 12282405043) (lf 6510288921) (lf 8389607532)) (node (lf 17593931038732) (lf 35738356211759) (lf 17248821465) (lf 3195173)) (node (lf 8338730055520019054755) (lf 15369609413) (lf 128108608659625) (lf 12885426183)))) (node (node (node (node (lf 1106053) (lf 16912539772) (lf 1106053) (lf 1106053)) (lf 125905692565637) (lf 3837319128084159954952) (lf 15772442795)) (node (node (lf 112161729912964) (lf 109963377180726) (lf 112161729912964) (lf 112161729912964)) (lf 3288719403) (lf 8265082710607389065360) (lf 2023651)) (node (node (lf 47832446984211) (lf 138553498501216) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 14967070931) (lf 9445881521099197104318)) (node (lf 10671579287) (lf 17114325175) (lf 486445941139456068) (lf 3227975))) (node (node (node (lf 2483200005) (lf 126454038577176) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 745539) (lf 16980484301)) (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 1777813) (lf 8523800663)) (node (lf 7896026205551422750854) (lf 9076653869361651925158) (lf 69825498701911) (lf 3195139)) (node (lf 4362346513) (lf 141300197744825) (lf 61029808136231) (lf 3211615))) (node (node (node (lf 188423) (lf 138549740404776) (lf 188423) (lf 188423)) (lf 468400752277356552) (lf 14027432133) (lf 17114718439)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686313) (lf 9076770979996205891734) (lf 8523833451)) (node (lf 7969822190145161576596) (lf 833265998702641304) (lf 9371950412022486253726) (lf 3260687)) (node (lf 1335331) (lf 1630403) (lf 7047274597) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 12215287862) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745468587) (lf 1695943) (lf 1153052362330144944)) (node (node (lf 1677893637) (lf 15034081376) (lf 1677893637) (lf 1677893637)) (lf 1499315) (lf 14564384921) (lf 8389492796)) (node (lf 32987496480780) (lf 69823350956063) (lf 9445746397715736690848) (lf 3309863)) (node (lf 1315073083908046852) (lf 56630687899719) (lf 15638241481) (lf 1105987)))) (node (node (node (node (lf 1204359) (lf 11543969816) (lf 1204359) (lf 1204359)) (lf 30239321546787) (lf 8560262142083443769540) (lf 68726792429645)) (node (node (lf 647199) (lf 123157516910646) (lf 647199) (lf 647199)) (lf 4228243495) (lf 12470404365078690807826) (lf 2056403)) (node (node (lf 84023517546408279781031942) (lf 139653278580836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 531454995955236886) (lf 1843419) (lf 141304359002337)) (node (lf 14966579351) (lf 140200551833759) (lf 128108474425541) (lf 3162443))) (node (node (node (lf 10000343173) (lf 12080971816) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 1925325) (lf 139104127590573)) (node (node (lf 5435957257) (lf 13422362691) (lf 5435957257) (lf 5435957257)) (lf 35737416622121) (lf 1761367) (lf 7986667575)) (node (lf 18143619768329) (lf 9076653868811560468630) (lf 69825364418591) (lf 3285391)) (node (lf 53328528744465) (lf 869299194036617376) (lf 4353927054535982366758) (lf 3342687))) (node (node (node (lf 1237127) (lf 12886310976) (lf 1237127) (lf 1237127)) (lf 97318121824393) (lf 1679557) (lf 140203773485231)) (node (node (lf 5570207763) (lf 17047249022) (lf 5570207763) (lf 5570207763)) (lf 106114751733905) (lf 53332287348809) (lf 16980599003)) (node (lf 1269787) (lf 104465551409306) (lf 53332622901280) (lf 3277077)) (node (lf 11208532131) (lf 55530505183301) (lf 7047274537) (lf 11274616839))) (node (node (node (lf 110511187370117) (lf 13423247432) (lf 110511187370117) (lf 110511187370117)) (lf 15772016811) (lf 53331750395977) (lf 1153051262549885104)) (node (node (lf 12147925139) (lf 15436734566) (lf 12147925139) (lf 12147925139)) (lf 1466515) (lf 15101272265) (lf 69827243663423)) (node (lf 6375612447) (lf 11732696719070564040734) (lf 6778806307) (lf 3244337)) (node (lf 125905424130211) (lf 127008023060679) (lf 1049465172316979368) (lf 1695751)))) (node (node (node (node (lf 1597603) (lf 10201096216) (lf 1597603) (lf 1597603)) (lf 56628540153895) (lf 8560262142083443769480) (lf 16980484331)) (node (node (lf 1302673) (lf 139650191573046) (lf 1302673) (lf 1302673)) (lf 11879702699) (lf 14698602707) (lf 1728691)) (node (lf 100615985504407) (lf 135802505339063) (lf 2072801) (lf 141304358772929)) (node (lf 4362346527) (lf 35738356260897) (lf 1044961022799544484) (lf 3293515))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 8486322024707295297670) (lf 1925315) (lf 1957999)) (node (node (lf 10805715085) (lf 1695939) (lf 10805715085) (lf 10805715085)) (lf 97318524526761) (lf 4353854988144777773078) (lf 16577781975)) (node (lf 396334361072533512) (lf 106115288719529) (lf 140202833862875) (lf 3211529)) (node (lf 123705863954585) (lf 9445602264933327044768) (lf 131407143526567) (lf 3309933))) (node (node (node (lf 22541666164741) (lf 1409103) (lf 22541666164741) (lf 22541666164741)) (lf 6789194545579406164104) (lf 1679501) (lf 16040960177)) (node (node (lf 10403094675) (lf 123158724870216) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 48934106505241) (lf 2089211)) (node (lf 14698111123) (lf 137450900242586) (lf 15101321425) (lf 3326231)) (node (lf 11476983971) (lf 13758963909) (lf 57731139051561) (lf 1474567))) (node (node (node (lf 110512261243017) (lf 15033860192) (lf 110512261243017) (lf 110512261243017)) (lf 130304007577771) (lf 12396644407632502292496) (lf 1007715)) (node (node (lf 12147925125) (lf 17047347326) (lf 12147925125) (lf 12147925125)) (lf 101167217918116) (lf 1008925627905540248) (lf 572024230804963390)) (node (lf 4228112407) (lf 17114341567) (lf 15772459235) (lf 3195197)) (node (lf 99517413531813) (lf 1646665) (lf 8255283307) (lf 14362402902))))) (node (node (node (node (node (lf 548883) (lf 15435874311) (lf 548883) (lf 548883)) (lf 125905424130181) (lf 3837319128084159971396) (lf 15906726059)) (node (node (lf 95117487743109) (lf 105565330604086) (lf 95117487743109) (lf 95117487743109)) (lf 1062944631225090188) (lf 123709085524113) (lf 679987)) (node (node (lf 30238650343447) (lf 139652339056726) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 1794259) (lf 9445881521099734106334)) (node (lf 10805829783) (lf 140200686117023) (lf 8634112179769926238370) (lf 3195205))) (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (lf 100616656707747) (lf 876621) (lf 16980484325)) (node (node (lf 1695903) (lf 13893107776) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 1728709) (lf 974935)) (node (lf 118209782210711) (lf 105015642742935) (lf 53332690034775) (lf 1157564759124213952)) (node (lf 2214797329) (lf 35738154827808) (lf 57731273252903) (lf 3342673))) (node (node (node (lf 7231862348606289805445) (lf 123156577386536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468400752277372964) (lf 7315529805) (lf 16040943847)) (node (node (lf 11879587985) (lf 15301640259) (lf 11879587985) (lf 11879587985)) (lf 12953460911) (lf 9076798002144061571270) (lf 8523849851)) (node (lf 119309428007063) (lf 101716973658265) (lf 140202699579551) (lf 3162383)) (node (lf 123708011454609) (lf 680003) (lf 9076870068535266164902) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 15436447846) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034107016) (lf 778319) (lf 15906709681)) (node (node (lf 7748434236364146507923) (lf 14362001487) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482931) (lf 5973286937) (lf 68727664902204)) (node (lf 32987496529940) (lf 35738356211743) (lf 17248821457) (lf 3227941)) (node (lf 1351717) (lf 15369543813) (lf 15638257865) (lf 12886007872)))) (node (node (node (node (lf 1204357) (lf 17046683655) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 114912455614661) (lf 9224444023324234498218)) (node (node (lf 253969) (lf 12214460470) (lf 253969) (lf 253969)) (lf 3288719399) (lf 1728595) (lf 2023635)) (node (node (lf 47832447049751) (lf 139653010145376) (lf 47832447049751) (lf 47832447049751)) (lf 279253416822489110) (lf 16846151899) (lf 9445881518900173848766)) (node (lf 12819095707) (lf 17114325167) (lf 486445941139456036) (lf 3260743))) (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 12175328519692063703106) (lf 16980484269)) (node (node (lf 3288473613) (lf 126456722931776) (lf 3288473613) (lf 3288473613)) (lf 16040583343) (lf 14564237461) (lf 8523800631)) (node (lf 1253401) (lf 9076653869361651925142) (lf 53332690001951) (lf 3219847)) (node (lf 6509830161) (lf 141300197744817) (lf 4353927054535982596166) (lf 3244383))) (node (node (node (lf 319495) (lf 139649252048936) (lf 319495) (lf 319495)) (lf 92919941079177) (lf 1712333) (lf 16040911023)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 9076798002144061472918) (lf 8523833435)) (node (lf 7969822186296669536392) (lf 864792845495894168) (lf 1843297) (lf 3293455)) (node (lf 2617548835) (lf 1728707) (lf 57731273498697) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 12886376512) (lf 84122371432581) (lf 84122371432581)) (lf 11611234467) (lf 1827023) (lf 1071986469257216176)) (node (node (lf 1243006692703223812) (lf 15301640271) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 12282388643) (lf 123709622509769) (lf 140754468946156)) (node (lf 1302559) (lf 69823216672815) (lf 1859683) (lf 3326247)) (node (lf 1315106069256880132) (lf 98530627489893313900199942) (lf 15638241449) (lf 1597575)))) (node (node (node (node (lf 1335431) (lf 12080840728) (lf 1335431) (lf 1335431)) (lf 56627600613411) (lf 7969930299079227113608) (lf 1639370194860933196)) (node (node (lf 647215) (lf 125356540198966) (lf 647215) (lf 647215)) (lf 7449468967) (lf 1761491) (lf 2056371)) (node (node (lf 87421443301523) (lf 138553901154406) (lf 87421443301523) (lf 87421443301523)) (lf 531458844581478422) (lf 16980386011) (lf 141304359002305)) (node (lf 14966841503) (lf 9371810785588483047582) (lf 128108474179749) (lf 3195211))) (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 1794255) (lf 130307497500845)) (node (node (lf 3288604689) (lf 13423370312) (lf 3288604689) (lf 3288604689)) (lf 35737416572945) (lf 47834326425623) (lf 17114783975)) (node (lf 396334361072549908) (lf 106115288719541) (lf 105785658228184424664121374) (lf 3326211)) (node (lf 53330676293657) (lf 1153027620231119024) (lf 128108608643239) (lf 3178861))) (node (node (node (lf 1368199) (lf 1409091) (lf 1368199) (lf 1368199)) (lf 128105521160359) (lf 15906480325) (lf 140203773452463)) (node (node (lf 1812127763) (lf 13422420040) (lf 1812127763) (lf 1812127763)) (lf 12953460905) (lf 6510288983) (lf 2072827)) (node (lf 1270064574955216914) (lf 137451705614506) (lf 53332622835744) (lf 3211543)) (node (lf 11476967587) (lf 55530236715013) (lf 57731273269289) (lf 11275395112))) (node (node (node (lf 92919001391241) (lf 1474639) (lf 92919001391241) (lf 92919001391241)) (lf 15771984035) (lf 53331750395921) (lf 1007735)) (node (node (lf 99516071190661) (lf 16912449615) (lf 99516071190661) (lf 99516071190661)) (lf 101716973740197) (lf 15101272217) (lf 69826438225983)) (node (lf 2080595991) (lf 12953575607) (lf 7181492323) (lf 3309873)) (node (lf 99517413499043) (lf 7896134315035445444742) (lf 1925227) (lf 1105999)))) (node (node (node (node (lf 873787397950718084) (lf 13087473688) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540137507) (lf 8560262142083443753096) (lf 15906726061)) (node (node (lf 1433745) (lf 12885450816) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 14430134419) (lf 1126035161941164210)) (node (lf 118208171548823) (lf 135802102669479) (lf 16980385997) (lf 17249050849)) (node (lf 6509830175) (lf 35738356162593) (lf 1062975421309026468) (lf 3342667))) (node (node (node (lf 13221601413) (lf 109962437656616) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 1925339) (lf 69826438324327)) (node (node (lf 14026940557) (lf 14362001475) (lf 14026940557) (lf 14026940557)) (lf 106114751783085) (lf 4353827965996922093590) (lf 16577781943)) (node (lf 84122774184073) (lf 106115288719513) (lf 140202833862871) (lf 3326217)) (node (lf 123708011454623) (lf 1153027619828400288) (lf 9076870068535266394310) (lf 3162479))) (node (node (node (lf 40133852209157) (lf 1695916) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034123428) (lf 15906480269) (lf 17248936169)) (node (node (lf 12013707411) (lf 125357748158536) (lf 12013707411) (lf 12013707411)) (lf 3691405347) (lf 5973401625) (lf 2056427)) (node (lf 119857371898002) (lf 8389140541) (lf 17248821471) (lf 3195163)) (node (lf 12013854883) (lf 125907840344261) (lf 7047028777) (lf 1474695))) (node (node (node (lf 6198790635083801870468) (lf 15302295652) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 792728653582860428) (lf 14027432137) (lf 1007699)) (node (node (lf 810731505810817156) (lf 123159664394326) (lf 810731505810817156) (lf 810731505810817156)) (lf 101167217918100) (lf 1794139) (lf 572024230268092478)) (node (lf 6375596055) (lf 106115691372719) (lf 15369789603) (lf 3244351)) (node (lf 95119098552453) (lf 44535120453701) (lf 4501501009324950700074) (lf 15033171975))))) (node (node (node (node (node (lf 548899) (lf 15436144742) (lf 548899) (lf 548899)) (lf 99517413499013) (lf 3837319124235667931144) (lf 16040943843)) (node (node (lf 112159850864772) (lf 12214362166) (lf 112159850864772) (lf 112159850864772)) (lf 1062946280693858444) (lf 14027399313) (lf 549504032302579762)) (node (node (lf 47830836387863) (lf 125359358771296) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680279) (lf 2056411) (lf 9445881521099734106302)) (node (lf 12819112095) (lf 12819292335) (lf 1876069) (lf 3227973))) (node (node (node (lf 1409392645) (lf 123155503644696) (lf 1409392645) (lf 1409392645)) (lf 127004935774371) (lf 745551) (lf 15906676941)) (node (node (lf 1695919) (lf 117660629778496) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 1728661) (lf 974903)) (node (lf 6715326495144419672198) (lf 135802505322647) (lf 69825498701915) (lf 3162371)) (node (lf 4362346521) (lf 106115691389105) (lf 61029808365639) (lf 3227987))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 468396903785332744) (lf 7315497029) (lf 17114718443)) (node (node (lf 14027071633) (lf 15302418532) (lf 14027071633) (lf 14027071633)) (lf 106114751766697) (lf 8191327264458147414166) (lf 8389615723)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 8265145767599913156766) (lf 3211535)) (node (lf 1008894837821472912) (lf 811075) (lf 9076870067985174806694) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 16912842876) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 909391) (lf 17248886961)) (node (node (lf 1220629) (lf 14362992726) (lf 1220629) (lf 1220629)) (lf 12148170915) (lf 15101272279) (lf 8389607484)) (node (lf 32987496529932) (lf 69823350956087) (lf 15101206689) (lf 3309861)) (node (lf 55528088969251) (lf 8412634141899923931268) (lf 15638257833) (lf 548871)))) (node (node (node (node (lf 1335429) (lf 17046757502) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 119311039013063) (lf 1941613)) (node (node (lf 385041) (lf 13893025846) (lf 385041) (lf 385041)) (lf 4228259887) (lf 6107619411) (lf 2023603)) (node (node (lf 84022336846697872777953286) (lf 126459138850916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 531458844581576742) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 14966579355) (lf 17114325151) (lf 468429893160960036) (lf 3293511))) (node (node (node (lf 4630814725) (lf 139648178307096) (lf 4630814725) (lf 4630814725)) (lf 100617059360931) (lf 1695949) (lf 15906480301)) (node (node (lf 2214731785) (lf 138551351017536) (lf 2214731785) (lf 2214731785)) (lf 8781505959783715651750) (lf 1613973) (lf 7986798679)) (node (lf 18143619768341) (lf 9076626847213796245654) (lf 69825498701855) (lf 3227907)) (node (lf 6510092321) (lf 106115288670369) (lf 4353927054535982596134) (lf 3277151))) (node (node (node (lf 581639) (lf 1474732) (lf 581639) (lf 581639)) (lf 128104447402149) (lf 15906513101) (lf 17114718383)) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (lf 12953460909) (lf 9076798001593970114710) (lf 17114833147)) (node (lf 7969822190145161576584) (lf 864792845361676440) (lf 53332689952801) (lf 3326223)) (node (lf 3422855203) (lf 1859779) (lf 57731273498665) (lf 10200743943))) (node (node (node (lf 92918464454789) (lf 1474627) (lf 92918464454789) (lf 92918464454789)) (lf 129204227498147) (lf 1958095) (lf 1153052362329948336)) (node (node (lf 99516071190675) (lf 15302516836) (lf 99516071190675) (lf 99516071190675)) (lf 12282388627) (lf 123709622509721) (lf 2089087)) (node (lf 2214846487) (lf 69823216672799) (lf 6913040483) (lf 3178801)) (node (lf 95119098552483) (lf 98531217785703672605851654) (lf 128108474212521) (lf 13422362631)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 8560226109437932765320) (lf 1639378441399517260)) (node (node (lf 9961593105864873607174) (lf 126456051843126) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 1794259) (lf 1859795)) (node (node (lf 100615582834835) (lf 139653412798566) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 2072795) (lf 17249067233)) (node (lf 1318945) (lf 1581121) (lf 1062977070778040516) (lf 3244363))) (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 1925327) (lf 139104127393965)) (node (node (lf 5436088337) (lf 1695811) (lf 5436088337) (lf 5436088337)) (lf 1369121227842846736) (lf 52232641372183) (lf 17114783959)) (node (lf 396330512580509704) (lf 101717107974313) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 53330676293649) (lf 1153027620231119008) (lf 135805726957799) (lf 3195245))) (node (node (node (lf 1630343) (lf 1597612) (lf 1630343) (lf 1630343)) (lf 97318121808009) (lf 13758931085) (lf 9372022478413690945710)) (node (node (lf 5570224147) (lf 13893173320) (lf 5570224147) (lf 5570224147)) (lf 11879653521) (lf 53332287348761) (lf 17114816747)) (node (lf 10671579283) (lf 137451705614490) (lf 436900846807679008) (lf 3227927)) (node (lf 12013838499) (lf 11953832472922519257092) (lf 7047258185) (lf 1409031))) (node (node (node (lf 110511187435657) (lf 1695924) (lf 110511187435657) (lf 110511187435657)) (lf 1053937981860438178) (lf 53331750363153) (lf 974947)) (node (node (lf 10268876933) (lf 16913129596) (lf 10268876933) (lf 10268876933)) (lf 101716973740181) (lf 14564270233) (lf 572024230805094494)) (node (lf 4228112411) (lf 12953575599) (lf 6913024035) (lf 3326257)) (node (lf 125905692565667) (lf 8486430125394151096454) (lf 7449976939) (lf 1695879)))) (node (node (node (node (lf 1089541) (lf 109961363914776) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 647245) (lf 139104127639781)) (node (node (lf 1695889) (lf 13087801408) (lf 1695889) (lf 1695889)) (lf 12819243183) (lf 14698569875) (lf 2023543)) (node (lf 118209782161559) (lf 135802102669463) (lf 2072781) (lf 17249050817)) (node (lf 35736342749209) (lf 35738289143856) (lf 1062977070777794724) (lf 3178833))) (node (node (node (lf 11074183301) (lf 11274936360) (lf 11074183301) (lf 11074183301)) (lf 26940786663461) (lf 1053962173398220994) (lf 69826438291503)) (node (node (lf 10805715081) (lf 14362894422) (lf 10805715081) (lf 10805715081)) (lf 11879702701) (lf 4353854988144777674774) (lf 16577650871)) (node (lf 101715094462613) (lf 101717107875993) (lf 123710025162911) (lf 3195149)) (node (lf 106113677861009) (lf 1597507) (lf 9076870068535266394278) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 14362706006) (lf 40134925950981) (lf 40134925950981)) (lf 8560081976655523119240) (lf 1695823) (lf 16040927409)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 6510288969) (lf 2056411)) (node (lf 4093911067) (lf 173731159212093) (lf 15101321377) (lf 3326235)) (node (lf 15235080355) (lf 15369576645) (lf 15638257893) (lf 12214255623))) (node (node (node (lf 7379382255801213173892) (lf 15436513382) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062946280693907620) (lf 15101206733) (lf 1007667)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 828761849185206420) (lf 6376087579) (lf 572022031244836926)) (node (lf 6375858207) (lf 106115691372703) (lf 15772475619) (lf 3277119)) (node (lf 125905692598437) (lf 40136939708425) (lf 16040960235) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p2470950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6bc1d24a6583ea21a2531c209060129862ef859894bf07ec4344a5d82460cba3cbc7970859253e0d383a08f2710b44a7879294b706a452cc0670275295e0a0825a94ab17c43394a53844a0caa3ccc3e30b391cce21687330f31294610885b0949f019c2728136949b03fc09a4a4b8cf61632142c271050929262bc86bb07e617842e149598d622562523c04b009a0c4a522c6ab0d8a27e2521c5cf04360912520c21b0baa091a4f9c6ed08a627ca51fc2eb06ea0d5a51ec0db147714240ae4a39837e0b4c1a383ba946f0d0c4a24373812e0dcc3bfc74b0f861dfa51ac57907be17842cd4a3386f61c1a518c61b0cd128be322857f0b7928b608d80a894570d9c1cf42c3858602a2514c619144f15ec2cb4a2581ee12c2511c07307c21062510c6910e0d287e16c82c50151287624380a88e531ca43c9842c943715bc2c64a198f9a1caa50bc3f90bd20fd250ac6c50dc9284e1f989d50d2e170a508c0b1015e0e8a507c18f0a1e152237fc4070166101237ec6ff0cea1bf2506c6790cfe1bea150c2ab0542098a505c9c3108d282633f86e6940309ac50049cf8682273a503c3df0b2d28162be859894071e542164a01870e0d524ffc20305fd27f60fd894492770e3449d49fb8a7a1adc38449bd86ee26f24fcc52b0df527960c1835706b6061c4f249f787160cb24fac229070e0ca24f9c6d10da610fa4f8c383070a02a24f7c26303a609924f6c375065927ae11480a893d309b413f49e7859607fc13249e5854a02a24f1c4950d6e132a4f0c5790b2d277e0fa830093bb18cc2cc49db83ea0bea4ecc1fb059609923c6c7c30f19275e24c82f301c927561f986bb0995274e24c84b093a31a241ab49cf858e07ec13249cd87be166a4e5c9c31155272611282ed065d271e4e188ac938b0e0435c8706938715bc2e5858e938300741e483cb083126fe17182fa88bb09f413f845d010d26f61bc80a8936b08a44da837d06631a3c19849bb844a0bb419449b9853e26de0c380a8936b0df419449b3858208a413149b1858202a24d7c1f105f526b61bd8356935718b437649958d2e15f44ca84b09353075410749a786ba1baa4d2c6b709911d763e6875c934703cc4c949a185d2267e07782fc933b0b2c16a8852933713dc078814c93330d141a3886c932f120c20d499581e200724c9c49901c9264638988a8931f0b54335498d8bd621f24c5c0f909ee05324c4c343068a20da4c3c2d50ce126160c7815c930703e434782fc9303025c21687470f9a1e524bfc43d0a4125f6195832f032204a24bdc49512f30f4425844a38d2e128c2cd4977892a132a4bac2e901e60bf24b9c1af0aa525c61f2859c92df1b5434e496d8316037c093496b8a56154a4b0c1a70749255629186f692a712542644939843616ba49ac4dd11b124ce24a84c48e5b1cb449a864b11be172c46e8939126620f4439894b8406251617282fa927324cc41e834510e524ce49a864b0e5a246e2e988de8e5b21cc4a288e1126a192c46f895511161ac4323864f0c761fc446b89390e121a2c35b88d90e5a20f410d85af12d219ec2b7810911ba207c3f7891b12c6228248dc34312c20eea3f7c2b10cbe196c12281e50b311cb644588d90d1e1fc446b88b50e5a02a43f7881f068a246a3f7c8df021213744b482110fde228416a8341077624cc0cb893180b204e23f7c7ef01ce1fc445a8930927f025c03587450f961ce2498c3570602055c49847ef834e04d2396c8df1116236416b894b114224fc40f810912d2236426e8109015608f435888d7116a235445987ef043e08744b5868505be12ec4a980090e4e1cac394872d0e721d1c035809702e604e249fc2d700ea0d1449f496b8156236446b88b511aa1fbc08484dd06220d9404b87450e8e1ca439687390e5625ac4a9c96d12a604d24b6c8d7116a008409c8953836a254c46d496b847a1fc445a88b30fde01ac0048137019a039c498830092d31ac42d78683062524fe46f888b0d621fc44998211047616bc0f8856f04ca17b446e4939927224fa499c26304b624cc42c49678c1e1baa4b2c60f0dc524e632588df127219fc4b1c35d0dcd1d3e3c88737812e1cdc3a7493986c223543f7835d0d620c441d0816f127125860dc81bf0151257e0ed823a92bb0b3c1dc495b837a0714054495984360c3a4abc62904121662495c6b11255255635c838b0e11254e2898519087d25460da83a0929f1ca44a6c7b50c2d252e1a083b4893f127c34e4949801a005c107494783b21612398c009012e1cac3e687468e5f0024398872e928b1bb431688589287039c180493d801210b439787c90f2d24d642c870b0e0a24d4316893d11c125061a383bc927b1a7c35c888b0d6a237c35b88d9127a24fe1bd88a0927b183c1b088d50fde0d74372867f127924d6385838d126924f649c810d062124d638286b5126a1c2a49dc38f015124e6187839f0742086c10f80b5126f025c15b87450f961dba49ac7f111ae21cc1c780a905a219bc33580bd050e24ce0fd82090be524c60f88201003924be2f3822d04c524b60ea8277087710ec00e492b843616bc341830e92531acc08484d70979249e086852d06ca249625d86850621248e29285529243248426a84df11b1248647e84d911b5247e26a84e31049247644884d51125246e34782fb05fa03bc07a81f10039) (q (ReplayFast.packedGroup 6 0x13744134b1789aa239a58ac82f09ca238a49acb15126a207a58ac4d909ca2092589ca6b104e139446d4a6b89c6137c40f4a17898e132435d83f6940715ec34e49e585e60bc421c49d181e229aa4d6c1e30d160cca4afc6df11720d5a469c2eb0716233e36d835491971b6c4d648c78d1e274208ac2f3093204540ab80e49177142436f88bb11870bc41ad48bf8d2612c245dc6df087222e4179835a8b83170434585c49173056c21c48b584d609b43d880a8913f00f40434871914a09c400888a504da09c400c883a8fff02844f2401d8ffe007240ec80b10e11f463e8881c90af1f8442b483b8fca20ea3f4c7dd0fd11f363fd87cc8f97201c3e547c990061f223e1c80f0f851f063ea87c08f7b1f643de47b78fe21eda444c46b142d10fe3fb843e8f531fd43d44781808e1e021e5c05707950efe3f583be8fdb01544af43f988d60fe21fac46b07e90fde23583f68f631fdc3d843f188c60fc21f7c46307dd0fb623183ec87e30f0c1f843ef87860fba1f6c3c307d910fe3f6843e8037006c21f4011802210fa00cc019087d0076461801c90e3233c00e481d903a007242bc889003920ee44f801c8fd321c400e47cd917e00723e5c8cb00391f26463801c8f87234c00e47c1907600723dec85700391ede45a801c8f6322ec00e47a9917200723c0c7e9003910e621c801c87970f2c00e43bf877e00721e6c3cd00390f261e4801c879f0f3c00e40098f0200223bbc7810eed1db63c0876c8ed31e043b4475f8f021d7a3adc7810eb51d0e3c087428e7b1e0439e442d8f6210b204bc7b1012d1e8e3d887a28f1f1ec43c747a78f861f023a0c7c30e81124e3e484928ecb1f243b247578f921d5a3c5c7c90f150b863e682e08f371f34501472b8f9a1caa3c2c7cd0f6d1dee3e687848ef31f343bd47518f9a1d4239fc7cd0e7d1d163e587448e9b1f2c3de44938f4e124a3a4c7a9092510b63cd842c85c31de417040978e9a025a3a2c745012d1cd63a4809680131cd40044acd89a62b324f5c33f13d5246e557891a94f7012c53d49278d66249a065c467019527ce1e489f293cb02944f24995879e265249fc049127d284e35d8a12944713dc51142858c460a1250dc5cb1435285e1e58a1694030bac50049f585d627d24efc2e713bd279e2f689e693670cec4d94221809a0882087c04b021d088e026822289270f14249464388ce190a23cc46108f1190623386408a6f119429b453588ca14d21ecc3c107b10f5e1e083d680d701240354069809201a21f8c04f07e10fbe02783ee87db013c1f6447b88c211ea089c04b02250446025811096170e2c58549db85ce276a040c051010101f6028807c80ff014403f448b88d2122a094c053025104ae029812a824f014c093495f8546257a11bc055046d08d602a82348477015411d454988da15221f3c3c907cd251e1e789468b0b0f3c2c2454b88da152a2a3c46d0a8d0fe61e583f887eb0f2c1fa465788de195a11cc05504710fde1e583f695470a9c5514a0f88da283a4b6c05312d92c461c0871907752c3e2b785ae961b1aec1f985bc94fb0fcc53e474b8e96025a50cc00914321d52585c6b916131b6c3874b078d161672395c72b00112c16037825a9607086c1234b01878e1a1a57fc0b304952bf6137827e937303144dc4afb8afa078a57cc6830b192bde091832c857f0b4415f80a895eb09b41aa47958dba0d5222dc26f03c5032e21686410f2a1f343df408b80ea032c0a8845b0072022a579c6bf024a0cb2578c45908b60a0a577c11f098d2bb6175805300aa0ca2575c2eb15d31b74138835495cf1b143714ae5889a2b8e22c866e95c31a442ce4adf8c52167a56ec6dd0bfe181456b870695b70b64244866e83bb077434e4ad98172102256bc68f06a92b561bd870a95a714cc298898095a315e42ef8596959f1c64325866a959b15441fe84b89597084c0e84ac98c5207fc2cf4ac78ca21c1a266c3610621131e263868d09991d8e3e687628eff0dc43bf80968e971f0c3a54a21896e16c21acc64b14422a421a9c3590d2a0d4a562c5070a120d5a55cc62f0cdd246e48d8ab88f731e1c3dc4ac386f60ee2560c5e50c9619c255fc05908352af62bc859893d70cb4195811b13d52aee114832a957319c433984590bfe10fa55bc63b0df11416282850309892ad607f84ba956718ec4aa4ab186fe0df405449b188de11b4447884111e61c2c1b089588e1b1c342ee85d11091246e1e483cb08251c3648d883c85a70b4c4d8439187220e4c05440cb80ea032a385c70d0d121c2a557c46f08d219c2556c5eb0b2d2aae36286e6955315e45484aa781fe148c2644aa58d7e1a72551c60904ed2a860f7826d04f92a7e13681e2953b123c29284b895371b1437d47278f961c9c00447878f921e1a54cc361061d2a5e0848136952b01ec1314a9381fe12f2548c6b50c9616f24dac33b1369126e26584cd09361522547c45b010d2a361a083028f3b1e742164a8b821204e2544c477081126de197832d055226da543c6090cd92a161728300950712c434d830095031a5c2e34a7f85fe1a6c2584a7d80f6106253dc10502021cc24bec22512f929e608486b3062129de1f585b094eb0b3415e80a894e718ec3374a5b89c2296a538c10902691d1e3a3809694df15bc2d64a6d81f20bf2535c11901c929a6116832a94cf) (ReplayFast.packedGroup 6 0x1b7c5df499f85d20d0c4cf4afd8c3a2bf2653c3e11505329638c83810769328e36386110dc92fbe29385528ae315c45f74ca1822e266a64fc11f0d7e13ac4bb46558d6a195264ec1610ab1326e2938550959b14945664a2d8d7a28b2393c72719331e0c1eb46558caa0e0c3834c97867e046c0a74c9582a206140a64c93851e15642a980b902fe1cd2648c53d0d6e1312647c291051a16ba600c5df18013236322857f1619322e16a834104b93226322857f0b7d321e2bc862903fe166250ecac1190a2872554c5df1551321632586b50e0a065438340af816602bc2ab4c8397e612e2640c3eb097131fe1b18365126d31f61f584be8f571eac29a4c7b836604e2398c21704261cc263cc6b10212136c1f58c788b8b12043a342a98c960d6454885c50b020aa411a4c79862631de34284bc97db2fb409c4c7586ca0d8c123824903d2079c15a8a7b0e8e31ce240831298e31a342584c6f8d921b9a636c361032e0eca635c39f074a30b41b181b7130131a615a81b70749319e29685251301319662d858a98c70da41b5898098c300cc01f826098bf06a42a94c5d81ce2a9a62dc67b0dc5316607c8a7e98af19ec3734c5583ca0c02629c4cb098a064c06c81268937131c265849b0d3606545794c5187d616ca627c6cb0d9a2602614c58f00b230a2626c0ff098d312e34085ac989315fc34e403781ee12c401b814c988f0f845124c458212135c53c86850975310e0d7855498830fac2d64c3f836a0e8a61ec3e5007e167a61dc2e7066e25f261cc6250dda27cc3488596986f07dc105843a985f0bfc53f82e905ce30ba61ac203151930ce27484b0986313dc2584c2f87ca0f22616c36503460e82615c72b0f120fb216bc2a305ad2bd61788af485af076c13b42c385ae0b0a614c3d1082927b617589ec984f0fb43c587968e9f16bc2d682190e9d2a9e09a8aa70aa51d3e3a783ec984b114c45f4c2380b603ac09d4c218cfe1be2516c33d15620cac19682331459307e1718339065d307624784911279306e17682ef07912ae608381030e61120616e82df0e550b4616884811571306607c8a84982f0f7c2cd8c158d2e12c2609c79b06ca0d8c3a34c1184360922607c6c5181b0d9c35686fa98171aac29586f698130b3c1de4c0784122b7a602c57d12ad300e10687bc97c323a45f04c018af2255a5ffc6490cdd2ff60b7817d0aa52fee14a829104892fe60f6824697ef08242ce4bf58522032a5f9c6810b611d86393876097e3191c36b870497df1e5c2b9872e97db0c2c1244beb85660da41cf4be98e8e025c395877505722f0a5f3c615085a1eea5f2c0b502752f8e40688d113012f863fe88c113012f7e15a81b107492f760d0810502712f6e033840697b3019c2044bd788c211942a84bd585d2215a523ca470fbd2ec62b98bb096fb0cd41de8b7d076d2f4e3a28bd18ede0ae25e7c30f16720c423b0c76103d92f360d8873497970fb42d84bc98afa16725e3c05b03d2092a5e2c19f07412f0e12581cd04912f060d48134977f23dc00d8011003220725dec0e716a52cf636986d11046004459e4bbb8da21b4c5a3462b8c4a18aa5a6c061034a04ea5a5c62d169918ae477862b003600445a54bb98c5a18944314bb7836a0e925dac6a710d52ece1b7836d0e8d2ec60f3858c975f0b8c19a82fa975b05ec09a4b9b80c22e6a59ec8230da21b4c59e4bab848a008c1244ba980ce091a5d3c5770b612e96025804902712e8e174830097430b8c19a82fc973f14a42a94b9d86020c0c171834c973706c409d4b998e2a1c844864991932222c25cbc3cd079e1a725cac46108ca155a5c9c05b005e092a5c8c4430ab12e3e15c8244971b241c104886097171c7c38888b097130ad40d883a2943328640894b8782e205cc37d4b8588ce119437b4b01878a2c025bfc84116fd2e0e10383029703039c17e4b7f8022006c00c87c096fb0dfc50f4b7b84222c3a556c3dd15592de62c682450ada08442df4b7780b204ea5bac3bd076e0dfc53a4b73842203fc1994b47914a2d1a5b8c04b009204da5b2cb6509952dbe1b4836b0e692db623c87290f3d2d2643b8b4896d70b8c125824903ca084417f832f16d3039c07f813696cf223c00d80110032215a5b2c1250a9213125b1c2a9046d2d8610482fa96bf11dc2398b5493f31aac4fc4b5d8e6a1e2c1f74b5b8d62086c2e78b598ade16c25abc211048d2d56293852f13012d4e03081b302752a0654084ce96a304ec09a806114f52d3e02d8246969b21743158b4180222d025a5c0190f912d2600d801900221fa25a3c01b0032004441d475f8ebe1eca5a2c0970f8a19025a1c3e9098d2d0600c801b0f792cfe34b84c4967b006c00c87d09673085c59c4b3b8a461c2259cc21314f52cde231874f07e12cd635a86510b7905960d781649667241c2ec88449663062c06f812a965f230447487fd0e612cb61df87a90e612cae175826d03de08940f1868b065e0cac08d8387015201d4164825a964f03c408b8115028e27d403a80a8857b0dd419e8b2b07660af453a811b164d2cae163834707652ca635f815d024a063c2644b2785d60ca419686890d7a0d541368236964b0b3c39183b895d30bcc5748018964723ac2718822962f2c5c4754b2191ae137c4754b1f8fa213743e64b1d89c6205a58dc01d09c61f4258cc91f11fa))) (q (q (ReplayFast.packedGroup 6 0x95642e8841139e21dc165846f08d219c42f3824f04aa029c4df8cc90475356e4738d598d7e24ca4e7c84110ba09ec43b8663059607ec21a80a5013e09f422e800d006205744e782e5014e02941ad83530db60e546abc33713f92abe1a0894484ab09541288aae96130d845844d558bda080c6454cb78d9e1c4465b4d51866e26fa6a6c6ef072909ee21a8437169609ea4d8c30110ed0b5e2f38ce684f7217447b860f04f60b5c55789b10e3235324d8c8f70c1e269c452463985ca355216bc8f70c5223bc13d82d70b42183c3318639111e35444528777062a23ec4d8867f1a95355618080f31aa703ec3d847778d6217242b788b708be11b4237823d0be2235c2c583d306ba1b9450a8ca30cfe1b2447d879d0e161ddc1b0830f07420e7c14680b5056d354630786631a9f353456ac46d08de2b526a4c2df19830404189463988da11bc58588fb062a2294660833510ed0c561ae8a1485af23cc16b88ef11ee183c236846f062a2c2c6a642d7886e18a42ef82d719cd0c5644788f711e6183c21b842f0b0e18e413d8d491082179c23784690ce20c546a6cae711f50c5667382110d4e11b423786db0e321ad438788a506c20c546a5c35d0dc9352621b842f0b0e18e413688f311ee183c053823d046a339c3318ae711f6351e36d86b5196d2a0635d8a809a8b0d0466443158cfe0c3a186c3150cf20c326a1c6db15e9350635588788cef1a0c33b830e953f089c54f4d3f86c20e7a69ec28304fa183c0f2858c8f3307dc31a87989a7734ec1d14d398c4234e269dc1b5102934e631a801a9a6f11643764a8980ca2a2269ac2e505f925fe219897e9a67145c28f8b66919f0dec4674d318d2a32fa57fc0b915fd113e338844f0cd5230e13a88c29a5f1c64323870a97ab0b9c5ea4d2d8df60a5c37b4d2b80c204e2694c0970f89349e1bb827306a92fde348870891871b744614b1d8c3216623cac6050f291f7e30d86ec87bb0f7458e81b512d50f761b386d511321b7436f8b670d221f7c44a83dd15ce183c4288bf710d51f7e1b386dd0dbe2d9c36a8899163a06d4220888d0fbe221c1b5836915ce18442a985590a4e2d543cd80b30eaa04e409d80cf02252c760968367163934963a587590225348e48983671129348630986ea938b019c09c46558d6a17042de86910b02271432a82349a3f0cf41964d1d83ea081c40e4d19941a256254fc2f10b0207bc54f4c7584361ac40338c751a31346e24a893318a6064c66c800d024d346610d86b100ce256418a8a4104920b740f482b5056629ea68bc62f0c3a2efa68ac2710c3a19143064d13982a165a688ca0707be13dc60a4c7b80c231ea593c013164d309e1e18c269877005461d4b2b802a2caa4afc01312bd33ce02a80570b81339e235846f0b812ace35d8ab2959b123c5664c93972a324a2e2c0490b89319e1e08ce696bf11945af4c4588ca319a492c6b312491cc60268730965b1acc6224ab980962ae2569c46515a52c9e19f8b268f031e045964b5588ca2d52625c6af1895309e2328c26990f177c643472787821c9a154c6b5055130ee00b8c3a983b0f1460e4be391f22f8a5b2c6bf16c92cae19f8b2a936f335c4db497d802a25f2676c33b19e50d6635a8358935b0bb44d6416586ba05924afc6df12bd2c161648b04997f1c6465f4a618af22982556c62715592cde0278b3693a312744e847ff81361ffa52ec6bf14b9323635f8cec973317946464ad18c4a2b424c8cb9913212cd62bf8b34968321745a0411581e20452654c6dd1951227e22b889e9113015c44443f980ae0fe21fbc05707ed0ab6344868b054a0ab43064cc391f600446614d0f83b608da2e2c06100b61712686c0f51a17080417f412b992a04aa040c0bf01013426138835a9a0f030c03e4ad78d122b5a682c3df0961340e23885589a03188c3764bc18212135c5e044498892059a63cc21b18f133fe28985190035330e47d801b00321f0a4afc15b05e6005c006843d12be330c1ad4c4b989612f267ec68b0b3133ee1ba82eb06552c160fe8b0499f31afc0c54c278a56149c6134a2787be17bc5134cf787ca16742bd85170a3e004267ac61f0dd933ce4d98229058233cc01a825c87eb015c1fa4cf3813a01fc4d9426195622bcc05440c1818201fc1304cf18d361312677c581044e16fa5acc5cd16b125f600b897c99db127409184ce99d711dc0db855899d311dc2ab4a778b9a15bc53b4ce787a60f5449e4ce5941e133a671c6c50ded338636d838b0e0d337e3838705032a151a66ec49919b61a6c17f4cdb83e208041e64cd98962114c1f34cd780a601541974cd583521562669c1e505fd334612e803504c525f6176897c97e707f41324a5385da294a586cbf30979062e06f818a95670fcc5868ab30989333e35483690c7e1be2666c20504c9332e0f882010f85332617389ae998f1b541984cc58eee1e72661c2a504ed13fe27f815499830dd41da4cbf8706193c3834cbd8d5a2ecc3a3852f0df532ee17487c299730ba441d4cb788de11b43824ae180f6099203cc07904c927ce31289f315c21bb265ac1b51955062e0c58128882316fc20885c6996715fc32285c699630bb4118832e995f0bb41e540c184ba03041304a5d85de2972198c2e506ad0ca61988328995b0fac355852b0b5a19ec37b4cab80ce138409d4ca98daa) (ReplayFast.packedGroup 6 0xc450e449b8062126a577c031187128b60188a2c858700c41614ae980622df2558c03116e900460188010803300c400c4a8180622ba253ac031164d29360188a74943f00c4595401b8062006a15ec031057927c60188ab0937300c44dc439180620e4249dc031127527b601889f093d700c44f542bf80620afa4dbc031136d26f60188a1e92b700c44ad49b1806226f2054c031015123ee2bc8629140d23de50784c891e7030c064826291df0f84209450d8a1a1a72475c57f0dba3452473c0bf00f922d62bf8d14914b0bac197488f949a131a43bc201085d21761728b6090830d8457a48238e620c4a3fbc2e50eef0d0c536463982c2154a2b9c32b19f20ca2237c1f9041a11a624c83cc885f03d418141d18ae60742052c1db0469027e07f84be806310bc052846f08d200c404f866d0c722174475882311ee0ac416788a506ba2eda31cc03108d211bc04f80a511ee19a438b88fb155600c4234846f013e19a439188a5014a0d7447b446b8d26133a217c0a508de11a4018809f0cd210bc391871711ee23ec13e88a4886f0b8c19c82fe885f217404f803108d211bc3368669014a10bc47b82cf0e4a21dc2358437059e2294158846d86ba0e7a235c88f05962104158868f0d6a23cc10d85d3048a079407c8300886f11b42378b08886b045c197442f88da11bc58587770e490956171845e814b027c018846908de19b4334871f0e221c7447588fb114a0ac421a80a50daa095441181b507460d841b3888f05d60d541ab885d04f2057406d89b084ab00c4234846f0cda19a438f87110e3a23ec45282b111d606bc1d1887706ce1ec4447409f885e23dc04f80310e3a029e36a86ec813f10bc47b82550062217404f887708d6029c47d86cf0e221bb2053c8eb072e029c05286ef072a06bc47586d5014a0cc451e88d7150a07940fd8b1701c610dc47985e513da2c844b588e688d71b540528397014e11a4018846f111e11ac4758823036a0e8c158866f0e220e5421a8af5066218e40ae81fb069a25d2235c46d08de0d841b388fb0e221c2a04fc87711ee11ac04f88fa88d71ae465b409f91d600c43fb846b014a027c23686d50dda199c0d787b11646154c29588e7191a2c5c542827f050e00e445a47b185c61ec23f9c1e5150910be12a842f0fe623aa46bc209150922de59f85c68fe70d743f98aab11f51fce018846908da11bc38b866f0e160ac469f47b181f2117e19c82fc88bb06dc39b442f8a9a1b8421a842f0a4110de2d088ef0be6270c27b897885af086c186427d86ba2aaa13dc0e71509095612a8841114a21dc1a0827b12ea33246a9427b868225d45468cc904021ec212ac8a5006211a42378255086e23aa12ac8a5006211a4237825504f623da12ac54d04fa223c35388a50b92095447d86c505ae2a044118b2315de04242e488a504fa223c353825511f61b1454088230a9a2c8c57788e70fe61be422e887708be18fc14888f30492179403388d688bf0b6c08285c9116e117c2e2824703ca31b41808bbd17d11fce540882304fa223c2e488a50d4e095447d86c50a9a2c8c57781050fe6117c1b68ce7048e09140308bd299cf1724452825511f61b14577836d020a31b45f481b300c22fb4652c0b90ab12fa608081050b9222dc3f9845f14f6079c5f488ef00ce17ac46b4c6d8fe6117c0158bab16a62f4a577c8b70fe6117c189830d18f60db41b78cbd0b8a1204123802b026d2a064528777006221dc1a182e5013e10bc4cf894505fa00fc04387b110ba075414144b5896a16c216bc8a504fa223c3bb8211043623cc2f282d710ed27b6235846d0d7613ac49942d78a9a2c84234803108de19bc12a88fb05ae208c4f686bb150127b6411854d1642095447d846b08de171c348869713da2a0663688e693db0b9423580a508da133c4b6812706ae0eac4ba42d788d611bc1a182d711ce1aec2e38581128a267c3d8820710b91176235846d08de2564187831111e6084407f8a8084fb229413e882308ba23ac57788e710ee27b442e8335059e329447d8c6d8a56317a577c8a504fa2bbc4114b1783ea081c3d84aef8d7e2294235846d092a24cc26784e901fe235c52780e7174221da13dc71f04f527b6235846d09a213746ad445d88d200c4237843684fb00c4234846f04fa10de391827a84fb00c4234846f04f609f4475833d0cce1c6438f88fb11ee0c5447382d78d8a0b5a18ac33d0d7e047c4f642d78a5627e4636855284fb11ac23684d104f909ee3bb866e806321740188437114a0b5c331827b0c1e10d43168d17062a117447943159a8e0c5447d4a9998b6163221bc435086e2d2c54c4ad581fe133a54cc60f05ae198c6a788f6939f183c57342d78c1e0b5c4e787190e3e23ec57388f6939f11a423786710eef0b3c42e42d7806208f413d860f08d610d4053846d08de21743168d1705ae23ec22e88f31522339c2c08b0b04691176452887705ca1a8c6a5867f0d86357c447835504362a6216bc60f086a21743168ae71a2d09f65778b1684ab1c6456a403184f6210442e84350c5a345c12a89cf111e18a447782d711e6183c50d803104fa353c452427d859611bc23487770ce100c613d884110ba0b2c0f2827d04aa027c331825f006211726afc46d08de1b1458588fa9abb079450d49cf8596027c43b81fb066e0c0c12d803308b9)) (q (ReplayFast.packedGroup 6 0xbfc686805303e2336c1e484b09b7f03bc08b814c806f00dc43d4caf90c2029c31b86230a2e354a01bc03710d9266e4cd80f707952ad607b883a806f00dc08780bf067e1af46df8caf10f21354295810f017e0cfc35e8dbf195e08b455a4caf845a1af419f811f195d37161f48a508bdf01ec2f740379b8a00da2f7c3df0bde10626e2cdd70d7e21e224dc051029900de05f810f093601ec01b83f910f214ac26a81af0aae11c42f8841a9b871bd42a94037817e0cfc08f849b00f6272408f8495133600da24dc0bf067e043c1fb849b10f214ac49089729b7f014c02a88a4967f17441f5809f167d335e24684b897a7121c20d449b823e126a05fc0bf1b8a21ec05fc7b1017d2c8e28b8b22817f02fc43649d38a2e152205fc9d301f202fa4e9c255017d117e481835d1ba102fe05f81af021e37540d7887f10f21af408f897717a60fcc09fc4df10e502fe05f813f10f60ce46e1413f85d6117c43d40bf817e04fc07c886c83bf08340fc83df13a620ea09fc13f05d60bf443680bf817e03e46d180bf01f203dc078813f03be373a420c8410741077e36a82eb0d7e047c24a88a519ae2e5c0ef896e936f0f7c2f58412817f04fc17582fd021e02fc4db84d510f126de09f82eb05fa043c6dc80bf8d7e047c0a6814b017e26da09fc339027e21b21cdca3b06ad04fe19c810f073604fc07b80f10fd2368c0d78dbf1bb3375443c4dbf8daa0bac35f84950d3a13240f08dbe87370e6c08f83391b9f375c43c439b867220cc2e982eb021e373c4408dd910f214ac26a839b155537662d086bf12ee12541f483f70992148c54d8361066608442d8856f1a0a21f26e7c33905d6168408786d51bb221e426a8dce9bb31afc47b8977092a1a7402b83f7099212c4281851f07c20f242c18b489baf06bc6eac52b09aa154a6e9c0b90aad374655589029b9f0ce46dc4c7d8daa076e17581da94bf140c2a4410f98fa043c19f888305c603e452f82fe9b9b1efc3214dc983de096c15d82c9015136c6114825a98fb37241718c7d021e0cfc6d880ef1b9e0bea6d8cc7d021e372419f8dcd1b61373e0f88201003937360fd88609b9708041814dc998fa21ea6e3c255199236ee07780f50f9931f663e810f1b3f0cfc6e34c7d9b7631f429584eb114d31f66dd8d9f115a13446e480ff023e229c27b8c7d114137266dd8d9f115a043c19f84d109d6229c27b88a10ba20fac59fc4b90cfa1a0437d8b3f0b61366e0cb85529acf0bbc6cd4aed95da359c19446f18cf61bc42d74dc785c629b25b1cb63183d371619c82551b8703bc07a801d13b621826e0c63d16bd043e3d8810e9b7f283c1ad4d0f8546343a1cdc39b153536f6057824a878b0f0c1e288bd0a5612e2656cceb0aa6154437d86fd034611cc31f8c4e821f367c2688305025a36f445187e3116220dc45488ad0ba613ac453852b09ee22841f58cad19d212fc25c863f0cfa12444fc817b0e961d640874dbd90f636ec44141db83b636ca6dbcdb7108536ee27584d11b7321e46dbc52b12e536d6025804f097d01de028807683b70ccc0ed83549b670ccc1aa82a3046d36c617182fe9b5f07e4106883a9b5b03bc07a883a9b5707d46d4c2070039367e3d88d9e9b4f1f0c10388689ae72aac4334ab59ae619f455a88a49ae714ac11686bd13f21bdc1b0863b06561a646b94d9f9b3e21b2674c1ad19d11e3e3c7876a96bb118c5ae4d9f9b3e36964418da384fa22026cfc6bd05d6367a6d0c2b30745367e36a8d9d8a2e147c2508d970d3a10fc008801b00320f3a1cdc39b0aa532c635e8cb09b37127409180e5141e32326ccc2ff0402336247bc2ef093a048c47b80e49b2f1b446244d7b8b0235ea6cac0f301f62e5a6a0cd41110500de08f84eb193e00dc1e54d938a2e147c6c1c0110036360a5e9c49517a613226c8c0c30cd9363e238840499a318842ce4caf8bce334424d8caf065d363619f822d065128961f28a24958f1b5c5634d8b87ca082c2ce4d89837e06e40544d878db2150c3824d85823205324eec1ff13b9360e00c87d09b03004400c801b0f9124be161892e9aff1b5c69f4d7d8cd20326064866a9af708c42e149eb99ae0e444f54d79940634fa6bbc3610c7635d6291870a80db01b40a8407780ee02a2668c071067e08b4194832f19a231844dc81469ae7171c44485be9617144c5854d718bce35be32585c099a31a6411685c319a232ba6b6c62d10c935ae28f8d529ad30e2c17583329acf08a4054459b9a7e166a6b2c51f1ac7145c6614d618dbe34fa657c2ef195d357e38d8d5e961714642738b0b002200641e589329abf1b6c4fd4d5b8022006400d87cc9aa70064008801b0039353e238866e9a9717742ec88dc9a8f11e42a84d3f87ca0f8c21f8d398032006c1e44d1b8032006c00887ca99ff15e42f08625140d33e61f186350b3d2da64bb8b69096133de07381368cab1c641f9864b0bca1952673c2d9090e246a4fbc2eb13ed32de07f8138952317945484c6d8db62fa261cc01b0f6d2fa6175869c97a7148c2a94bbd80a6015c2654b7d8a061c125bac17b02712cfe108836106512cae0e98234964f192c2df4b238a3e2d1a1acc3590c960c5c2e04b21892a346c26544a58d2e12942ce42d3925214da018c03105a52c5e0188d38961700c467f4b09806233da4f9c03113e509860188260943b) (ReplayFast.packedGroup 6 0xdc14f439587be0e5451a446f87be2a0c1cac46f09610a7e07c8869150a277c10385170a3e1f0c66181151502188c1388395013a0a7c5478282994b03bc07a87c299070b94531886880cb01943984c0f90f60d1407c8c0d8a0e218255ac9a10039043e0878c0d156a21c61a28870981b2ad44364bbd8c4609c4142827f0592021a55ac10f148e2ad46d14b3181f211a46e7849915f12c061a284691b9d2be617f82031b312ad601b810f148e1f7442785170a3e2d24311827105960a0c13f81ef03fa10ec0438115177a2a02537c3670741291e1a289c785ca29b24d4c57d139917f631e85fc92e7172c53748b7836e32941d14877933221b4438ccc9134221dc41d477588ce119437e459583fa097a269c1ff19f9043e08788a909a635aa283c9df060625d46d444d3821e1dd408788a9108a00dc44987fd118223a409683670ba628846e844a181e22ad20efc4d30baa0fac641410f821e00dc44287e3113a228c25081df115e1b1428388a70a5613545558ae7148a302c69685530aa20dbc2fb81ad02be11144c08501891e1402283c86d01f21f9424a84b108a61484284850710a60b9460c89d106b60754103843883bf00dc08788370fca221425081df114e21b407c88b706c21b541728cc706020d5459881d512e612c428b851f00862d1c438860904e6182c10780a51bda0f7c2ca86c107ea17024b9c49709320f340ae80350306052245bc4d50a561f8c44e88a3144224944fc8a0d0dfa043436586cd061e085c23a855083bf043c250849510da03e425885170a3e2d1c36888b706c20b9418083550086077c13889a8916f145c24a80f909620f4401b888505ca0c040f2804303be22ac66c88b7138d077e17280f9092a1f940ef8daf022a04642a48a16923b23343628b0088bf0d546f8835a847f1604178896e821f00dc087823f08be303a45ac1af0f8f0d741d0445f995a04b46f0845f06ce247211fc10f047e22d441f88390fa6210c0d784d50a560d9c606867f0cfa1b2c366830f124e12e437e8557052a16ac23ac64101961f1c23a8736916b08fc087812d1bc206bc36a85170a3e3754480885f116a356a48ec52b09aa291a11fc10f006e2244295891d12e5043e087823f04fa212a11fc10f094200dc24a812d195a0d9c6f081af04fa202447a8881122a03e435d84b112fe114c5df84fd0a06131426483f301fe23842ee886718020c3418883a3122208fc57c48b793aa0fcc45b4cad84fa2262087c4a1006e043c41a883306ce125428b851f16fe32b442486bb0afe37b2656c49501f212c41e88cad108e270c0f28c18995b168424a80f909621f4c41c883f07be20f41fb84df195a148c6dc4bbd813a0e52087c037094204b40878de11a2a12546fb80f90962145c28f83d11bf21aec5de8dfb01f2277c60c86d505ca081c6cb8019172d37ee43185d91bdd37e607c890f10ca176431689df183237bc10387cb1502006408a82ad072937de43f884f0daa145c28f88b516913456087812d1bc2125468a80f905ca12c4531851710ca34fc35d8d969a2b21fc42785790daa2b4468a8df38a2e34fa087c49510d603e425883d1021e22542ec8c191bde079435d89c3112d1e4e2228792821f03e45128bd5021d37861b38a211bc137c60c6815c970703d45c14c4d8436174c2d9896907d23132587c21b161d379e1728dae9bbf0a341488c21061d27a60fa89e89b73131c67881191bbd2be633f868305ba0b7c57c86f90b1e17dc633406984922eac0344c0383f2300a45bc0ff116d36de14a830e916f1aec1868311042219fc50686f90a4618ec45b4cf18d1e33c2250c03709d612844498845115223f41b38a210eea35ae13e890a8eeb21844848775189f145c6b547758da222d2250c4eb09ee134401b8db7114622743f18885106e229c450852b19d236e41b7836d0e6e025c3e3877510da03e425088af15ce338c42985f711ae306415c86411156079452144a185ca134445388850daa12844558ddb0fc6228c39b87c70a56227428b851f0aa22d1c23985f5189e19046054ddb843629da250c4a90942145c28f8b4715a21b045014db98a56379a6dbc4eb09a236dc01b84eb09a237dc6dc8df308bd36e601b84d109d613dc6fb81af025a37e42688db9035e25ac1b385dd1bb6240442f86d505ca367428b851f0d1637c26fcc96b11b137de0d7896b1121379e37d8d19141a1bf42a886cb0d9a0c3c2398de688bb068c22e4df5809601341864c0f906a210c425852b181d37ce295836709a22884523c927141a0c3c10b8a47036e154a01ec03d07cd37c668a8d5a9443086c2e98d1905ae19dc5104def85ca37b4180856d03ca163a6f5cdeb003937b6172896e9ba30d9c10d89591a320b5c49582dd05be05f431f81110eaa1d646e8872a9ba702d46e94deb840e0c026f4c63b04221702523cc0d141a1bf43658a47168b119c5a24c5598aa163a6f3c2170195379634386f30b5d378e53188649bc3174c1b38dda9bbf0c046eec20d03f21f026d7cdaf0601376e10d895905ae24ac33b85b105be283402584670c7e0f0c29781110eaa1d642408dd18e960ad45d54dbf98aa270a672c49d19ca0392087ca6310a102fe66c8043096100de3d88883021e02fc01b82e3067e11a46df8dce88d301ec038805101f20bfc0f8820308d233626e7c0f9029a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a4c1974ce18c96338231bc6230c6d130626083f4935317ac4d44e6d85fa39b417d4c618baa3182742c21b05ae2c3c18982970b8935de0848c77189635dc25f4d618dba35826e7c6c71b9d3a0e24386709d031b7434e4e7f8a5612fa73ec4d116321aec24a83f313aa24cc0c98a5e9cf70b9c34e4e7984fa20b273bc27d105a364c47588129ceb2aac4164e738ae6231a697c5411a5d39c638f89f293ff0b8c19b89fe9cd7146c7354b278d6a2c9a736ce6d10d939be06d80dd1a1139b601f80f3107607d44294e558dba117a6f0c4bb097204345ae4d8781e62a125dbc2251b0d2e562f68de0813f1ae43838695013e0cca169c1b509c60d745558bb7051e2e9463786eb0dce317c2ac8b95088a19f4363817f017226043a5837307861ebc1694c219caa2eba372c6c506ba382c6378c210dc939ae26888f7163104ae095814c8937014c24d4e6990c6270c4324e67841a07e41e64e658ba63772685c2e3066e342a731c7cb0b961f22730ca3503f208341e54129830a04a2624c6d71891397e0e981d7065539760e08d89006d396e35283eb0ba216c272cc2e3066a0caa5bac17116e938b64288c7f961631fc1ae87171cb531fe1ae84950d6e2c2c3eb885b0e2e21840da84e3074a254472c836118fe03fc6e986db0a46269426784e90d6e130471d83f69a53119c6948642967738b44394b0b90ce21445858b3b06ba396e0968b190fae216c42f8861021206d472c4bc586ca2f1259dcb0b1676138c4304b3b8d6e21841ae885b0fae25445db836118fe374c36d8b3a9617219c585835d0fae216c428885f021213740d38e5982720e941d080b118fd2c2e29e86b717e22c2a72bc6270ce539564ba8dfa97c718845f14e538d2a1c3a57bc2ef15ed394627483f69c9f17c40ff83df15bd387e69f8e1e9ae308b46b84e4d83e609726d9c38b15ea1ae438b89fb0e0e192c6d94e4b89021e82724c10905ad391e1808cdb83f6391c66d42c385860b2c723c013001600543de4b4b8c362d2a4d5c711135527f64fe88688c57186c3154c778d6631da722cdfb05f518c6229863113c1390e69b86ed0bfe390621f8019177938fe68e83029c7b063c28785469c77192c3874bad82e22eb23fcc8e50ff126162878984998b0cdc1814c179a6a305c18047f9917a1fe44c042b7926e0adc3f38cc49c73328c4314b85970a1b1447a4e378ae2163a03cc33700f138d60f883009a131b746844e3383ca270a718c35d110138be1ae882c9a2b345437b49d9868a17c44ec4e2d90fe0fcc43c4e2b8026002c3e849d980f62762714c30f0622087c10e8a7a89af135c4b54c1783f60d32596c1a70f8d030e2958b2c806b0f7c20c8413018601f401a8033182d389e0738b9c9c4b018c2044e238dba280a710c7450f3e11ea70fc6270b2d387607d80f30039386e36f869c98ef042463b4e198932336270bc9751a3b34744334de992ea03ec40e4c7798ee29e2610c61318c52c761ea840688ab04246108de906190f9e2bd8b1c807b00f41f384550501382e15a8e0a9c2b010c1e4406580be0192036c0f700d9384e03d807119b1384607d80f30fa10136027804d0b61383e30581e10b09376e6ad827110bd37560fd8a8498431ab46108a78977b004400d8b9682f301dc20a416f82de2e1c33f831082eb05e40ba8a0d06210a161428039177931d6136845e989b1ac46264b0f8d622c3a4f5c6b913d529f62f48a7c95df1c7c57747a597ae1e922edc5db18e911d6233847494431aac51041df8d5e077a3c9c4610f252ef62198bbc96630d145984571878e15c2378c339137d19d633a86f0961f173c5874dc98d66376a6c3c0151b9111a61a2846893d70cfc4f54a7d89e229f25aec04f16b9311e27b8c469af71abc53b4d0d868a3432636c6b918d923ee2ef88fa8f3315f43cc4adb8e462b6a6b4c6bf1ba9313e28d8c4e9a2f1adc6c34ac78d7235a24fbc6b913ed18b635a8ac688af1af46bd42a38c5a345a01ec4570079029615180a497ab0b8c5ea4e0d80ea096a6fccdf91029382e0d583a4957b120418845e38bc62af25b9cb73027136ce1718db303160cc224fc6df0fba1fa44f2849e9c1318d43108b48836318b4053419f833e06c2703c631168130e600c801118713816158866a9c07081c5424bcd833e2f32630c067049101e62f882c300f208a412e40798be20b0c03c80a8818331840604e018d8a1be26ffc945134237724cbc5f1132d37f61e183c70b5937761018ddc94d31af45344dfb9bf607ec0f882010f7937ee418820703ea1f020d8c1b10e8d28160fc8a049bf3355c4094df791320cdc4254d25809634923bac2b30ee9378631486729bab127409184c89ba3019c2ee824a9b9f18443714daf995611e2681c4450ab132f6681866e979f085c2e247758eea2f3c6d7867f197936e617487bc9b5f12045e74da385ca0d525bbc0e716ee097a6ccc2a70cad2a1e30d8a869ad70cdc69a48f78d7e23da3d2c73716aa1e946a346378c6e2d1a68ac63b0cd933f605781389997084402c825e9907188c138827e97c715ec2cc473b8e561cec035429f8d9a149c37d410f856a2f8a01bc10f11620a7c48c888306ba03e401b889b121a320c48988f911a220346168ca30dce1bac364861318d632b44268c6917c70acc5f14cad868a33244d08ccb085e1f0a14fc10f1106) (ReplayFast.packedGroup 6 0x281a1d8c0f91a210c5e17489a2838f071c38f89150e32245c573860f05ca0a6c1a1882b0da6242427181c70e3215cc1d883ab0682212418b85c90bb21c3448787cb06aa3664336880588e233523e5c69115590c5e100889705361a9c1a1882b0da6242427181c70e3e245438c89170d8a0d0442488f11192201418b836d042e34b437c830d061e149c2fb829102020b745d58249127a04cc681431785360d0c41586d3121206a4100889705361a9c1a1882b0da6242427181c70e3e245438c89170c1e1b141a08849119220142ac8553088a149c29788650f96184418b847500c202e45f686f88f970a6c0e383b113d2243c10488d7050e00e46c387ca8c131b243714573853610cc0e383ab05ca36cc4fd8354838f0a6c1a1882b0da624242718201112e1a9c46f89150ae624040d48c5f0ab2148c23882e51b66071c1bb89170d8a2194138835506c20e9c55b866e86ef233c1bd86090e15071e68d81c7122e0dec56241c7921220ac27181a90ab211c4377886506ee071a4fdc27110c90dde1d383769203110421985730402225c14d86a7068620ac369890909c60d0442481a918be1564238890110ca0b3c0e383778cde0ddc32b41c7859e0ee43378657013a028c0e349018a4606a461188f11192201436d837b0e121adc4808109178214b4686813901d21cc403383131c9611e22b9c5730c5e21924adc2e5119d15ce30788df122a1b8c5738573122e0b9456e8ac51a35237e36a8d6d0dd91b4e46f89150e421b4c43248df8402225c14d834110920d0c41588f11192201c4028d0f13f624040848adb166e1bbc36082e51046039c592819712b604e403388df158a14647458db31a4d2cde1728917119e2cdc1358864966f0b9448b8201112e0a6c1a083431056343c4fd890115b61c8c403895b077226f45628d2f0a32346a56dc84906c2042447888c9100e31dc53c830d124a0b7c10b837b1362245c055853316ba1cc40758a4e93f7080444b86a7100e27ec59b891717ee1be431d8d2b1362273c56d4d2b85362cdc48b8201112e1a9c68789fb17ee1be431d8a9b0a461c8c1a08849068620ac5928197075e34ac24189cf0cdd34ae1fb88df00ce04e407f84e7098d2fde1b08bf710c92c96592886482e7041409a8bad02e62492686c1a51a55208e08486a7169a357c527813700b6343425e86850922208a686c3ef16ba1e2410b8c7297ef34345fb4d5f820a066409a4d0f8536080444b86a7068620ac40384d109ba139448088df10ca2cdc48b8d0d17ee0d841d489b11536121429183ab0ad5343628c8db297ef0b941aa82710a32144c68d4b3786f6357a4fdc6c30d8a15cc48b871b13f528fe3458bf6935f0a3459b46d38a3a1b4c37685150c46346a369c6d30da2346a2b9c6c50ae524b61bc89bc8ae70dec48b43179192201438f8719122a245c6e78b54853726bc4ba87cb01f63a6213cc85d10c909de13c829b04ed08061718317066a0dd41008689128a2e841968e5f007e03643e54201862e0dd41718807147e0d54687857304520cd44a28ba11aae080406d892c8ae7343c18b8a3f06ea0cd417183290ae6045c68686f09a1f0b8c18b837506aa0cd46878329128a2e8406c81d5007e1f2a6b3c3bd076e0dfc01849bf81f61f2a4d7c9db10c9234e46b8864862f0c5c07988d305c6378a469c317115a03cc469890905c639444248337137e0bfa18bc2e31ace03ec3e58317066e26ba18bc8ad1ace03ec3e588d31212212474b8e510afa0b8c432879910ba09b46d981e3062e0d52728c1ab1825359e1718e9491a722b42a688d30dde1a8401b882b1ace3a6c48a4d67915a234c377854d0d4200dc41581b51d2603cc47b84d7120123de6b38e5111ed3a5674a88649d270b8c4328e93150a1b5407d851718ea1f2a469c8d3122d3a6674b8302937f07ec43248d38d7222b474c8849137e234c48a81ab1d3608340fc882b16c61f2a469c8ad137e1ae443282091d2612646f68e0f11a526fe35c82e3100e26fc19c882b1d362454367830110ca365413688d29d370b4c45a4e999aae21925b1c33905c6005c08b8b630659343668681f10f953a5e74988649c1b0cfc17682251c1a27aa74ac3011d27081c0fa87ca955b2ab46d9c6df0dba346a58bcb171791304e28d8914835721941ae8c6f182606ac0cd8db3121e328c47888c9100a0acc69089809b67304c0d3882b121e06ac0cd887f01f20d74637839f194623c446488050dd6184c4c083631b65304e487835d18de328c47888c9100a304c48486eb0c26382c1d283a1051e0b4c43f8981105630b407c8db384aa225a609c87f06ba304c07c85190a260e8460c836113be081c54087ca982721fc487882b034e21941ae823d11e223244028ca318de1b9c3758aab0d86184c48b8db3112e382c60983a09d2306d426b4d778d4617441f58d769d1f06cc03085590172092a0efc5dd0d4a086c1f581df1cb62a742d9852d0d0615dc2ba867706260a5c0858e8e98931ad4624499b80f613ac19f86bf023e327c4e4899b0299127624e811909953a3e54489810e8e11cc395805f08113a361de83b5037e26c2088c313061e05ec0884e779cee20aa4eec5ed13b92be617480f315f13a2e2798d39117e12c428c869b1c8134e61f083db1a713a260ae83529d0f1a9443c46378c6e214a549c69b091a)) (q (ReplayFast.packedGroup 6 0x1684360404785ca232a00ac2d50bda19ca005c00b0fb9004e1dc83b7058e0d2a005c0470132004c00a800b0f7a0b9468485130a3210fa04cc0a1002628ea02ac13702e63a12029c6bb118e06ac1b08d1880a309140588246808f1f7402a80a10132014402980f906e2011c1a281c9028d011e2ca86a706e200540058013003a21fc41d8055006e057427587fb09ee1fc405087eb0fea011c3ea81df100e1ad417286db1b3a28ec405835706c222d21b8c7f700a9015e1a18d3480ab1f741b8841100aa1fec0ae887f002a002c009801d092a1654182805700a612ac2a98523099e1a3c60b87d888230dc400a800b002600742ca887f1c5601543fd815d09d21fc424a805700a612ac2a98523099e1a3c35d830105fa06ac0f2841106821f542d4c0671605104600985dd0bae3774401427b84f604ea1cdc0671ba229044d7824686e30054715800b002606a400e421d841215ec66840558b2a0054715800b0026007402a819f81ce2f0202ac0150016004c2ca887f003a38ac0848055035204e2061c1090d4e29e4189829304362d7202ac0150016004c00e85950d4e21fc715810902ba12cc27d821d097614b449480c30f860fec0cf8a79061a1a0c16e82df06e21f5402a84110736232439d878088230fbc3c7822280ab165402b8055043e201c2f48d6e86e316543f587f5179d067e00a800b002600742ca86a710fe38ac084815d096613ec10e84bb0a46104406187c306c2067c40386b51c75067e00a800b002600742ca86a710fe38ac084815d096613ec10e84bb0a5a030c3e187eb0fea011c1cd85a910063a142b787d51192198c189896905ba0b7c24082970f020dc40cf85a48cc70fec3fa82930ef916a600a8e2b0b2a1a9c43f810902ba12cc27d800b0026007406187c3043a24a41cd84bb0a5a148c20883fb0fea198c14985a904361f54464877d927e1cee0d985a48cc70f7c1b080150016004c3e185950d4e1fac3fa831312d218ec14b87dd0e1e1c2c2e28ddd0d162c1c33189cc873716842ca830500aa005400580130b92174c73187d507be2b243ee8d550fc220ec716880a843b1654353887f002a002c009801d01860fec0848685092229e4189821d0a5a0e6c0d981390b4b02cc2ac439b8526165443f87eb0fea011c3a28739073604d409c80210e6201aa1cdc7f50526011c1cd421d8b2a1a9c43f868514f20424189829309221a0400a800b002600740ae841101861f0c1fd84b3097e1df42d2821b043a1f54456873b0f02232409b8139005600b43f248c990fe00840118025026a1f962c781b50fba200c61a87e48e771fac0238bad16ea008439d48ad836633f2407ca1b005e162a3bec361100e192c46440c387f61654084852b018639fc25d836d06de1a1433e8313181616ac31d880716ba33cc63d85e90fa910462ca810900aa1a4434486c30db6203c605852b1cfe18ec25d84110d0a06ac24dc5ab0625057624d815d0dba1b7c612843e893721fc00a849b1c56002c009801d00ae014c3be87fb098e148c62f477d81ce2f042ca439b836a1dfa0aec0a100ae014c45685950d4e21fc00a849b1c56002c009801d0fd61fd40238109073606d449381350272156401080b302ba0c3455e83a3051a1d1a0aec36105a6202c28b815c87371f941cd87dc86e31fac3fa80470efe0dc40d9877d026a04e4010872e91931ad405088c90e1d0e6e00a849b1c56002c009801d0736203c478c1a909ad0e6e050801305ca0dec1cd415d8142004c0ae8cc70fb9237e38c870891a704140d081348937028404c805100a61f7407c849b02920d0c0e448c98a06151a456c7fb12ee131c35b8a5e90ff22b440584d10b2a1a9c02b80150016014c00988c9163e25dc263868f0d121adc291880f15360d8443f48c9915a202c0058013002a014402984d10fba03e40a4849b068620ec1ae81970b2a02841d0836106ce0b943e186db073522b628d84d10142015c00a800b00a6004c00e84d50ff625dc26386b713a51f862e4862515a2167c73281aa8b2b1f842ca801305d60284456880b0daa28ec28b851f1c8234243ec48ad80a601544568c1f0fb922b60298055002a004c00582eb06660dd441d836106ba234a2cac7e100a60154563880f002a002c00986bf0ff616541b08375063620ec464880b115a291400e48ad90160d7445688d3802a253c71548c9901e0054009800b10761fec28d8dd7003922b627a849b01f21f722cac0a1002628ec463406f80de165244bc6db0e0e1c2444b8aa306aa0d4c1798984912f005c178887f930a0d5a432c6d5057a28046c44849895212bc0a841439b12050c4da45ef89ee17ba0d5c1ab10fd20ae1db892d07791f2e36a870d8dda1b4e28b8b4a88d30d1c746427986760b5438c8b110d7228e46c48d3113d508060388ccc838f089472641ab8356245436a8201112e1a9c0e382e504f2145c28f8d1b10ca188c13880a708be03cc60b8711006d0a6e07a830084f3304c0d5c1c7115a080414d8849035611a41a6827888d303e40e388ad0536212446981aa853708f40e388ad06ba0a6c48486e104020b9444b84691056069c1d0836106ce245c36d8c7f03f6305c6c38af5137d11a627a80f9068a2cc42348b01132e36141fc429b853621940e388ad0da63a6c41546d3838e22b41a28c19109208240d545738bd6) (ReplayFast.packedGroup 6 0xbbc21a484190f62104486828506ba069c5888a6f1125210643081fb050a0d740d38a850db6210470e4b8786e215ca44bc719112d2736171833505fd1f962f589cc83e307c411385e519151e063498495092e337a39dccbf0f0226f43f2429d853a2caa0dfc1bf0e752d8e19f8929119601ec1fa4b1b8d2a347a581c2970c852ad62be83ce952b0d1c54a49ab81420dc4496493f8bd21614383490b86e21a72484c9db1c39128e24c8a7109451ee617382e90039168649f80f30729141e70e84b0850b242c36a82851152168443d850712162c6c17e83ab06aa21841388c4e8b4332bc485450790c221ec70e890b050a22a44ed850707562bd2283cd01189d0a1614288450f72236c55a88271626019c28380e7034e04ea283cab5050a1ee443d890b10c20e5c2838b9d16060d3417a8209040e126466c84fb0daa1afc4d585a112112ad64858861072e2ad444986a7006e1b3c4d547b990f6242c43082e50daa2d8c3dc8b031c3a2de628b8aa2960721ec4308397050a277c6d48b9c8f732d8c413887b05ca242c1428b0307f62184422839701e6361c24c8975182e069c0f28b8d16f213446118c4f0daa0b942fa8aeb063624246f78a1b088e0f5c3dc861696f312c462783d115d60c6c6f74b6390f60b944858861072e2ad407c84f718320a6c44989df03ca2e3400e86a7093200dc2588c4f07a2270c4a3429b840e0a6a59bc3f309392ad643d833904aa276c55a4b35979238724d7c6b9135d2c9e2c28704850b21ec485886103f62a141428c4e964b17942dd4b1f89d2193258dc2e510f52ad643d80f515692c466ab8860960721142e988eb16652c0636883f70be61832574ca45029d2b7609d8137034a29ea56dc5810b8e0bb434e499b933602c464f4ad18b0a1c1c6be893a959f049c0c8818507712b1e4d8835686fb2b1c1da837d148909e61c08278958f0cf41db83bd05b227c2560c9ed0e110eb61a383ad00622ace08d83289563171c67d4915867e2452556c11b01512aa6081813694bf0edc14e8185018a02a20dccc0914be06e45094aa3802e31d254fc5c706652a4624a85e70d39002e0058d6690cb002c43241438016050a415c00b105511a6005846884f3002c13c4a7d80163972538c00b1ccd29a60058d3894c3002c70a4a5f80163a32526c00b177901e60058078872b002c1ca446f801611ba524c00b19b929160058d889197002c4654a3980163652018c00b0061098600582608fcb002c3f24a358016306a517c00b186d1cee005873a945b002c6174a1d80162e5a50cc00b15d1285e0058ab09173002c45c49e580162792509c00b14990f2600583c8879f002c1e74439801610e24e0c00b13810f3600583cc9177002c45d49fb8016285a15ec00b057927c600589f09373002c4dc439180160e4249dc00b127527b600589ec857f002c15f49bd801626f24d8c00b1361265600589948153002c05449e1853a08d24eac3ed174d274e0258a18911f14bc5c3855289ff13a426241b181fa1f4421d87c30d9e1fa407c871105ca34d40d883010dda0d14312820e8877002c1cb80fd0fa21a8437780370876275207ec0fd033e207207ec9d3111e04b407e89d3111e13fa4e9c12d13a609f43e149d380160f341e584d113f62c6a27fc7c30fd2002c1e783cd18da04b41728397182e1ef20cfc12d137e223c3f4819f0f85035606a84fe833f002c0968397079a0f3c21d8c4f05ca1ef46f68c6d0d6e215c60b819f0f99223e4e987e9001604b41cb83cd079e10ec1e58c4f036a154c26b85230f9a0b943de8ded0d7e305c07384ab111d03f600587d113c2039c3e183cd079e1b6c07e81a71b2a31b435b88570f9a2c7c53849fb99222c7a4f0c2e501f927562a68c4e813f35d404f49d384fa20724dfc51b163523de32783830e1516862d088f6935f16845b149a38b42383a0d5cce10355178e2f181aa932f39f40d54947989206aa49fce61035524be2d08e68925b2c9c0d549299ae206aa318c6310355249e51781aa88ab11540d5491799de06aa48aca6903550e561ca81aa847f08fc0d5490f8b4231f2484cd9d0355076e2d081da920332c40d548fb9b2e06aa475ccff0355232e49781aa919336340d5462d8c5a06aa43fca910355195632a81aa86b30d640d5445788ae06aa405ca7d0355201e47d81aa900723ac0d547fb953e06aa3facab303551fc665981aa8fdb30040d547eb990e06aa3f2ca1d03550aa615481aa8fc327840d547dd973206aa3eccc8903551f5653081aa8f1f2b440d54781990a06aa3becaa903551cee51681aa8d832b3c0d546bd96f206aa35dcb3503551ad656081aa8cc728d40d54657942606aa328ca49035519364ea81aa846708cc0d5422b845606aa113c227035508c611881aa87e70fcc0d5464b8c9a06aa322c651035517ce32281aa8b0316040d5422d845a06aa2dcc5b9035517a635a81aa8bcf1aec0d545e58bce06aa2f0c5e90355177e2d085f28b8f1af40d545c38bc206aa2e0c5e5035516fe2d087ec846f168411b423b8b4208ea2dec5c7035516ee2e081aa8b6f16fc0d545b58b8606aa2cac5bd0355161632581aa8aff16dc0d545798b7606aa21fc5b5035510462d0894687f316842c243f78afe06aa1b8c579035508e62d083f882e7168432b415d8b4208e2058c5a107ed02862ef81aa8133))) (q (q (ReplayFast.packedGroup 6 0x174c3518219191e16bc14b863f073e041a029c87b00a602c406c8c9f104e11ec28384cb1741141e0d388a888f7036417185070422014c46d8841108a02c464f882700ce00bc23d86bf092a0a143708139027603fc07384cf06662e8438087248a0f014c46d8841108a02c406c8c9f104e019c23d83050966174c4748c61048e079443d8baf1152306c0d38e0b05660e8409c813b16ea033c69244a9816a1dcc5e682b881b321ec06c890710c218a4029820904f630644308841108a224c10d88db104e31841588301072727a470e427b90c20824314869912e21ee206cc841108a224c10d805311b6174c35188e911821ff42b7837d03ca21ec1c988271626019c63080d90bb6323c3b882b9016a09ea1bec37d13850e4e275858700a6125443080f9135d041e58888a880a7125427485cf120e014c43d80f909620f445e740539082211427485cf120e0fec24a84b30ba61a8c46087fd104e014c449821b16b60fb43c4877b01b2270c50d8247088e016c1eb40d983d2079c39584811981014e2e7890700a60f444e181e510f62ebc60f40538b9e241c430805310f607d4283405390f62ebc25884c7115100be420884510c2014c314802f11fa041c108821b11261afc1c984d108f617ac1ef85731a2630f460386990afa265400e80d91ad229741998503069e0dfc1c0854888f702c464f8b128727210442281070436224c029802f11fa0e4c2e788db0162019c64f8826872721044228053005e0a14083821b1126085410c88fd10c221ec1048baf11520d74705839309d6209c0d381390276308c1d080cf16ea2cba1c9c05310c221ec1048841108a041c10d8893175e22a401788fd0d7e12541c983df0162327c4bb882701fe069c09c439390c208243148b350961041e4208845005e23f408384e911b613ac413806700a6174c351824703ca318415888610c520e4c23d85ae872700bc47e810709d2236c420884509d6209c03380530ba6091c0f288610c5215b4254859c820f21044228053005e174c1c983e90d4623f424a88610c5214d446d8107104e2c4c0338c61048e0ac40f2865f07a20f9420584710cde19cc31d85930b5e1a0c33d87b301fe0c4c44986bf146a141434e8d7f16c91ece24a89fb12ee148c35b86f71219197e24a8b0716d114d62f583df0ae6106401a8d1300660ffa1c9c0530d462184314839311b615cc2b685b08727210442283fb020e209c033886100a618a458985b318c2102431d82b11a9d041e029886110f6027e07c88d6805f014c2c3802f171a21ea017c0530966210442285d30b9e236c1f58921020e00bc1e884050dfe0e4a017c841108a041c10d8893042200bc35780530966174c2e788db07d62484430862915be167404f856d0b5a11ee31d866f172e0a1a1c9c841108a086c4498219042200bc02984b30d5e174c2e788db07d624844308629050a23a43fe8471072618ec334809f0cdd0e4e35783eb0b5a312c3408c8102fa388439b8423088a1ecc5738534813f218416782bf0cbe00dc1c9809e820f00bc35780530966210442285d30b9e236c1f5892110c218a472d85b30ada1a0431d859d19020f44291840508e219bc16782bf006e0e3c385402f80a612cc42088450ba6173c46d83eb12422184314858711d21ff441384fb00ce1024203844307a2041c0f2802f0b3a0f6460a877b01ce1e8409d81a508f5041e238806707d6174c6e8824705620a3405c866f1c4218ec0838c4a8b9f21842f583df180e21ea1ffc3df09ee2652029c05310f50df652083ff16b5014e2e7805311b6241c420884510c224241be88931b9223f42758495135f2ef466c437d8d46173c420886105c60df419c89ae9213173c41389091742306c4548c13175a2432484c05311b6210442280670b9e224c3f98a408b9f014c46d89070ade210442285cf11d22304073887b01f238744138b1303961a8c26380671152132c44985a9043607a46308c8f15b9014e4838bf700a622a443d84c790822114142886111d223043fe80f91c3a209c1ae81a719460e841b086e51a862432029cbf7120e21841678909112621ec07c80f317c62b3c2748495112621ec07c8841108a2d6c1f48c53098e1adc2918a0f00a62432484cbf710f6132e43083351211037635f80d901ba0ccc6e284ca97ef241c5fb8c01183e2e8443d4c1f904e2104422828511d223043fe88a91836328c0d383a110f61b94609890c983722a41ae82849827210414288610d72069c1ae83a106c22ef436d81db15ea0cc406f801c98031a8c420886106fa21ec19c82e3135f26bc6d582fe86fb218401b82cf067a0df25fbc9070d46224c5fb84f710f62f3c1e88c710962300401b8c0f86863032600c841108a1e0431d8b0e979f13dc4e181e5179d2fde43d890711262f8c27484950ade210442285cf09620f441f087b918a92f8e4138841108a086c35185cf11fa2c6408482d7062625a41b086850c7612ec29186f50e1624325e7ca8306020f843dc4055904e1a8c420884511d2230447e8b19021201525dec0fb1c0528be7378a2e975b2aac1424a2f945e2f8a5d3c3e90b692e661a18b82972f02f45cb42c985920aec0544a57948a08a452b89b4972f11442454841908222a4430887b03f62aba588c71912192b862f383f318a521064208c0f104d29be2f88ae0886b) (ReplayFast.packedGroup 6 0x173a390c5350ff11c7635086f68e37145c2a482f48e2f29a425847138da21f7a0ebc4d10852109c20f80950126024427184d510421fe407c87770686267c24a83030962075c5304701815226f432586708d7b1ac474246bb8d6238a232fc6a9167d19763598de08bab136c6bb4171847a38b20b7c17102dd036635780d88b5317542d444318862387a0bac6ad02e9178e1a38a568bb70dec44b45cf8d5e32022dcc6ab1cfd05162f881448b270cd4610456b89e22cda005c33b001515a638c88f68acf027453e45658bda2b222a6c54d0e4907262a681c88a43153429044fb8a9a13ea245c54d091515262a685488a8f15342a340098ad600220e0c1c1001107160e28008837706ec00441bd837a002229cc5390011145628a80088ac715a400445138a2600220e1c1c30011139e273800889df13bc00444ed89da002227cc4f9001115862b280088abf159c004455d8ac20022244c4890011121624280088907120c004455b8abe00222a0c55b001114fe29f80088a7b1504004453b8a76002229ac53d001114762ae800888ff11fc00445198a32002228dc51d0011141e38b800889eb1c8c00444f38ac60022265c4f50011131e38e8008890f1c4c004447b8e360022234c721001110462798008881f17cc518440d8036006400887a887271c7c16a846886b3179c1f985b486a307fc2f142f58a360022083c5dd020d0aa625c82858d02015213dc2cb10b5051616a8a94820f13945ec40d989b2320202ac46308ce16b2029c2d312a100de2ac855301723112017c4730ab1007669b86231ac50026420805316660364483802f108a0a1437088c10ffa00dc02a890d0e4a1b143508107104e21ec5d08893150a00240f283fb132e2b9c3088613019623f42f3801c81970424686814517f6032c569848f1bc1051637c86f706da2b4a00ec86101b221ec01b82850dc2015439289df177a007424c802f0012170460683ab121a1a8436283f309fe13a43fa8a0f0d220cc2004c8db10822114083882700ce2c4c4308037050a1b8402a872501b221ec5d0889313be014c5998397120e00bc46087fd177a2a1400e81e5019a12646e8824719b20844146821309f612cc2f3814507aa002439787910ee60fc456c82b8828b163c203856d07d216f432e85b4820f0a1402a80370dc21c9443d80d9181d015602980d9005e21842c285e900aa09ec43d8107181a277c17a8207003a126466c89470db604542758145057e0c5c71e88b90e1e354c1a88af084f700dc38c827b00ab21ec06c886113be015434d84991bd501564308055057e05b415880370e3222a443d802f0b8217a42c2884100a62ccc1428907108a373c08381e5048a1af4309835d18de382c1cf829317c1015601b8719115200bc2e08585050a0154336860f134d015606c802f0b82121c23e805510fe1aec3488d53005e17a42c2850312761c3a01bc0d9005e210443080370b8221ec1ac82cf181a0e4c2c285e90f020aa435a8055881e01521c9c35910f621840178037121a0b3c2e0828510060b94573860f0ce6121c23e89b1158a354a1acc28506b2243460d8aaa86b300bc2f481ab006e00bc2f485850f020364420887b181a21841a684f70962200c36d8b7d14d10aa61ac82a880ab1034258403780aa00dc13dc87b1152236c42080531666209c422806701b200bc4308c0d13be2e741a681e505ea081c2e38c1b048e0074108849919b213ec091833306c2253a01bc05501b2014c017886110f630344ef8255020e224c10386a7003a00dc24c85850bd21b6c66c870509d6051471e8316820f03645424055820e2184167802f050a1b8413d8055148a192c1358ae506a614242904055820e09ec4308197059e236c06c8053005e210442288271626019c43d8bbd05ca277c00e8ac509322a0402a8cd915ca113433984fb0b0a16e42bf8cb719c909ee06c83a9181a21ea083c861059e236c420805301b20a14483802f108a1b844608c0915860ee448683610d8a1a8437c86e31b9e18ec3098ae510f614841a18a8509fa209c0f28bf51ba10366073802f1082211443088e911821ff406c82cf10f603e470e82e50996209c2c089e91126015436f8a9111fa2c6441140d990f600bc420886101f23874172858103ea09b44ed81e304620d3202ac8610c3a18bc6a9405390c200bc3f6887a805f21ec02988fd005e0a1442088450ba61a8c43088e9118203641ae88a90e322ef4486810700aa07940fa8e1d003a2e844cf8893104e086c5108109048e0dbc7424055850a03641ae88a9020e21ec0298baf150a306444980e700a9041e083890681b321ec02988fd050a210442288e911820e4c4838b8d18ae09ec08380d9104e2c644548bdf034e308c20880e71c3a04d40e58ab8882321ec5c68a8487270e4c1428841108a31bc43d88610dc223a446085870ade270c50d8ca301b2111c307879b0f7e11ec0fa8207003a1ee424c897f15561b9c208890d0c861b0c587869d0d72224a23dc87b10c22a1470e84c713d20b3c454439390f6014c0f28393150a306407384c700aa22a45d788928727079401782851082211402988fd0dc223a43fe890718ae036408388a90e4a382c377827b104e2c640d389610742090c09c8b7502120dca13dcc1910f5041e43d827b10c218a4167839314c503660178841108a)) (q (ReplayFast.packedGroup 6 0x21b2506ca0d0682262440c4a0d85ca1b5469a8cc91471252e2e485d10b9617bc4a58a0d1095252e2e5894b115624441c98828941b20dc57788468bdf205441988730bde21f24fcc07b09ee0542366c0f901f61f4440c8d451021043629584d509661a9c6fa83c5124a27e437e8a0d021a19f436686cb061e12e414a85ab08ea1542507c4f503860eea4fec52b1ba5275667582f493730ad460848ed86760b5447684f5076923b627a88ec931f13d44c749af867608b455849978212041420f840d0f1627524c0c481157a0c3c08082130e5515c6397857103ce0b74565497f8e62091a00ec6d5003a1bb24b8c1e9169d25464d08b8313b61f0a4a7c2090c662c246b2821d095e298c4ef8cba929b14344a640378dce1b1c01b42618d7e27c455d8260928f28e4180493d927a27f445889471baa21a24a3ccad105e0bdc07980fb01fa251c48c8e9b10d214642898aa30dba330a4a3cd650a2e09d472a493d868227f249dc4f5181124de2f88483083924a62b380a892430a54694490d898237322e2c30d06260d942e240958be20252484c5d11881241e24184148897165c225866883af13b40eb47ef8e1628fc3f748fd93620d5247cc53b0f7115a60de853f0011075e2418535018215a40eb800891ef30a412548f58be20b5448d47ff89b214ac32f427786820b941da83b700621ffc0c186dd06a62514664827691d30dec47448ed93e2071400548e986820ed41db81bd006109760fd8337045a1794165825c91cb0b2c52a48db8a6a1312152c28704fe02ec0c382a491ab163450d856d0ff914162f383f30a09230636282cf06c2230437c81a909c618ec65e48c186c20de44d886f9091218ec44b48a993461a72372c6e51659228e10d85d3021225a244bc2bf0cdd224e0de81c501512236241841a90ff1224004487b813a122a43ac4890cdd218615c824a854b0a9405445cf8be2173a42dc6b70a6a1c22422c2c30ce1210660483b5038a26c2372c35d19461b9241fc5150a360aa2380c4f5038a06f4380459b87ce166a413c3df1452208e28c8513198520864bc89c289ff2c544828091892a179c1f984ff0b8202423fec2e30b8e1a723fac1c505b20ee23dcc5e9164d1ece2f384950f651ea61eb879d8f0e109a3cdc0f913bd09be137862304fd12a628c851316cd015602a84a883bf01540ef46bd80aa1af23cbc05516d91b9602a86e48f03015449e42b780aa0ada3bfc0551c6d1aee02a86ba8e9f0154631406580aa01923a5c055126d1d1e02a8d248ae301542b8445d80aa11722e2c0550b891d1602a8c668e630154398473780aa31aa39ac05518391cce02a877e8e53015455c472580aa1d3a391c05516dd1c8602a8bb28d6b01544c045a180aa2f9a216c0550859143602a87288a17015439944c180aa1e6a242c0550f39119e02a873688cb01543a5446380aa1d1a04bc055012d118602a87448853015459c442780aa1e5a20fc0550e69106602a8b50881b015453d437380aa0dca11bc1d3046d0e562918c8d10d50c260e289f085532d1c00c801b002210ea142c683061216c213dc50b0a19080e2f68c0483af06f405440c1890a071400440958906104a02ac1d700a9024e2f383f30fba1414534405580aa1ee428388f880ab030447680550b9217642eb85cb107e235424180930be609ec338409384060a12048c483082214e41f987dd14d2104a02ac28501220aa41428091018223b4392846508c6239402a84d109961044260882111aa1684049883f097e2e1408488f91252223202ac8e5050a024406088ed00aa2354391839480ab0a1404880c111da120c04a88f90a7a015435a82bf10b501562b780548813120c07c83430386052c0c98513137a246a154c0950a6a23e2060c2850552030446a42a987be17ac51482038a061e02060c285018220fc2ee83fb0122025447c853511ca0fd426c82a90ef902563928b848127118c2308106812310a4213841f012a024c04886a10d4a1c8447c40c1850a10242f68203018110261fd84d109ce130420c88e4840717b443a820307ce08f43928285066e0d041a2888d114620843538b8511f214ec5858d3f0ac9030643a820307f6119c2318a2d01f603e407980c10f52084411386a30ba216ca142c40911aa14643dc88f90a2610345f885e90d6e0a12204c4090a320f7c2f58a290a261032204c8ed08121c8e2e5856f0d460152204c7250812146439185c109060024289840d12361f742f989b911ca1c2c35287fc8e4714642148427083e025404980910e461a7c35086a511f21fe45f885851a2e1032391c8d511da1c9428c8429084e107c04a809301221c8c3fc85e70a2610345f887fc8e4710242eb839589b221d4392846508c6118425c8b85080a12341ca88f888131c94232846308c2134427384cb0822239441088d507ea1a9420c88ed0bae168425f8b850812042447c8067111a24a441f45a18bae0aa220cc7230d4a1c943be87fc872b0f443fa420d8b8610442d083df0cc60e5420c84130406083407c8d068ffb2e1447c47f5896203ec07985190a261ea420682e7128d1ee639288f508ca119c362871c8f670fcc27f47818a3210323b9c6b70a6a2fc2392c2f503af11942308c43114621d40eb8bd68e471744154c6af08ca118c15445cf890619ca142c8e50ba213643578465050a) (ReplayFast.packedGroup 6 0x51a0c3c387030e0cfc12c87e905de10d434f86b904a703c44c9818d04a50966127833f1392240434f86b911060e2405480750ace053c27b87ff10e5094e054856714e9061e19f8253067e01c412784b31a8203dc0a381870ace0e1c054425387222c14427424f84a6093a12bc0750382053a129c33f0d7e047c452899b0459093e19f8dc710f1093607880e585de27d412680a901ca0e24346832c849b055c4fa80a883e70aec6d841c785ea23820a0c07117e5022e19f8225038e0b0c08d83890651002e005808b04ae0cfc12681410649050e0fe884e8117022c127800b135e0cfc4cd81f3028600fc0fe825301fe046c01882630422217c2488858849f002c19f81d313de00c41bf8ab282870b540f9814309960cfc1318211049e26bc4cd87cd0f6e0cfc24880ff04a609e425a414383e6093c4d7899b1366291419f8143192e03fc01889ef04c61edc3e68211092107ce4d7899b0472093c4d98a45067e13dc5118c97138200c44f7408b8be2022a0a1c33f0971022e12781f30116050c13c87c28287002c0f7827910d1022e0f9824f135e02c464f81430016022c3e681ef10bd022e377824f135e02c464f800b04b20cfc19381c30996325c04584390a96070c50784f510fe27c2045c1c30016096419f81ef141e27c4244808a864f26bc19f87fe83e7050c005833f007e07cc005827903fa0c9c4344501961a24846254327935e002c0fe80b1193e0cfc3ff885e83e7070c26581508287002c12781f30f6e08140a141f3801607cc0a1424f822e03c412941438016096419f824f0d1a140412980bf064e050c1d94501807e03c42a8424f8016093c19f84350a0215463db81ef10b1140600581fd10b112e64da8ae884a70cfc4da8a45028d0936005833f049a01d44f88328844717b443e400b84a6002c11185e2892313641f585d1075b1a8c586432580ea1242129c4b9075a08a4522833f064a053c03a8253092327c41d94325875a08a4522833f02360c9401883b2875b0cfc1d6825b00ea27c424844b982860dd408644b58162327c07887cd0f6e1ffc3e1449b8a06151a248c5e30765123e27384950d6e236a202c447088a101223ac1c1037602a2212c4990799089e2c0822706b10f1624489b0858313e424189b6821b0d1c16040e383061a9c26a8029021a0d9c29585530352038c67188af02bf1fdc41640e3821a0dbc26a852b0d4e060c6da836d016e11843cf85530352154425983c502be00a41b3848f0b7212e454e830b0d0211e4212844508ea2b9c11c80e30b6222bc41683431295123e295830706da0dbc5ae85a70b4616ac25a415f891e00a4086836d06de0d9c26a86a702be22bc1a18341105a212c08481a91389057e26a852b1b6a12cc1e2815e891f00a41c9848f10960b9417e80e701f2296c416448f821a0db41b7852b09aa12cc35383c51b6a057e0af8ce2872708f41afc2e512ea3912160c2d50765060e014888110de1f6c0c188730d8a302c086836f06da057e362852b09aa154c5558ce915ce15440af85f708e6140435a4223858229120c1c86f0fb600a444083fb030621f4086836d06de14ac26a8dcf15ce02dc30987a48307161c1fd80291102060c1b885c3139e281a0c1c02911021b14086852b09aa12cc353823901c617bc0848307097e126c60540e3821a14ac26a86a71419029e0538ac50c5500a6086836706c214ac26a82230052038c1af8833106e1c7c4c489a1198e28ec0c1882a86bf1354295810d06c20d9c111802901c621dc26a852b021a0d841b3822300520e4c071c81910221c7c16a8d9b077101a64c4881906822042014c0e3021a0db41b7852b09aa1a9c6da80290bba01a423080970cba1e7c3e2867d181619042128d4680d314ac26a80690a5613542a8406586e21662014c02900c905a62fb86408053135429586a70446038c370810d005202de2a88069816e154a014c52b1b6a12cc1e2836d06de0d9c39084610ede01a401484bb09720c2c15c824908021542014c0970f8a11843b787790eba19f4248848f18160ae40aa8641084a1ce41248731005600a41af81688e7312443ae848f02aa1de43a8873f004603b41af808302d101a61b7836d08c21dbc39c836716ba16e418582b900d1019635384d50a5604346da836d06de0d9c43084610ede2e3c086836d06de135429586a71b6a218425983c501c60c2c25d84bf092201945ae48618a5613544fe8dbc80cb04341b6836f06ce1354032824b13fa1dae2308bd08447038c086836d06de0d9c29584d509661a9c08483c51b6a0c1c25d84bf115a0c4c33e849107d22d74230821118161dbc31d85bb0b92088c0338731149e00ac43042238a56042435384d5097e0fa408683070626084407184bb0cfa302c31d85bb06da0dbc6da88ad012e1f143b58681044607342e486410bee163405085e5108d038e086852b09aa1a9c0718109060e12ec25f83130cfa16ac60540e3821a14ac26a86a701c6283610d85d30b4e12d4183c685060e12ea25ac4b50625169e29586810b4e12e225ac4b51bc9169e33d85a718151b3638f80a70c36364a071c10d06ce1bbc18284b301320d8450685870d9a0b9407188110eee20da366c815145a20ca071c6d505ca331c1aa89a30d3a038c3668e46941b28344198811106e211c1a18dfe941b283440a8a2d8726))))) (q (q (q (ReplayFast.packedGroup 6 0x1a342468853018a21640ed81e3045a218a12dc49509321a34171833719b60bfc07c897d147108b61f585d109b20b8c42a88310f62204c6bd80670422086410a84bd080e03fc1ea83330e520d845c441e383b2125c24c884f14e2078c25241d990a6213c11f886903b21afc42f87b104c6204a0ecc84f0592213c171869d10a6031442c812d045a076418c89ff0afa280c12d8c0312be095a0ecc4e505c6039c51c81d9034e29646a888308633213c171831903b20c0218cc9a3025a213c17183f9087a39546b5894917390b263d8881285770acc3a3427987a237ba0edc6a30d4a217c24a822c818b214c11b80c51026076c35c86bf10d2217c131ce9105e9095e28f8b4083b7213c4298237018a095c0ed82f903ca0934418881304b208fc43482f5036a1b5428b86e105c6147c5a085f504c6218c2f58a03094611ba131c8550bb22fbc26b85590f26217c24a88d4847f1b3c13141db909e08dc062824d05c6076c11f825b8daa28e45ce423f90a6213c11b8813018a095c0ed823f09d2217c2088259034e1ae44b58868847f096417181a7047e0bd428f85171682154c291825b10d2135c42f86bf1ad22ca42648319198d096e36882e30d72251a11fc68d0d26251a0edc237018a204c12c8853046e213c062825703b613a411f825a84c71c44386425b846216042e08358847f1afc24a8017109e0b8c36a896f0afa268c1ad8355130a0c6426441db8396214c11b884f018a095c126885f04b6076c11f84a71739076e062884f10a608dc126826310d2204c36781a7173a039c09a80ff0716076a131c8310ba6204c42981a7109e2154131827905421ca471381348543069c61142998a560bd213cc63f04320da466786750df9098e7138b9a84b7072c429884f046e0934418881310aa171c35c831f06360c7443489ad04ce2e740738b4d04b6069c61187290269096e31f821905660da414c425785c60bec409825704b3138c17a4257849a20c41718813034e25d4601886303ca0fec3eb8c2304ae072c0e982fd01ce04d407f832f12021afc4e18a1b10be111c081872684af1ef407d82fc844f178411340c5909e093406242538b8e0812126c337199207cc6b540c590a6219c11b8813109e3a6c1ae883105c6031442f84950d7e09342898e230a322d02126c863034e3a6c42a87d70f8e0d8437288690db606ae283885a818b3a6c2088831060a21543eb84b309ba258415982b5165a083443186e510d20dcc35c850716ea06ac02c824304720312106c4830822083411c89b6846f1ec4427422d8b8e147c28b8b4105d623ea100c3f30c9a0804499420587ee3a02100c1930a9107ce4ba80fb0f79078e30f8e0681af035c0848492837710742748238831313d444983ba8247048c0c3c4e712ed051e1758e7319f5050e2918008827b0fdc30640c78be2031a08bc2cb14dd039630986b48117022c37840c593860f44483408b84aa2994652408986520cb411b85c680db2544434404587a2363a01ec33f007a03dc07887e9008a01b408d80e480db011401e80f701e21fa403684cb067e053c0dd80e4808b00f407b80f10fd20bb40e5804510fa21bc12784b3067e0c1411e805900f601d409e887313d624046a088830ade17341f584d90cbe14c45ac85ad080e18fc31e83d3044201c63b68484807b01b4265833f011201d401e80a9023606ec0a5403d811201c403d806d09960114427803d0fd21264709403d81460b2411482ed03de09a40f1803d1829022603684cb067e053464a811704a6050c19f806d099632540a881c1015207cc427404580da0cfc0458071040a132c07b8a2502a2011424b84a50a3207040088621011102ee26087aa8117161c04581170236088c062408b8176161c19f8223011609343f440c780f613e444640bb80da0cfc265825680db02ec08b811b00da17b4062c33f0586022c10087e880db02ec08d833f018e02a403a806d018a232a036c24f00da220c29584d50d4a02ec07f833f097619f437d82eb06c2051a063c24f00da220c05d811b022e0cfc06382eb070e051e48a87ff0be221ca063c24f09660cfc063807b00e20fd443987e90ffe115a063c229067e098c164884e80db02ec08d8117049e12cc19f86b900da031c054839114a61fa403882a10936061a063c06d0176031411680c6818b21f412780bb022e12cc11c80c510e635ec10880c7828e213a062c075067e13dc511841b0fd20894479406d90fa093c05d811b022e12cc19f8889031201ec27b85e1018e0314036825381ca1fa2063c6b9067e0e444f58a530d36311c3f440c589ee01ec06280c7082a0f441f089c30fd207947064189849e135435285c90dde21f405d811b01fe1f6c259833f10e62d8c1618d7b07d6084462584bf0c76148c2968187015601d4280825b0bee35720c3c6b90722394c4f541478236045c19f8075160a2edc3f440e5976e213a05dc24f030e2324357833f137602ec3f482ef01e20cb435c80e500ea159c0a340bb835e093c0c388c90d5e0cfc194821100e203dc0a3814d09a213dc43982530d720cb434a818915da02ec0228a7710f901161f282050089062635c85d1049e0fac35781890e1e18ec2d94253849e25ac4414187867e27dc1278187045a1abc190822904a6093c0c3822d0d5e0894114833f0fd201c407b83891252) (q (ReplayFast.packedGroup 6 0x17ac1ef846f05f2167a12bc03709ea214a115c22b152908fe276853510b603044f641a183420dbc1eb40e581ca05c64338517006e214c38f8b4b0dda1b4412b40e582e22164427803710a60b943bb88130dce00dc429808910a21b1443487190bb6039435b831e840300dc3fb885282e3213c01b885306e60c7413b823f090600dc42984f506e6022442886a702e2217c26e810905ea146428988f510ce2d044188aab10d21b5c3238201127e1c2c24dc21b05ae148c249c307062505c611f817110d20bd46b9423f909e0dcc18e83fb006e214c044885110aa1f5c11f885f092a07243bb881305f60d0441880530832218c23780f305f226a43de44198352138c61183b080a7195402943b18bb21a9c10d8b0f16b635241f6878913021cac240829703ce0c4c028899685f700dc429831d0eee204c0d484e30112214424a81c910aa25d417e82fb0f7a300c6fd80e715c207940e588630ba6086c2b78245049a0a446118418847f213c1b9831d006e214c11f82778eee204a11fc84f011221440718869047e219c084827686e70224428841109d2217c071886906e608fc43343738822022442884e910be038c43484f7102604244278277840200dc42987190112214435386e7141203941898277043620c2190c51700850c7634d81c906e5080601b837b10a507261f080fb096106ae139860c831f143c0c78546830b1adc24a869d06e60f8407d8c3281cb00dc42987190d860dec49f40538a0a010e2f38200806f010c433835d063a0224428804310ce039401b87d700a6218c42a86db0d6e061442c81ab116a139c1908535016224ca0d5c36106ca0d8c0d5835d14ce33ac1d841858086219c1ae805301ca38e4637803710aa0fec0b881af0ab21bac1d2844501721e5a072c7d70112214402988630086219c42a835d072e0c9c42c8493035e3a6c40983a1074a0d941b180e5076220c4055884f00f612341a2898b030a0722249c0370086219c1ae8171063b2aac434417183b20c9201bc85f0112214401b86dd0db61b7c4348b4101c6146201bc85f063a2164021886706ba1f5c044885100a6218c42a803702e20e7c1d08b2d032e02d40cd881307620acc418848d109d0ec61ae80e50e9505c63eb808910a2014c431804310ce21541ae836106ce0d941b1886901ca141c418893f02e208e40638812806f0d740d784d50dd622d41d28613006d0c76021886706ba022442888550fae0c9c18e81af14ce22d4017803786c600da18ec04310ce0d7402988630fae215442783b110d20b941fd831d06c20e7c59683a11026066c2658b3110620acc07243b1808635ca18ec3fb01122144283893f1b920c742ea88311662204a0ecc5070ee5014e24d80530b0e010c433885507622164193851909261b9c5558b410d8e1b2443486eb0b42141c3b9885f07ea07643be449b8926010c43380530b0e215437586e70bf61b242d084410a4107662e881d88763010c43380530b0e21541ef85eb14522d04220835d18de1b9c37586c70b41014e02188670926259c289849309fa161c021886710aa014c42c83270dce1bac36381af005e1682029c5130926010c43385eb109e0ec4029449380860d7443342a186c636da021c08910a21f2c263871110d2213c07182e510be125415080f909d60c04258851703ca147c0218b4109263364601811502321c6c4fd449387a20f7c49787dc85431f2c263808910a21c444348367035e1a9c42a87d71026138c1d18ddf07ae1244150874a892306bc1d183a1142202e464e813a87af04140ba852f03010a861b382a10ee900961eb802d004a04ea246c0f9068a27e2072ce0b0dd6328c63780e488af0c0454182e705d20f843de44398c8a1c3a02ec4df0bae1a9c0718b5506da149c37c8427052a18fc3c58d49061e0fc416e872f0e8a0174203443583422e7a202cdcf0dc6184c24243b780ba018c20643b386ce2cb21c8c57d05e21a721c4c34d12890dce1738db8865f148c06c43298b0a1c3a193c32710d2139440984df05ea219c555835d10a61fdc427432789b2217c26f84d107f614d435b893301620c82192c5190a262d02190c6b70a6a141c5f885850a32345c5a0431f8baa217a18ec08910a2139c265885f0baa204a0c3c6b7030d00ae3ab811080430084015824686371fcc123431988f623a2164c1e50459093635385d3127108b62ee8ba882531b5448540c589ea0edc06283b48243297c1da40c5837a26f2044c84f018a08b40908e590d7e0cd4194808905c625d453681290765048642780c5066a2e845d781d303e50226062884f175e08b442782e3018a0cd44de8af310be05b416282b1049a20c43eb81e5011203fc08d81211026300c26e88630bb209141088e590b8e34346e88bc71386286c10c844708c23262126c24d109d096e1e88e32846f13d450c422d86ea0312100c49509d208020f1c447088a102a0edc27503aa34fc5a086270b3907661f5840480a7014c40940c583b2219c429827d10d208dc4098853109e069c35c80c510b213940ec886705c6093441885dd00ce2cb452c813906c2039c07f8b9d066607945ab41d98daa031442c884f03b21a3424b849510be0fd426c825b10621ec42ee881300ce076c0f181e5048e08443f8825683c7204c4188853034e389c52c41db909e076412d849510be) (ReplayFast.packedGroup 6 0x25626889350472247c04a43218c52005a18cc51316910c1e35189728483120c1834181912e005a01ec03d10d505d62f684d2814f244438f887d05ca029a0b7c52f06de2ff40ba816f030105c629784df1512119a039c21b0b92176403983191a9605c448980e30906090445584f50642244407184f515ce183c12b86728643146c20785151b01090603985d9063205c4489824101c60bd41b98910863f14646c041718632352c2ec85c9043608444968691064222ac18f89110e2205c43dc85030c550c862f487190e750c7e18c82110436172449686970d2217a43ec8d4b00e6176418f84dd09aa20a42838c470f720c5c29d851900310c7e10885c9043616142dd83e9125a1a442f480730d4e0c7c25f84bd0a461a142668328863f0904185846c863b082400b43198632086c1eb431984360dc410885c9125a01cc25985dd07ea238c2dd80e30be6005c31487e10113144c69f40738bba172410d8211011201cc1b8831908320c7a039c5d90b92352c41488ff06ee13c42f383590b76127432b85810c961f2408e807317a602a218cc211043617742ec831d06320904190837386ba28aa190c21b06420dca18fc31f10f10dce2ee83d711b10c8610d85dd04221944450821b042219442f382110bba086c1b885c90112207c2db88730c9629141a183730cb220aa044c21104361774353830501120c841ec83b31142194445343b38436177410883210bb20c741d9831887b317742ec831d06321b142e488ab06ee348c55b85ba8643176418e83d91a9623fc488832101210f662ee85c907b210662f386510fb223841f7cdf30f1d0f6646c88eb1205022610d85d90bba02242f388d911fe0f5e403801681130224108821b0bba17241eb8371167616d21ebc5d910f90dde2ec8d4b07e623fa044c211043617642e483771a9623fc2f3835907e61a4434c85bb0112244438f85171c85022610885c904360ddc6a585d911fe0fcc2dd863b06b21a6434b86910bce04b42ee831d06321a9c18286c50df21bdc1b0852301120d5a1bbc21b0b920dc418f4373940a267c3f08a6100c907de0fb8016864f341434d8499092e116452643258036004400c83ca818311ec36c853b018105c6496869102e10c7e4ab8016863b17742e489ab11ba23fc1f985850b750c6648289130ca2238a18bc581079d07fe0ff8016860f11d4004423f90fa175c43941d989620f4463240dd89c60bd4272887309ba21e427181d910da0374441847b047e1b5c36c82fb8a322d2206ec4dd10f21254272887309c6134406e887d07be144c25885191692005c2f58a2e81bb22040ec886d09ba21e4272887309c6134409682fb0d8a1a8424a84f5090602442b4856f137a005c420830706960dd41dc87f5112609ac50083531a7a1444594889f01ba12c2183c96511c90bee2e5809083b3369426e887909c6144c28c81d916910b2657580168227044c4e987590aee08543c68bca858f2b7c00b42958d5a0dbc390873118e509de6128b4884eb1b6c5194257859e005a110c0830e861212107c0b71a5a1e92060c0c115810806163801683e70f043ce83d883c3139c49941b789ce20920d1c1a3036e118a0edc2930441060e2b7804d16b216b414a8b550c8634a43df8529098105c62f48ad0829b18cc00b40c98192122a040c14b010205320b6c18310d503963688cf4818721ac0718878811325b42674037836611dc2ac401782e200dc429884f002e20c41a08cc903e6011a00bc03710a6213c17287771026005c42c83270112214442a80c301ca2d3468680e701fe0424180885f03ca125427389fb0b5212c405f85390bce35846bc40e590aa022442880e5002e2164193884f05ca00dc42987771026030c35380670bba1f5c0b68d5f026e03fc084885f092a139c4fd85230a6a21a436286fb1a5a0c2c0c2c46117a209220b6c06701ce03ac0b0830102720794214822c8187019c52d8bdd19aa039c07480eb08ee0c0439882c8802f00dc429808910a21a9c42a87d707f6005c42f80c301c61354427816d01ce08044098109008e20c463d8c5f01d203ac2968731061a0c4c39986830d0a120414b84bd0f1209341f7416d909e005c42f808910a2030c1008bc11025030e00b885f006e214c04488510d4e0c9442782e50eee204c26e8109018621a423d837b06320ddc316849b1061030e0448851002e217c01b8853109e0b943bb88130212137419286dd1a4e224c289841107f61a9c37784f5090623d400488310a46152c6868925097e0c1c0b680c2808f08f41a08a8d05fa0ba46fd401789d2005c18e884e802f005c36a86dd0db621a418f8324802f12540c2803710a6213c0e48017008e0d6c56381db01820c94461860b0f7a1a74261831683b721a40c2803710a60bec1a0870d04ed005e24a803710a607240ed80170f7a25d4079834108de083c22b4017806e214c0c28017130a03044d8835504ea0c920edc495011200dc429877712da193440981c909660fec42888550fae0bec1a088310832218c237850901e6117c3de857d03b5061601b885304ae21a435b8495109e256c02386db05ca07240c2860b03c228e445c871684af095c01b88530e3e0c7e13b803710a6213c1a082fa84ef219c427808910a220c425983fb006e214c42a87d7063a1ddc409805305f6106457388630c1e))) (q (q (ReplayFast.packedGroup 6 0x27a46dd41878ba61fbc29e8185857e005a099c5d300420004495836106860312097c697188e0ffa085c93b002d02d63f989c2810321e4628887280972c3c47f4029961e244a000c00109a2086c2e986a7049a2c3c2d989690cf60fa407f8081189a148c37b802913c6244a014c00109a200a42e9821b12d203fc04084df004208f4025824d0cf61a9c00084d10102313429186f70436174c4b485b301fe0fa44bb86b7110502be58b80168103086c2e9800109aa093434186a7004204b426f85b307da1e443ad8111019a2c3c01484d111fe229c46c83df10f20d0c07c8a7f14e212c2025c495144a03e468288a106860202015c5d3125500a62e9892b0436174c35385b30002137c26a83ed0f220d94027836308ce174c4dc80b3056a117400084df09aa086c2e9824503ca13441268b0f0ada15542918c4d11fe1f9446c40018436174c35389691bfa09342d9892b009605ec2bb802906c6000408584b700560e742a9402b9756092439780af083d00062e9892b005209342bb8683043625a40bd804b0d4e16cc5878021025a0d8c10d8001073a068c1228bab0ec607b2000c21b0056119404b84670eb21d9c3c8855902220fb4000840117f100ae2d289b88053005c01a824d0d0615b42e9892b043625a40bd804b004218a405a81e5005639c44f985990cce21b413f826d005102d61228051014f0a3c3b5402b802e008401580a7183221b2053c035002e18a4167827f0ba624ac1b086a7004228dc1358a4507721c6444180e319c6029c43c402b806a18a42e9892b06c2093433d86a7004222bc167827f00560ee438c891901c61bdc0538902805709ac52240298daa1bb4096821b0ba61a9c6d68de7019a0ba418081e517160144014836d0056107a01ac035161e008445587f710f900d658780351222093433d8962806b2c3c01a887c814f148c2758c4c806b174c4958361161e008418280351a4622ac36a834305ca267c4a28d3506aa075401f87c8806b174c4958361161e1b3c38882e51a6e1bb456287951b01008610d85d312d206dc3538dfd114600d427185b31a9209342bb892b014e161c0104035836e029c2c3821b0ba608f43538d4912d237f412685b3125603fc33d857707d20084268803509a224d424a89fb030e148c37b8b148043174c10d804b02620a3c08280b507da1e243c8872b08ce016c0108be4816b0a3c082804b0436174c2d480b5025e1dac1ce8a58816b02d452c80210ec1029e0db81850436174c3538305125625a458785b301fe04241f488ff014e061c69140a782662c3c2e9892b06c2029c455418589c6086c2e986a71a9224ac4b48dfd049a16cc0258109020a15dc098828f036606141f641b38f121e44395846700422d4a0c2c037043625a4495812f14b504ce0db81df0436174c3538b0f118a20046a4824d125625a42d98577021204140988399051e078c1bb81b3026606121bbc4e319261e2c39783ed004229620f1c8ab0d4e174c10d824d12d2042447f867b09ea078c37b852303f3139c62641e38436174c35386830ade244c33b83130b660d8407f810907d223fc42d86b70a6a11aa098cc61175630aa097c131025e00845f6828f0819077e62b824c806b17ac01a41b7902a08f418281b7069a2c3c41481d790ba005a0dbc21b0ba61a9c366882d161e20a4126867b0b660fa40eb81df103e0fac41281b7091e31344aa882e83bf15b41ef837718b5075e366882d03ae093458788290f9e206c0f1882503be207c2b683df090a11bc70881f90b3a183c62d4485890a127617480f30937298c00b44858ada316c307849a83c71b3441685d303ae093410d85750aee2c3c259848509d2207c35386830ada20a43e7881b18b6183c0f180cd0937005c1048d8b0b3a1f4425689de83c704443aa87850e56017c0f18614890b1a9c2e9821b0d9a20b42d983e9049a1a0c18980ff189a148c67189e3105d075e58788290d9a20b426881d709be247c40f849507be3414708824d03f219ec4b28bc883af134458788290d9a20b4353848503ae20bc243c6c512aa3132242c20d1269075e27a81d70162123a240c71f0f9509c6138801688db0b946f689a306b5118604a881888bf326c35a43b3802e285c0de81c5142627c41da43298766121c234882f065220621d9c51b07662cf43ef44578c46005a225c4830b821c021d9c515076510661f58306881f18bc00b43d98142189c22543b38a36360a090c12106590b46168801686ef183c18e859c840f081c00b4095802e09f441686d5102a0b945bc8017102a2ef470887d104fa20b436a8017065202541cb881b09320bcc0d7881514c637546c38c17105220440f285d911aa2fbc6c985590bea1e4a1b9cd57002d0ca619482f51c5d0ca617a8e74812b20541948e791cee13441bb83d1012a1254258851f05ea364c7088b3d0c360dca1bbce77065239e46c9861b05ea137c40f8a271052134448f84950392147c59e89c303ca0dcc7088ba3137d0dce24a81af05ce160c34e86bf102e0d9c1d18017056227a2194ce791cee1bbc1cb88150652134428f82f51b262cf448f84df092a207c0e483731c2226fc68282e91cd620a41a68cd313850dce24a82e70b061a7435f834d06b3276c00b421d843a005a194c81505ca39e436a84d107a2145c17a891f002e12545518e110961) (ReplayFast.packedGroup 6 0x24620cfc5f51ac9024e0478dcf122500b60168913011f0c8444184ff127a213424e808d0f860e6423580e70bd632ac471408d81f6167c34c849a805b220c27f84e3005a06c4047808d0212226c74d86411161023e44188d1127a213463d813900ce023a046c883127a213446884ff09c600b428587af033e039c04680670272154c0be8536811b241424a88d111c613a425880930ab2154c04687968363234444184ff09c600b421687bb127a213440689190c2e15dc4898c230bb22ec43c080e9033f2d4c655808f8f2e1562016c4ff09c6220c016889b033e24642a98525120a1afc49e884d09c6023c0738ba11d3622c20cfc89b09fe138c441893d109a04b42bb801d12262e2c38f85d9086a154c4918523120a1afc04780e701d20e645ce81e5040e3a3c0d88d6909d2238c0338dd1057604e2047c49519562a9c27488e2805b220c49e812d060a00b448c801d17161c7c1a682fd06b225d407d819e805b13f427f84e3110624f442688d10c12156421a85530a461494482808f12261764328806714b211dc09c80e7019e03fc24a802d080e0fa41cd84cf03ca1a3c180402d8b1200b4398822c8ca3241427f8883127a2134468880d11c6010c1d8c5d90762086c4b8408f89fe220c49e884d0b0e144430a80010f6a1eec3a687a3029e190c073808f1b5d18ae3ea8b8703ca37444714103820603a409a44ff89fe0bd448c44ff910618ac27f889b0c832e845d780fb01e607d43e14633890610442fd84250f860ba40798513060212c448d81e507a2270c2e044ff8c56095c44184ff03fa0b3441144ff91061544172893d109a10943e180f31b0e126c0f2891309fe308c31981090272019c47184110962208c1e8863593861472319c91311a2203448284e719b20fec1d8809089ff04b426884dd104213fa315c883127a04b4458862b060a18be1a689450aa207d44ba85d48c57226c59683610592208a314c47f1cad062616a85ed067633b40c44623836e09fa1dec5eb104d0b1e2dc884a854b0ef415283b4838b26c40e2882a807f0c8416385971a2600fc4ca410f994623444068c2d1a42043c39b462181ce32aa069c0d30e91176e00d85da8c3f17b41f3461d8c3a1eda14dc39900ae20ec172829a8c3b0f341e480f91861053618e814d0b39182e18e81fb108d17ee07d8207194d17be10381f50849178e34985510a8e10922d3c3990b4e0c022edc019002217522dcc8990b7220b22eac0fd0fa1170e07c8e108b73240c63c88e08b6b0be42d5c20703ea109405f45a7840e109217ec35905fa0c0c1748da682eb07d4530401782ea005a0a0c141002d16967048016822f045c00b45a39082005a2d0c8e5002d09be13780168b3f362c00b45838f36005a12ec25d002d15de4a78016854b0a9400b45679182005a0dcc1b9002d0a6e14d80168acb2e6400b4551977a005a101c203002d151e551801686a30d4400b406f80de005a29cc7fb002d14a643280168a3b200c00b45118fda005a009c013002d14064ee801683f307e400b44d3972a005a266cc17002d131e2b280168987393c00b44b99a12005a25bc9d9002d12d66418016895b33e400b44a38fd6005a151c2a3002d121e57a8016890b1e6400b446f95fa005a235cc05002d1196603801688bb2d8400b445b9502005a226ca1f002d1036578801687ff2a8400b43c79402005a1ccc9df002d0e4e4f38016810b021400b426984d2005a1bbc621002d09b6136801685030a0400b42838506005a167c635002d09fe13f8016850f0a1c00b42cd8c3a005a0f7c1ef002d07d60fa80168417082c00b42cb8596005a160c2cd002d0afe4ac82d701fe2d0c14242a18052256415083651a510af60e1826b857a005a126c63b005108361a083928413183c0fec9e9002d07ee0fd801683f3160c22d41ed89ce26920f1cdd5002d077e15781b784d6005a046c08f011a14dc3d687af0f161e9c1f68643060d068e0fe8016830f0f24258414f91ae005a0a4c0dd102904ce00b834317061e6c4cf881c80db0d0c03640e587860f1c2d8404b80c2374c5f6401d803a005a015c95d002d00a601480010a3a0084000802b009500a6000804b005214d40fc402b89de3132014c0210002012c27786a7029200a40158b0f06ce22ac0728487115d0396072883e805300a409980210002012c2778c4d0a7e005c31488d7057e27a46524149804204cc1a180010386012c277821b0ba600ac1b083bb0562092402c814f01fe25a2099c13310da052401080010386012c277802b06c2061c441853510b6002436b86d9089a2d220c3c0210002012c27786a7049a313433d89548293000427a41338042000402584ef00560d9c44185351899020617a88ae80970004010821b0ba61a9c182804b18a204cc040802b161e0d8443e88dd115613e4691850712d20b9436d801701fe0cc41aa826b08ea090429e8a3d00ee052204fc09f002d0206099804b0102061c35385d3043631440008021114200ac1b0836711c6005c28386db11ae1cb419880ef1309061e04080010419020611c80010042086c2e986a7010104ce11c80010042086c2e986a7030e04cc040c2c10101061e0998b0f10f9012e43c804b0002174c495818709ea141c45383671209061e2e9821b0042000449583610266229c1b38905030e005c1048a850c52)) (q (ReplayFast.packedGroup 6 0x193429180ff0aae04e42388abe85fb14d400e42bb85aa13d415d42f985c61dda16bc9750f9109ce36286a109ea1fd41b086f90c762b9c3078272853b13d43fa40c9819219a214cc69b0b4d031619a84f514320c2406241bb8376105a13ac34306b109861bb859e81131f842f98088815f0a740578b2a84b3029430641ed8a2630e2029c89501c623fc274805282eb05d42f784b081c30b8c2e3851705ea135414c86a101c2249c47d83e919ad03861cb851f0551029e24b82eb1c3500ce12c88e1014e2284019801d0d8a1a8427180e10a2630e427a86e30c1e159c0de40a789c603842898c39025a24d424a8261003a1adc29a848f03da1b5c05883f70872029c34e426184b209f447040e189c61462060c33b04c1029e0c8832301c2049a019c4e308f61374268812d06f61b6c42d893505ae029c23d86db06f6216c347869b05e20bcc38480c10f9a0f8425885190a8200cc6ad8415047218b2053c47b119e029c35c8013836e224c00940a788f609d415380a685af256c28985191bb509ce24482d90cdd06f6015823708b609cc0de8e8885a7172c2e988468583224c2af8bfe8577070c4a042a1936200aa14bc4570c1901ae166860c8087212c4088297003a0a84423804300d620d417284e3108e1b143e988390352317c66a8bef15ce373c309805d0f2e02cc0adc943027501ae19a8e9b106d010e6fd82f903ca138c00e86c50fa620e474d81a918be335441b8bef0a562b9c6e78335080a210c309850d106a1cf43c1806b01fe275c0ad805d107a00944e1804280bb11dc02e406b8352138c3e98839026a04e407580b300ba01aa150c31d10223a6c41b8ae7029e183c07980fb03661f0214bc81109c6212c14b8837066a20d4150868f0d6e17a44218109035233545e089230272039c075830103ca053c41c88471416373c22184030f510a864258297106e204427186db06f6317c29188de852f3a6c408429187d62c32134c49509d23412128c3df0a26023a117c8f90039052e28d8515177618dc376401d803a220a05dc4f10bce02ea087c47502a2052c03a8aac811708bc1348afa80db1a9c150401d852e027c14b80f9127a022c44d884d04a2238c48982e5060207941be801d0a3a359200ec01d105e022c44d893d109a2464489806d11620c1417282b906ba0a44637810e857313341a6835901f90a46265829084a30944458806d803a01b441742519226094414bc01d105d094627b829104a22462148c93d109a09be2ec80f906ba09b660c8d3503ca00841e88c570b1d094627b80f90a2e2d2c1cc85fb084a3594618827116020f4405a424b872e0d1c4c48832846f13d4113c893005500ee13f803b151d071627a81bf838a03120d9cbc904da0bc46b088fd058209fa0d8cc3b01f9069624b85e2833f07f407e419984de09440fc404f809e12f20bec3210fa905ee0f1853901f9056624388b881fb03e407980fb01fa3842098c495163d029e1bd86db08f6224c38480a7158502ee2f0807b044e15ac4e040a78a7a26f2037c47f0301016e0ac88b9058601bc05440518596173a027c17d0175012e23b822d1ba20a343b5404984d60bac0df40218bde0be425840018042007438c80010b0a17a413a400184ae007438c839709c60004025804f009200b2027c63b043608f41fd806718c2177c5ee82910ed619c422780ab0915012627186a70096174c0008257003a1c64024404b809e2d6c40040498c76086c1cb804912b20c4c1b0817b052e0ee43858733032e148c025404984363524072868305ba16c40248bdd04920a440d9876b07da042463d404984361a0c2d882dd0d0a3524072805b04861d84098810909760b5c0bf86bc805b174c10d86a701ca2fec1238051048a012402d82b9132e31cc3b8402189c6007419080210e32095c01680010c762014337402d81421b02010c01d00420c842718305047a21b40da8ba5005a07940538585135602843f08b87053a2cac1f180af90f619b2053c6a70002174c10d80e50b522fec123805100b6265c2e2402d803a008443683210faa0004271801d0042161c09681b5005a156437184450bee18543da874d0c862c0c1598d3a805b19fc169895880430c1411e812d0a220c74000863b07120c74190871904ae19bc335828708a202f42f5848a803b00840d4801c8043220c00e8021015e21340d388b109ea244c0cb8823046e095c08582cd005a238c31981f508dd00b644d8823122617641fd84e500ce00b448284e70b6a09c413f402d812606940cc88b111a22034084813701d61cc401680a7061902be49e8882812703a4554408f83ee02ba016c80d11a224f44268bc30e5e0924398841f1136086419a85c716d5008600e81a71162220c49e884d09ea0ef441188e30c3215ec03385dd005a00841588c610496086c0f2889b0b3a12bc4e64021803a069c45884f5110624f44268823077a238c0968b15005a1774033857b0c320c742ce83d1095e102c4e68471113619bc31d8020805b1864050862b0be6381200ec8d1025a220c49e884d09fe138c049802d0846067c48c808f003a244c38f85d90aa615642918793088611cc2c5859111c615bc0f287b3173a241407386d501f603cc5e087c31136129c56d419f812600b444184ff09c624f44268559088a110c04789130bb23192049c19f0126) (ReplayFast.packedGroup 6 0x3e43d8889901c6240c275849519b202fc21742c5858a0edc1b383a3079a0d141ff43b786e62262162ca47058a0edc1ffc1a710590ede47086a1047a23341e683451bee20b41b6803303c6039c07e813b026a072c1db42c5847a0f346fb8367058a0e8c158839706e6078c07d80fd03fa0ffc151840f010e1b7c04e809b1a9a121a1e6cd350753332407e42ff9222172c2ec817b10950b160cb81a7091a20b2157c2e501f2347417f400d801a38620eec191001219bc281854b0b11074e0c8866b0ac219b20c8c513054601f64e7804f8a260b3417a804f08b2064403e8b48832311645df860f134e2d1a093c019064a0bf429f84c5099e13bc2f181910b020e04093404f8642013a0aec5570a8e30e2027c513009e0a8a035c2fd0a7e17da027c04f0a2611641668d81064a004400d8019187202943e6896706ba2d245a380c500d637245b3404f8a260ef422c860f059a0a8c6c083250022006c00c8c3916fe02941df87cd0bae057437486c30cf619f436386c90b16013c2c285da82bb0d745a48b4702170d040e2404f8d4a13641f583d3009e0362052c2fd0a7e078204cc53b0c6d01f61e684590c1e144c208810b068601f424a81c901320bf457382a281331044312848309ea002447382cd14d20c9420a407d879a01ac03e810b066a1994289862509ea116430782f503ba156c44983a90bc6029430186010c0a0abc0ae809905ce074c25341dd879a01ac03e86650822144c24184f508b200240ee854b0ca1077630782f503ba14f203ec4110c4a120c27a8671058a26f44498569047223bc03e410b8216104428983cd0c4a120c22c81c3059a29a4008832511ce105221fc2e31549026604c8e7b02b910263078ae70a260a8a035c2cd00d501f628984f50906104467380090836102403e406b818a1164289801b002200641e78325079a183c17a80a50abe10fc2de85e500d50f362ff83cd0cb619643078ae70b52224c573865186f60ee2034c0690052205a2ffc5ff08b20bd414143cd8bfe116432881878a26132c07c8011003600641e681868ca317fc22c864f8a261602318c0f90605189e07c8a49017e31621c1c385070602a2312c5f1090613d44c345db8bca157c2fb85e90a820654422443f877a11f4117855f087d15161de85448b03176c5a345458a7617da20ec53b070217ba11ac4830b8210720eec2cd014b2b9c5df406b8abe15dc2c2806b014a2b9423e85e907062cac0ee823488fb157c34885570a8e10fe1928594814b16142bb855f137a27841c285810bd2178c2ca85570a8e151419283f508fa1164334406b8b0a15dc035825715c901ae20b843f0b0a15dc2af80a50bd217dc1c18503046a01ac00d41dd85ce0774253c4a7060107762c081dc89430ed41dc8a4506950fbe09886270f650f9e35084df0e3a34b46748b4481930bd41f78625014218c42f980c8817b02f424543958b823a0a1c8c1ff095a0f9c5a4851703fe05f40ff84ad07ce2d2424b86df072e131c19080170596130c1f28599072221cc05883c90ada0e5431d866b0a9a144a1cac6a111021b1427e8e010dee21e41b38394889b1134250464d914e137408488a107ea019c41b8c77061a0fac10885851649191e24a84e70a7e0bf429a89fa829722bc4c8814a8c8b0e2c164464384e210f425c8df106a919061f584db080d18de1c585e88c67134c2c5462d89b62a5a00ec41707160072287c50f0a9118ae1728e6c832704c43d981930a2e1522313c1930a910b4616880a88c33150430ac2cd030118362d485e8883318ec20c858481971aac065454d8dde153204cc6ef01311526377854882e71bbc0b9454b8dde152a00ec70f003917de382801c8bdf1c2400e45e98e0e00722f1c70b003914f629e801c88f711ec00e45cd8c8a00722e2c65300390e361c6801c871f0e3c00e4385870a00721c1c3830039150e2a1801c8a8b151400e437b86f600721c0c381003916a6327801c8b4f191c00e45858b0a00722c4c70300390e2e1c5801c8aef1c6400e456b8e2200722b3c7150039157e2f4801c8aaf1b6400e45478dae007229fc6b7003914ee35c801c8a6b13a44a944e18d9e00720c1c5cd03050fce27083f2857f1ac415f416f8d5a05ba1cdc5dd0735149602687248a3737d44c0440989ee1022286c56f101d141e26c865e89271acc24941bd886606f2236c6d508d90db61b68dde89ff1a34549419983de0662148c6af05210626005818889fb1abc48444e589c6234a0d9c1f70365043e19f810e89a70f043d443d986e20f62120c4f90481051e1ba8146850b19e414244bd89ca296225dc49915f104f636e813c811707dc045448f85e2151a129c2eb04a511be16584d288d7002c67642618af609820d2c2e50349005e1908016887303ec68544358bce15aa218c6bf15ed00ce2728032885b04b4191859e884714ec00e41258d7e049429f84c8883f23fc44a84950d7e2fa2161c5190a26176a141c513177d048619a82e3024239620d1c4330861021604d82c3010a068c143403b80760a0a20bc6db003908860b28167004e31bc6518d210441090e16585e5028104f6138813c82b70794121815a87e7019c6558139019e1d1a1f0c443088a16421dec50700390e26289841107be120c2f589b71452146419243238c32189c2ed430989d212542e087b307e6)))) (q (q (q (ReplayFast.packedGroup 6 0x3682131c71f0e25096621e84330a42186c36886e110da00342b586ec8317157c2c2838308fa062a129c3670457105c16241e98bd60f7c23240dd9096233406e8067020a07a4440842904920b940d4815a820b019c08081050212091c1cd8b1d0e6103760848903092a03fc466880911c20ec458f40619096176463d80610636042407f88cd0616086c28d8789120604c41f88a8911c1004617282eb10d6037434a870d0ad60d9c00840dd9c6203720eac2f305e21fa206ec881165a0bac435836701ba0d8c5e283610fb61a5434781a7074a0ef42f485ef0c7616a42c2853d005202a4055874a81bb3a6c440401f8b0a17a2008c6e105e20bcc3f486990022003428b842c80230bc417987e9003e0c1416d80dd14f221e45da831101fe21bc34a86990c8e147c28b88b700221aec2e68271052d06362af85cd0a8e09642de418b8b0a15dc2f44185870211ec1dd41218a760e040904113836e0d52067c22b148902566648de8806b13ac4bd400d801a22040068035047e21f443982f509be1f6c43781af17de0bd426f86a1072e147c28b89d50aa6156415484730bea14745aa874f0ade323c1d1403585ea003401a809510fa21bc0da84e307f60e5c067851f0a2e15641f782a917de172c2b785f50f26162c28680e18886134a067c1b509ae21e201ac00d035e376436a84b3092a02fc01a82eb049e1afc08f853512de268c487835b031a143a05fc495188e0fbc3d984350bce279418b827a806b21ac1b38495188e12cc1cb81af0daa147c1d186d30562145c24782a9087612d407881e518620f440c5400d819e1b540708113006a147c17286a1072e0bd40d78517091e0aa407e85f50a3a0c040f181e5001a182c41c8a1b0ab20a7c3c9400d89a2003405f849519b6210c26c883c806b033c36a8253072e033c2a886d50a3e075407081a51a9608f417281130d4203f421d830119b2145c0f284d105ea00640d785f50972115c0c6829f0ab2154c28e818508e214ac2ef866d0c76181c01a8dfd0df2107c3c98a4a83ab0b9436a8cc706aa121c13888b90551044e07080cf06c20d9c08982e7111620d436a82e5198e0d540cc830103aa081c28f827104c50b9e1b086d5056a0d84171830105c61b541aa81d5198e081c164851f04c710ec45c8018833303e41e6809482270d8406786d5058903860708373019e03840bd82f50d42098c2b785cb009a044c1a28095036a0b9c1d18c8f03c6044c1a2809509c608f407e82f7033234cc0d082ac85cf044c1a28095072e0d841ee82e5056a1332162c2b503c5098e17a8263112a0d9c1cb8095036a0e8c15881fb0a3e12d4157c51705510ab60da83a309221d2a131c3450225096e1738e34822733244ba80fd1b9610ea070c0cf05ea033c0898095036a135c36a811301c20b941cb851f0a2e0aa41fb81a50ffa0ae20abc4e90a0a0fba070c0e102260fec169825b05ca055a12dc09509c606d41cb884304b62e740f28a1b1386111c012877b0f421564747847884b703f4129c517091d055e1cb84e9092a05640738495012a06d4271839705721afc55340e18226025417a80e104a623fc274849503921b5447f8495012a0e5c172825b187e0ac415c8bb90d7e10fc0fe846d13460f3c45d81570a9235a212dc36106ce0d544d1841e84a7044c131809481c3138c0da85c1061223fc07180e11129044e27b80f90a2e0e6412a85fb05320bd421d851f18620ba41e8830103ca006422b811301c6062e00c83970a3a270c47f8119022a116c6a68549055a14d2089c6351129033e48882ff058a212c15788e1019e062c07c82551132038c08989028317044c48180f90a2613dc1cb82e5138e30640d2825503ca347401088990a32061c08a845b07a20d9c5108d4d0b22081430782ac822703e424a8c3107a2306405a84351a39033e15788e105fe0b144258911072e20b406784110226240c24a809105ca062c15c843f024a268c1ad8a3d02b32e7412d84b0822720b426e88e11096033c0898159034e0e8a0acc82d10960e5c0c5862f034a10440d382b105c6056c46a860f03fa03f428984b107a229a44e1825282272384425882d019e120c26e841106c20d9c44c818b02b20e740894159896605620c5c51919510566171839706ae062c0ac81e5173a0ad624380fc82b309141088a9f0ade08e447b411386ce2264171836b06d20d8440482b50aa20b24391846302b61e1c3c28113088232a45df81590661044e01285910b1e17e430b40cf89c606d41f9896b12060d9c1b581b509c6238446686a1061215bc1ff8b9b18f60ad40678bc702250ffe1b586a11b8614921f9c1b509c623844668809187e25ac48184e9092a0c240e483b117aa22640ad86bf18ba0ede27184e910420c22157c2c510960e5c1fd82af105a00cc1e683b7036a0ffc5c48c3f05660a645ce80bf1a3a13ec17484b305720c141f9852f0aa50ffe1fd82af105a00cc162884b00ce0edc0da8139196a033c1e6836906d60d9c2a881a5150a33640f284fb1ba212cc15a8746876f0b1442582af105a0edc1e6c0e7034e12f21dbc2c510960abc416839705ca0ae40d2855107f62e7466c81e51a3a3744158851309e6157428c8191003219cc2ef8252855f0fec07c83b70996003415785b515090ede07c83b706722264071890309d612542a88cd8876f) (ReplayFast.packedGroup 6 0x8f4439874b077a0c7c0318a8b10f103d619b83a91ad501be03b806f00ae205420b81e301fa03be289848e80df01dc02b80ef00de00f2077c4cb00ae0d1407c8a491c26054408e84750ac6156c2a385c5130617da037c057005a03bc1de804f01ea029403780b10b0903d6470890308320ef407a838d071e02a4244831081eb0ef42f1853d0a820c42077c3bd00ee0d74016805710de050c43981871a4215bc05880a510f2396c6518c6f09fa087c486405185860b3402840b589b605ec12983eb18ed021604287e88123070443f407d80fa173a027c2cb009e173a03bc14b00ae21b40fd807710320ef418f80b5110a02440a188a0816b10e4662853b187603cc41d409187f6229c0fd84170aa2078c6c3883b01ce121c31683610c9901de4388057877a015c41b8077102200444198125057101de02b82d1005a015c41b83bd09960d7403b80ef106501de20b84cb0b96175c2af822f0a3a20f41498a6901ea01dc11a4057877a015c048802d016a07b4171812483db18bc05a41258a76105c1c58099034a16142438124816b049c2ec834f016a0ef418f8e8710d614ec1c582eb01320cac31d8b7b0b0902d61ae82a31a42382c6378ca3102a21bc3ed86b506c62cb2048c02d012203e42658299096204741e880b505ca157c10240918122049e17a88808123015c0168091099609ba077c0f904d9024602b83bd005a049c43580910132161411c80ef0b4e00b428c851303da10646ad412786ba328c70582ff0fb6105c09382b3030e00a469482a383360d943e34187882e08bc28e82fa824f382c1d2839f03360d841b185e91a5200a42af411d8a32061a037c31709de0bf429f806b0d26155c26482a3024e04740374311809e060202bc3bd00ae0c4418fc5190c9e0c5e2a385a700d50c4602b88a71032146428985810a8e169c16985f70a8a178c2af888506c23922169c5a70a7a18620c6c38b090d015e1de802d10da015c07c8519030e064412a85a7031a120c07a8614831b221445388a107ea37241fb818c80af144c04880a5110a1464192854700ae01aa07ac0a301e90b4617a884a857f0ca44164099882e0262149c417071a1832148c33d048315dc0dc42078aee17041ca844f031505e610085a2828701f4028411f867a283a07ac53d048103be24184f90a76105c1c580990bde16a42d3853d084629a40bc4091823e191a039c53b05d60e2c168832b01fe084414840578c7600a42e6402d805a21f2029c37b0bdd00b6016891105261204455402d805a20a402980f501de1f2414982751155014e01688290526015c455402d852622ac103833506822254423807300020a4c4558207066a01cc1a0802d05a6211c0298d4a80e70a4c4558207068200b41698335112a211c0398d4b09ea120c048844b11fe1374084830d0822050c249402d852622ac1038335112a1a9c188802d06c2380431d82bf074e0eac1e2829686230a4c455837b00590afe016829311560dec14988ab040e0cd444a86a70d8a00b41b086fb0a46038c47f8341108e200418b84e9057e1eca016c2931156081c19a88950682211c1888001063e06a4016431f840e0a4c4558335112a0c441a088470002200418bc31711b90c6e398824d04910c5e18b80e714b50c5e0d084e30d4e0b9418081e51d1e3744126c36d0ed5072e339866f049a1702016c3fb01c623fc27182930d4e231440084e9061217ec014821b005a0b946a481e502b6361c5d587c903961d82188c2931156095c1038335112a0d0442384f50772065c18b831111fe042409c813500ce039c46e8a8508960794016802886230c5c14988ab032e081c1a0884706222374033813901fe139c24a855b13f50c4614988ab09ea0d0442383350622225218bc293115613d41038341108e0cd444a803309ba23fc188c07d05ad0bfe31d80290b090bde172811285e7105c2f185e90a7e063a16bc48309da02442b48029137a29ca103c945040e07d416b41258d3a17a42d383f880f3049403c42d18a760e2c196429385260d7416881fb18320dcc4148895034e0e84129c36104a50b461498397118a200442382d1112a0d7417285510572160c3e481151556382c20b811301520b9c28983bd09120c7c2d3861485cf0d7463781af185a22d437586e706c20d8c36383310d6a054c22442d1834a1ec441482931d360d741718b2d06c21b9c36186c5078e0d5429d88a9077a105c2c2855f0a3a08bc2f48d81071e0b42089c417071a044a149c911001a06220f9c5cd027906262b587ca801318ec17a88810d8a1a844aa818905ce13d4004866105e5062643c863b09a210442658815020e17cc18c410790e60bd444086c50d421f6c43785d107d61c74299853118960c1c2d685b31c02042443e857505260d8443581891066019c0838641088607cc35a80b917250bce17a88810c761224179836107061a8470042f389ea0ee2178c1d305cf224c324831885b7125c5a442c588fe2b8a11fc8730b9208fc2e885850abe0f6423e85e8852f01f4337427b8a6614c42338404841f09f44364169911e083a05bc4710a9e345204bc88f092a25dc26485230dee34b405b80970f4a1f141fd80b102d1096621e84330a42098c21e84330a42186c2fa87db10de21b40d782590af615cc43984df19d615642a984730e2615ac5f78b5f0e9e)) (q (ReplayFast.packedGroup 6 0x21cc06880b1002621e408483eb020e039625f86f518ed004e00e84f509ce09cc4d8801315ae2c82068c5190a260342070c2f5003a0034040884b05ea025409340d58c76380205dc4811131010615381728063266440584f10176010401840ab81f2292470940639096145c03140778b9615bc026821b01ca0ec2031c2630a3e2dfa02dc3d11395013e24a84e9076e07240f28114806b00b42ec80f9003a038c453849509d6179c13c84b0803f007401680e3114e00d44e1401d805a013c00e807700b6018c07084e30bb233540d485530a46373c61180010106039c14c8ba10aee105c1bd82e5150a007c0bc85ef0bc6079429f863b07c2163c448830707fa248c269408389c6176466a81a90aa6308c52d8b53026a2ff4055861308f21e8439f875d010603540b140e180c604b400e805b00ee1b84027806986be010e1a0804280c7007402d804f0fee0dec20b8331072e15dc12b801f02420bcc1da863b00d1016e03b801d009e0384096814900b6317c29184170aee000420e886a80b720cc00e8577009e03840968149005a016c4398c5f0a46105c1bd85ef0bc614fc07a405b803a15dc100804f01c206a409681490be2018c2ac8471082e0dec24385a10ce2317c1da840f059a16a4291833b169217bc11d805b118d038600e80e104822052070c81501c2007419e811310d503c607880f70fd1044e1bd8417047a15dc12b82ff094217a4347811281c300740708131102208042bb837b076904c6120801c81c300741258814815b16a43354077803a013c01680ad0312038409884e300ee054c44c853b07020b8c19680ff03522e0409a415380ee06a44ba815101ce38fa03bc4e30bb208f4404833511321a9c0d48c2302a2039c074829900c2037409c841706f601dc1728a8500ce05e413381e50b1e1634223872704260b740e8415189c6176411e8b5301ba04d2098c01d015a06240af40e1815a062400e80cf909602561a08095008d02b6440801d00df159c270870c80c7161412b8206806301ec2f08151192a00c4067401d83120072011c0630d69007600e804f005a008c05680e1110201bc44084e303f620240da8011047a1a9c12983a3082e05ec0d28a8502f2172c0738c8f09ca0ab2070c02301c202b600e80ad105a291c44040ad8046007402780ad0059034628e8b48815b08f44d386110c2603440568df9102d034609889a70c26184411e80ad007a07ec07c84b7086e222a056c35d035e0e9445a828f185a31bc15b80b9015a15642aa816b02ce135406881550ebe14da098c23d134e184430984df035e0d7453388b50aa633ac637828f01db05fc15b4023803a013c01688af01da21b40fd80230b92172c2af8585122e105c1728946804707ec4ce84e3113a06a462f8cd51b9e15446c38a8506e620ec07388850a7207f409d86a70c1e04c454c8023015504c601784770802060a08ac25b19720c02076c23d103221b40fd89890c61009e4f78a608043145c010401f8abe007a010c51f04b22d2200ec189009e008400e88371d36212a00ec027004222bc4408011025a03b444080110039037e0338b730459007629d804f082e15440d2838b0c8a1a741ab8487079e0fe406f8d87066607941088579045a00744708131031d03b615c88ae804f008401380e19d36013a055c6090ab2373c0708c64804f0084096804f09c621b462f8523082e0b940d28e6d069a14ec00e838b0c8a1a7424383f90b0900860278021004e212c40880ed01f2095441a82e50602105c41c87d305ee37ec08a80a901560b9a076c833004f0084013882d110203e412a802d0bb2013c07c88cd113206bc20b82e5034a30640ce82f702f2079406681150152163c05583d1096230c426884eb11c2154c2ac890307aa14b4201897e804f0084027802d004e206c3e78176804f06143d88185004218bc0c2802105ca105c016804f0aa2160c089819d019a04540d7835d015202ac45a83610662054c45c816502ce116c013844101da020c3a08752833b160c60c855105ca105c07c817510ae287430e84eb0abe37243e641858042013c016886f0fb605de0d7835d116a31bc6e783a518d2348415986b502ee0882010c8af103200840a5c86d05c60ce47364021809e20dc01685d9113a1f8c44286a710da03e460c841705ca069417b8dcf05361fcc69a80cd022a02a405581790b1a163c0a5861307a206740108c3109d6228445383d5159a1cc435a8427048a0a2c2b841798ada15bc2af869c8297176444e87e310da03e469a8dcf034a30642c6858f0c260f440108c3109a213ac45085530ab2229c2018c45042e091a0a1c0b30491047623d817881eb106443c404f809e11ec07a811d0bc616a4113411d88f614f44de855b0771015e29d8381067a070c02b411b8b4e12a2048c1c308f60e141c1848901220bf40ee40f586f6013a03bc4171b45015e0c289bd0a7a046c58d841c80a70dec17b823680a3105c029404f85ea01dc02b804f00a22204037c0f511310146027807700de00b402b811d00a1049629d81b1198904760d3835d07420d841154051825a21ac1de831f00a221e443984190131013e03b806f023a015c09283bd009d0496096888111c20ef418f80b51205047603b806f00ae047416583bd00f90476019835d034e2cb45e283a506c6094c0d38ba5025a) (ReplayFast.packedGroup 6 0x1f3c071825703fa154441287d1019a012c40f84df111e0f9c2938405084e1d6c3c5802707e21e043a2805f080d012e00381570039004e0168007003a1a8455585d90d8a06a42718083184615645d28bef111e03a43c081e70096004a023c007003a1b1401680470352138c049855915ce11cc3088ba518be017402a40479022205402381f10b85024e003801d0d8a1a8401681a909c6156457384450c222e9462f84d70126148c10680aa818b20dc3178832815721e43d988728127001c00e8169107a001c00e85230a561ecc421407b81ae034c09a405b868625d414d4055906a08344354031906621e40188872804f084c16e81108027001c00e8639193a149c57f8796801318ec0c04007803a009c009800900aa134427384cb0822118400387e3114e228403385130a32024c2c0805b0a39001e00e86a1005a1b841ae81a7165a2f7c5f58d21194631bc5d2836706d61fe43a784630206001c170891c80b7019c01685d9003a15bc27e8d7b0c8218f410a83d50e8a0f4c39a853101b1015600e802700120154289851904fa21b45a380f900120a643f9851d00b612c202ac01d004e00b40048013047a118402a807b05c6144c28c827d168e147436e84b9034a056406d8642814718fc700407b80260024013801d08c208f402a827d0035015600e802d10da21bc3ed86e4804f0024013401b869a18aa004c01b0996008c009801d00f60154435825709ea146424181910cde0b5c004407b857a006a02ac013005a006c265802310d621cc12b851903220c64138851d04fe07941be402381f20d0c4cf81750605006e009802d0bb2015400d8411004617ec03d82990732144c0ec84b10a3229a430783d10792028c1748dbe81470074350808188b604f41b080d480f7004c07980c5082217ec12b84f50906144c0c8891b0cde07f42e0863b0052215a011c0130036104403d802306ea0b2411b83c70a2609da011c375046e028c0db8a3d06a5006e00d80c509ea095c009823d06ea08dc0158023036e177c20682f08037006c40b82570102144c28c851d1b050206009823d0052177c31d81d28037004c00e823d0036095c27a84a908120b041dc89b10a3a12242ef8672803702040198013005a176400e80550d8a0e5c11e801b09ce12ac279855d1556373c37182e50c1e184c18081e5015605845d280c71166236412b86730bbe032a063c6a100ce3744116813905620c2c700863b052d02ae019802d0bb200743508b4d16e2357c12680ab1ba2290c45980ca8157236445e80aa8037020400983970a261464172801b0b560c0200dc03301ce03ec0798b4d16e2357c063801b0dba123a063c3bf0f6e02ae01685d9003a1a841268bc700ce293c080831a8103004c03dc23d007901e640a8ba1066a0d642e1407186260c3416f829480ab004c093807105ea226402a825709ea120c0c881ca80ab0afc09380330026071c0338071034a0b942a882f51012233444c807901ce03a4075830119b207942738dd1045a240c146821302121cbc02a813880f3095c03882f5113223342a8801d006600b400980670bb22d3409b810503ca361c20481fd103901c65d08335175e03cc1d984691a3900f61a581c4804f007400680808047192c11980f68027004c00e80e1004609f441b402381c2004c00e84f504e6144c28c8b7f136206f2009c01d005a0b2c35080230996004c2f8807b018e24dc1f483d107b6009c28e85130649009e2b785cb13860794528825e8027038407280230996004c16580270bca21b40fd898901560992013c013004e008c26580b1007a266443684bb01f202ac095403d8026008c265886d13122cc431380ab19e2156c42440278046132c165833f007a17c403d81171942009c49b403d8046367c182801301c200f412784b307ea0cfc26588a1089a043c144822900e2179432585ba80e3007401684d90bae1f8c44e84cb0d421b141f5850709fe09ec4bc86fe8047038400e801308c2008c24185f100e201e406880e584fa0072068c0d10a7221b40fd810a81a3229c44284dd0212104411c841b10da016467b81e280f300743628963092a1044165886d03f607246c3883b032207f2038c01d01c209f40708013004601e418285f10822120c165889d114e01c412e886c80e3007435086c5005a15bc2e5823908260f444e1858b0c1e1844309866d0c7638042d786f7039a14c403881da80f3104424a80f503f601e2011c01301c20b2c17a802301de034408a810681a30074230802d0ade039406881fb06ba15446c38a1504121752077c0ef01ea04560bd811481df139c00e86c5016203d40fd8b210d1215446c386e706ba03bc41d411583f614e4085c5511b0e20ea083c5e507ea0074230887910da21ac1b3845481cb00cc35088a1114e22141f584fd02120392011c01301c20bd4011825d01e9008e00e846100460dcc068c879005a00742b7803310da21bc43983eb09fa18f40684023803a1a8405886c509ce1afc4bb8d5901fe148c38e8a9b1a5a18f41b9801d08c200cc350802d10da21bc439836b0b9615bc02681a71c62348409c8c6f004503de1c381de81eb083c00e40d1834e007401685cb0d4215bc0268e310f8e348463783a50e9e02e4712407d81fa20ea009c2bb09ea0b2c070807d01c2042c40a88ed021621ac019801d0d42))) (q (q (ReplayFast.packedGroup 6 0x4e00980191102083c00e80028033004c0248018803b171c1b8800305d6105c053818d003e1a7200cc9af1066171c00180a1029220541b883d7064205f443987e103ca019c2ee83d1045a101c1088ba6802700c400180130032008c04f800308c20072009c0190046004c001801d8abe0dc400e40138032008c001814f0026170a00ec00305ca053c0d2869d0b86358436f808e8033008c40a8019041e00741de8186803b012c01a80030abe0dc405083210b0a05f40d180af0b6d006600c80350039013e2ab85471691012e001855f170e198c27b83770b4a07dc2ab80f1064d00d625180028033000c5da886b006a132c00c804b0d3628940ea4019800607dc10587e90a2614642d280810031012e289800306e216942ce80651a7e000c1b8859f036604f46b084250afe1a7201ac00306e2038c43c849509d628940ea8a910dbe358404780f10961008e011803180061444440402d800612741cc881d04c2023416782828047001c0118003025a00b411e834d03ad00b6001831d025a15446c380c502f614e441d4023800604b41b8886d0022083c2af84170d3a126424b842d06461fa40f984850b01001e0038023004f14440014025829e000a011c86b047a0074011800309ea02841908257011219aa011c00306e202840d180e30642147443c859f03662d242f3849e803f169424c859f0fd1007600183710142068c2af85850aee062c23e85b70b2a17dc04e82d9072a2cac1fa85430b35004e4e781b2801b075c001400780060c841a88511106500162c38003801a004c44e800310de0cd45d0897501f60d641df4003801a004c44e8007003a221c07188bd0006206c275802310dd000e0068013110e21bc00e8007005a003400980e3117a227435080031166012c03b820d1071000e0068013000e138c44e842b08420f0400280030fce0f0c01685d7080e1dfc03381e5155e20e2006c01d04fa0032009c0250026052c00f4025803e004c0128529009d009617c87db005a0cf4003801d0d421b14024831510f2135429587ff15ce18443098168803f004c003801d004a21b444280f901c6229c0138031006a1fcc00f403181f2125427584b108a6001c290850905ca274414d402790da291c41b40258902004c003801d005a017401284d109be1354011887310f21f6c43580310bb22b9c3088613004e2d6c587821b184e0fb431f8d190f220dbc23381ad0aaa02e40a140318046095c43c849510e600b41258031106629bc0f281ef138603c44bc402580260174003801d0d8a1a840168025047a2b9c6e7888f0c1e184c02d87db10d6015412b8b5b161e18fc03083fb00be177c0d680b708bd0186003801d0d42309c0b4405b81f2016a02ec133110101560168007003a2b9c30986c50d42223c6e785d910d6038c43c849509d6179c04b80ff004e21cc1f385230a4e131420284c107d22a240b88721042e0c32013c007017e0072012c0130496009c4358881004a00b4003801d15ce184c36286a10496009c0b78dcf01c621e441987db00aa017402f8197035a04341b0829f1c0218fc35a405f805a001c00e8ae70c261a846e78bef0aa61564260847716be1c84051405d805a15bc3ed8007003a1a844398169028a309c528405589d61f6c003801d0d42090c29c85e70fd2046404b402784ea159452389750f81009601685d70b96001c00e816d0061004e012802710da001c00e846109c606a40168013115e0dcc41b8bef0bb2308c171805f00aa0fec52d80670162039c09c8299173a056407f81e509f61afc267851701be06542a44055805a15bc457800709c606a402e806100aa2e442c54061805a2534319405f802622bc00e800706e620dc17184610b8e017c52d80e7053223ec591405f803a001c27181a911420c2447888a680270074230801306e620da013c481004a01e4012804f0026009a027c881066a385c5d74013805a007400384e319aa2b9c6e784450025009e00e80070352164c440883306762b9c26b81470c1e21e41758375044a03042188084804b009c4368025047a006a012c01d004e1184012886d106e07ec030802d0b9615bc436883703f60074003888501c6229c4ce805f0da6286c286858b04fe099c2df804f11420f4c03186cb0bf9018e01685cb0ade001c27181a9003a2fbc07186a1084e142c3b2807b03d6073c0e686870b5e1bcc187404f83f600b400384e3035217c45bb804e80c30074003888501c6229c0c98007133a1b4c2f2828704fe018422880bc80c32a1c591405f8dc2015402ec5f51645015600384e3035200745f787930ab10136630822d05ca056a023c20d00c5009e2408025800e0074350802d004a202441688af113222040d484e3012a212c0d085d91846054407380e900c21cc406e8070804b001c00e802d0d8a009c3f18461110a06a427180e30ab22b9c45384450c22004c0128c5f009601744504027800e0074016802715ce183c3088613008e004c40b881501c6095c0d281fd05ca20942e1830103ca270c1be83d11866207a023c055004a20441068814804b00b42e5801d0d4215bc003804d0d8a06a427185590aa62fbc02e84050ed2109c3c38007035200b42b7801d184e1e5c01285b10166163c0e6813b01d607aa013c007003a1b14350802d008e1764573860f0c22184c0098817102a) (ReplayFast.packedGroup 6 0xb941bd841705e60d5a004c0050012003e0298000801b033c0004005800a003400084810265003600280bb000a003c27a800c801f003c001804b14d6000410d801300ba0056001882d03520132009c04b09022382007c047000100360018001003e02fc12b827f054a018c0db8271054205cc43a4005800a0004006801f000202fc0318014800b00e40028001001e004c40b8007800e296a009c0030d521b1400084df111e2b9c307804b002600a40178257004a07f42e1402f800618f431f81a9174a00dc0178bef0d69003e00780398fee0002007c0010dc201a2004c0010dc2010c0018001017e007c12b8359015634d413f828705d216fc01c80710f810016025800101aa007c2a880d90f6d000600080050012003c23d8056804701bc44c400f80020024002800f070a26f42658090801f012c23d803b001e095c08d801f0bc619bc211853d091211fc5b380230151003e001821b005218ec2f1842305fa14f400f8181091211fc054803d001e356c011c0230a8e06aa01ec15d1872008c0d5403b807611ec289851916fe169c16985e280770d1c08e400f8006174435183eb09b20eb4142830f1cb60d84340832f0bc500260008005001214ec1c0847b001d00260008005001208f41a5847b037d00ae0018873102a21ac10d8c7905fe318443c806b05620b140274027800602c40528934801f0a4c11b400b803e11ec00e808f002e031c2448383014214f42f7869100910026001804b10e620cc0a485d10002002a002c001024e003c002800100110056001825709ea1a8c01582a106c212245398e008013000c36281c30d46095c0048027023d0026001801f09ea21ac01582a106f20024014400f801e000400a4027803e13d41b0837f13e21be4004c4890011005612b801f06ea08dc14e81b70075004e013881a801f001411e8001007900160008005001e070c25984cb0025003e000804b000a12cc49a8003009621cc41985d10017000c12b801f09ea0074041808f018e19ac06983d108e21224205805900c2097c19d85bf055608ec140800f010d00160008879000620cc17a801d009602c400f8017131e18ec44086c50e3a148c0f04001800200140374001800a00041488005000215dc4358113049606e2000c04b000a29ac000853b102a15dc62f852300a100060258a6b000a220440a886b19aa15dc000801f08e200544194005800a002c001804b067a02c464f800310e61ffc43c400b801600140258873102a20cc03388150292000c02580b118be06a404b85230272125435f8ad4806300c405980488017012c002800b0676007416a846b0006031c0418061003e035c02a807f02e63642002c481000a01044408833018612542758ae700f6183c0ea80d901e21fa425889d104b2016c2848b48808300140258a6b000621bc3ed883310d621cc40a802919aa317c31f8dc0800b220400282d500820d1c0a08ae70c1e031c05b828700c201d4043404180060b54002804b027e205466a8471003e031c336827f01ae010202ec6d30196035404680e08097006402f805d0095022e28b806480971b4c28f804b0a2e026a031c893075e188a02fc05f01b500fe27b803e80bf017c1fd806300be028c00c84f704d60bac522808b078e03c445f40a38146017c06280190186105c1bd848701e230c424b8425014e02f2051c05f09e200fe00c805d007d018e1a1899f06b2159430e405f81be017c48f8063102a025e62f88790a4614ac20b85770839018e02e891f102a000c00c81a919aa21e44358471021224c40dd405f80be220406880fb01e62074070809680bf017c27484950392034407980e100c6170c04bc1f5012d018e06880f301ce13a424a81c9003206a4271855908e22a9c09d853f00b22b9c20a80bf0c1e02141e5405f81a2039c2748495102a052402f81a9003e2a9c3458062814326f405680a881371a2c032c6910d32008c720401389ea0a8404d802a800f039c01240038026019400986d30142000c00380130a3e145c28e82a88137026c27a848905b2077204ac0f90049009e1e083c3116600cc0134065812a032c36a80a300ca0bb411880b303f20b6c56d40a3812a1b4c05e80cb0b8e10943f482ef0145000e2b5800281971b4c05e80cb01aa0f242578398804f17745ed4013804e004a03ec199173901de07d807c806b01dc2c0840f0069038e2a8802500fb03cc03e40c985c60cd405540038192000a070cab50005037e0f4800281bb0e4400140db8712000a06cc1b30005005600a800281af187c001408d811a000a06ac49d000500fe01f800281a718a400140d184d2000a066c2510005032e0a680028117022c00140c783fe000a062c12f0005030624d8002817f0c740014017802e000a05ec59f000502de2568002816707dc00140af843a000a055c45d0005029e2d28002814704a400140a1970e000a002c0050445027e1018002812f1f94001409586e2000a049c5010005023e2378002811335e400140859792000a041c4c700050206261800280f728940014079894a000a03bcd3f000501c66aa800280cb12140014063940e000a030c3930005017e002898c80bb17ac001405b87c6000a02ac3e50005012e2cb80028093166400140358b3a000a018c57d0005008e2bd8002803f0c84001401d8bda000a00cc3df0005)) (q (ReplayFast.packedGroup 5 0x269c2ac855318d21b9c63782b302fe1114363886f0fb61ad2005c00906ba06bc63786e7116a0e942ac86c701720a3c4d38553088a03b2003c007001600440068013004d0036001800d0022005415f83291c5e1f3c003800b002602c440f80a50ba2209400788111c1600640cd80030dce19ec36384fd1cb608646944019802a004400683291c5e00641d0400f8006001c009881f001602c4052882507d60ef400740158006004400580070026017400d80b1014a0074163800b0716005200ec003000e017400880130036238400580b1014a240c05f800d024a02d444c401b801a2cb400cc361002b001c006800b082e0ad40124011802200340d7800700ba20b471786eb074a183c158819f004900460068e9b0022001c02e801511c2030407e83cd013e212a00ac0df000f005409388150002000c0068149165a0d8400a800b01b60ef411f8873063e21e40038833069e01cc0154015802a220400686d5102a004436980211066145c0638083002e01e40444015801a3a6c40a400f810601140474007800600042e8800f0692001a009c001017e00642898411019a02bc03b8c15006900360018001001a20dc00f88190016004c1de80db063e00cc45088a718f2221400a80bf004500560018001103220dc63c88850ba6002c1a78072802700340008819035220dc00a8008801b000404180c7003a007c02a8031107600046c3886c8017002c00682f501b6006c0098029038e0b440cc802c8053000400d84610016007c0d3835d074a0ac401481fd00ed00a600880c08037004c00580bf003e006c011c2e30182000403b84af0109006e000801a80270004005809f01c50036000800b0026008c00680bf01be0174470807d10950036000805d0019008e00080130016017445740138002118474d800108c2002c00988370352005605f80df114218845ce401380021b84006c54d0019002e0098881002a20cc000800b05e90056004801d01b9004e13e8008801f000c00e80db10e61744058801f0106005c06382cb00620f4402a8049079215b409188790c82332c72d400d8006007400f808f0106031c165808100b6035c335848b013a05ca005c51f04b20aba004c00110d9001e001808300c20f4402c8640800b146400e801f002e031c024851300c9000600080c9007200140038023001a0bd4001804b00120014003800d016202942dc4009800a003423d80090daa1c4c69b851500162dfa006c003000e0014006821b00de012c5358001002a2382006c00500de002600680078026205c0048007000a003a003c0010096001c4454013800a003c0018009005218ec00280010aee) (ReplayFast.packedGroup 2 0x3809500020bd40048e310006000428c80050a2600243ed8127169209f42fa83bd0b4e382c504806d013221aa002c833000a0006003809500022204010800b1066005c041809300b6022a005c8810003000404a80068003001c000803f027d0006000800b10da06bc1ae8a670f8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470950 : (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) p2470950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  intro h14 h22 h26 h28 h58 h60 h64 h93 h94 h106 h110 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u78 := (R u14 Z652 14)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3927,(R u1 Z5 1),(R u1 Z5 1)⟩,Z904,Z1825,(R u101 Z2732 101)⟩,⟨⟨Z190,(R Z4032 u26 26),Z190,Z190⟩,Z1125,(R u120 Z2053 120),(R u57 Z2926 57)⟩,⟨⟨Z496,Z4142,Z496,Z496⟩,(R (R Z1339 u94 94) u122 122),(R (R Z2299 u46 46) u173 173),Z3247⟩,⟨(R Z728 u143 143),Z1586,(R u121 Z2529 121),Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3949,(R u1 Z37 1),(R u1 Z37 1)⟩,Z938,(R u37 Z1874 37),Z2786⟩,⟨⟨(R u71 Z327 71),Z4067,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),(R u110 (R u106 Z2144 106) 110),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z531,Z1378,(R u110 (R Z2379 u78 78) 110),Z3306⟩,⟨Z765,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3989,(R u65 Z70 65),(R u65 Z70 65)⟩,Z977,Z1905,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z366 71),Z4089,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,Z2201,(R Z3050 u124 124)⟩,⟨Z577,Z1431,Z2418,Z3376⟩,⟨Z802,(R u37 (R u1 Z1666 1) 37),Z2643,Z3822⟩⟩,⟨⟨⟨Z158,(R Z4010 u22 22),Z158,Z158⟩,Z1020,(R u37 (R u7 Z1962 7) 37),(R u120 Z2895 120)⟩,⟨⟨(R u65 Z427 65),Z4112,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1256 u26 26) u29 29),Z2241,Z3158⟩,⟨(R u14 Z664 14),Z1553,(R u110 Z2472 110),Z3488⟩,⟨(R u65 Z856 65),(R u106 Z1753 106),Z2676,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3935,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,(R Z1843 u164 164),(R u101 Z2742 101)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4037,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1129,(R u120 Z2057 120),(R u121 Z2935 121)⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,Z1355,(R u110 (R u101 Z2311 101) 110),Z3260⟩,⟨(R u71 Z740 71),(R u93 Z1591 93),Z2560,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3954,(R u1 Z41 1),(R u1 Z41 1)⟩,Z948,(R u37 Z1880 37),(R u120 Z2792 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4072,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),(R u110 (R u106 Z2154 106) 110),(R u57 Z3010 57)⟩,⟨Z541,Z1388,Z2386,Z3318⟩,⟨(R u14 Z771 14),Z1638,Z2610,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3994,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1915 37),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z370 71),Z4093,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1220,Z2219,(R u57 Z3111 57)⟩,⟨Z594,(R Z1443 u124 124),Z2432,Z3385⟩,⟨(R Z808 u78 78),(R u101 (R u65 Z1692 65) 101),Z2647,Z3854⟩⟩,⟨⟨⟨Z163,(R Z4016 u22 22),Z163,Z163⟩,Z1050,(R u101 (R u71 Z1988 71) 101),(R u120 Z2906 120)⟩,⟨⟨(R u14 Z441 14),Z4118,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u121 Z1271 121),(R u106 Z2251 106),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R (R (R u14 Z677 14) u46 46) u142 142),Z1562,(R u110 Z2477 110),Z3496⟩,⟨Z880,Z1765,Z2683,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3940,(R u65 Z23 65),(R u65 Z23 65)⟩,Z917,Z1852,Z2758⟩,⟨⟨(R u7 Z306 7),Z4042,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨Z515,Z4156,Z515,Z515⟩,(R (R Z1364 u28 28) u155 155),(R u101 Z2322 101),(R u120 Z3292 120)⟩,⟨(R u71 Z748 71),Z1597,(R (R Z2567 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3980 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,Z958,(R u101 Z1891 101),Z2796⟩,⟨⟨(R u7 Z340 7),Z4078,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,(R (R u106 Z2167 106) u122 122),(R u57 Z3014 57)⟩,⟨Z548,Z1392,Z2394,Z3322⟩,⟨Z775,Z1650,(R Z2618 u179 179),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4000 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1001,(R u101 Z1935 101),Z2843⟩,⟨⟨(R u1 Z392 1),Z4101,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u120 Z1224 120),Z2223,(R u121 Z3136 121)⟩,⟨Z598,(R u93 Z1487 93),(R (R (R Z2456 u46 46) u64 64) u176 176),Z3413⟩,⟨(R Z833 u145 145),Z1712,(R u60 Z2655 60),Z3896⟩⟩,⟨⟨⟨Z181,(R Z4021 u26 26),Z181,Z181⟩,(R u93 Z1058 93),Z2011,(R u120 Z2910 120)⟩,⟨⟨(R u106 Z470 106),Z4122,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u121 (R u93 Z1279 93) 121),Z2258,Z3225⟩,⟨(R u7 Z713 7),(R Z1577 u29 29),(R u57 Z2493 57),Z3546⟩,⟨Z892,Z1791,(R u120 Z2692 120),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3945,(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,Z1868,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z319 71),Z4048,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1151 u151 151),(R u121 (R u106 Z2100 106) 121),(R u121 Z2943 121)⟩,⟨⟨Z523,Z4167,Z523,Z523⟩,Z1373,(R u110 (R u106 Z2366 106) 110),(R u120 Z3299 120)⟩,⟨(R u14 Z759 14),Z1608,(R Z2589 u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3985,(R u65 Z66 65),(R u65 Z66 65)⟩,Z967,(R u101 Z1898 101),Z2804⟩,⟨⟨(R u7 Z344 7),Z4083,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1206 u22 22) u56 56),(R Z2191 u171 171),(R u121 Z3038 121)⟩,⟨(R (R Z571 u28 28) u140 140),Z1423,Z2409,Z3351⟩,⟨Z790,(R Z1656 u94 94),Z2626,Z3813⟩⟩,⟨⟨⟨Z141,(R Z4005 u22 22),Z141,Z141⟩,Z1009,(R u110 (R u101 Z1939 101) 110),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z415 65),Z4106,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u120 Z1228 120),(R u60 Z2231 60),(R u121 Z3143 121)⟩,⟨(R u93 Z641 93),(R (R u93 Z1497 93) u94 94),(R (R (R Z2461 u46 46) u64 64) u176 176),Z3427⟩,⟨(R u65 Z847 65),(R Z1737 u42 42),(R u60 Z2662 60),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z186,(R Z4026 u26 26),Z186,Z186⟩,Z1103,(R Z2034 u56 56),(R u57 Z2922 57)⟩,⟨⟨(R u106 Z482 106),Z4130,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1328,Z2267,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z720 7),(R u93 Z1582 93),(R u121 Z2516 121),Z3555⟩,⟨Z899,Z1817,(R u37 Z2706 37),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3928,(R u1 Z7 1),(R u1 Z7 1)⟩,Z905,Z1831,(R u101 Z2734 101)⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R Z4033 u26 26),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1126 u94 94),(R u120 Z2054 120),(R u57 Z2927 57)⟩,⟨⟨Z497,Z4145,Z497,Z497⟩,(R (R Z1340 u94 94) u122 122),(R u110 (R u101 Z2304 101) 110),Z3257⟩,⟨(R u71 Z733 71),Z1588,(R u121 Z2532 121),Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3950,(R u1 Z38 1),(R u1 Z38 1)⟩,Z940,(R u37 Z1875 37),Z2788⟩,⟨⟨(R u71 Z330 71),Z4068,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),(R u106 Z2145 106),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z535,Z1379,Z2382,(R u120 Z3310 120)⟩,⟨Z768,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2600,Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u37 Z1906 37),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z367 71),Z4090,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 Z1215 120),Z2215,Z3105⟩,⟨Z579,Z1432,Z2420,Z3380⟩,⟨Z803,(R u37 (R u1 Z1672 1) 37),Z2644,Z3823⟩⟩,⟨⟨⟨Z159,(R Z4011 u22 22),Z159,Z159⟩,Z1021,(R u37 (R u7 Z1971 7) 37),(R u120 Z2896 120)⟩,⟨⟨(R u65 Z431 65),Z4113,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1265 121),(R u60 Z2242 60),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R (R u14 Z674 14) u46 46) u142 142),Z1558,(R u110 Z2473 110),Z3489⟩,⟨Z859,(R u106 Z1755 106),Z2677,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3936,(R u65 Z19 65),(R u65 Z19 65)⟩,Z909,(R Z1844 u164 164),(R u101 Z2745 101)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4038,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u7 Z1132 7),Z2059,(R u121 Z2936 121)⟩,⟨⟨Z509,Z4151,Z509,Z509⟩,Z1358,(R u101 Z2313 101),Z3261⟩,⟨(R u71 Z742 71),(R u93 Z1592 93),(R (R Z2562 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3955,(R u1 Z43 1),(R u1 Z43 1)⟩,Z950,(R u37 Z1882 37),(R u120 Z2793 120)⟩,⟨⟨Z334,Z4073,Z334,Z334⟩,(R u71 Z1174 71),(R u110 (R u106 Z2156 106) 110),(R u57 Z3011 57)⟩,⟨Z545,Z1389,Z2388,Z3319⟩,⟨(R u14 Z772 14),Z1639,Z2613,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3997,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1932 101),(R u120 Z2837 120)⟩,⟨⟨Z386,Z4094,Z386,Z386⟩,(R u120 Z1221 120),Z2220,(R u57 Z3116 57)⟩,⟨Z595,(R Z1444 u124 124),Z2434,Z3386⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),(R u60 Z2649 60),Z3866⟩⟩,⟨⟨⟨Z164,(R Z4017 u26 26),Z164,Z164⟩,(R u93 Z1051 93),(R u101 (R u71 Z1997 71) 101),(R u120 Z2907 120)⟩,⟨⟨(R u14 Z451 14),Z4119,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u121 (R u93 Z1274 93) 121),(R u106 Z2253 106),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R (R u14 Z678 14) u46 46) u142 142),Z1563,Z2486,Z3505⟩,⟨(R (R Z885 u22 22) u26 26),Z1773,(R u120 Z2685 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3941 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z919,Z1865,Z2770⟩,⟨⟨(R u7 Z315 7),Z4043,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1146 7),(R Z2086 u42 42),(R u121 Z2940 121)⟩,⟨⟨Z519,Z4157,Z519,Z519⟩,(R (R Z1365 u28 28) u155 155),(R u110 (R u106 Z2356 106) 110),Z3293⟩,⟨(R u71 Z749 71),Z1598,Z2570,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3981 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,Z961,(R u101 Z1892 101),Z2797⟩,⟨⟨(R u7 Z341 7),Z4079,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1187,Z2170,(R u57 Z3015 57)⟩,⟨Z551,Z1393,Z2401,Z3324⟩,⟨Z776,(R Z1653 u94 94),(R Z2619 u179 179),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4002 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1002,(R u110 (R u101 Z1936 101) 110),Z2847⟩,⟨⟨(R u1 Z396 1),Z4102,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1225,Z2228,(R u121 Z3137 121)⟩,⟨Z599,(R (R u93 Z1494 93) u94 94),(R (R (R Z2458 u46 46) u64 64) u176 176),Z3417⟩,⟨(R u65 Z840 65),Z1724,(R u60 Z2656 60),Z3899⟩⟩,⟨⟨⟨Z182,(R Z4022 u26 26),Z182,Z182⟩,(R u93 Z1064 93),Z2022,(R u120 Z2911 120)⟩,⟨⟨(R u106 Z476 106),Z4123,(R u106 Z476 106),(R u106 Z476 106)⟩,(R u121 (R u93 Z1280 93) 121),(R u106 Z2260 106),Z3226⟩,⟨(R u7 Z714 7),(R Z1579 u29 29),(R u57 Z2497 57),Z3547⟩,⟨Z894,Z1799,(R Z2697 u124 124),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3946,(R u65 Z33 65),(R u65 Z33 65)⟩,Z926,Z1869,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z320 71),Z4049,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1158 71),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨Z525,Z1374,(R u110 (R u106 Z2367 106) 110),Z3300⟩,⟨(R u14 Z761 14),Z1609,(R Z2591 u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,(R u101 Z1899 101),Z2806⟩,⟨⟨(R u71 Z362 71),Z4084,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1209,(R Z2193 u171 171),(R u121 Z3039 121)⟩,⟨(R (R Z572 u28 28) u140 140),Z1425,Z2411,Z3352⟩,⟨Z791,Z1657,Z2633,Z3816⟩⟩,⟨⟨⟨Z155,(R Z4006 u22 22),Z155,Z155⟩,Z1017,(R u110 (R u101 Z1940 101) 110),(R u120 Z2889 120)⟩,⟨⟨(R u65 Z418 65),Z4107,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1235,Z2232,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u93 Z644 93),(R (R u93 Z1498 93) u94 94),(R u110 Z2463 110),Z3430⟩,⟨(R u65 Z849 65),(R u106 Z1749 106),Z2663,(R Z3903 u26 26)⟩⟩,⟨⟨⟨Z187,(R Z4027 u26 26),Z187,Z187⟩,Z1106,(R Z2035 u56 56),(R u57 Z2923 57)⟩,⟨⟨(R u106 Z486 106),Z4131,(R u106 Z486 106),(R u106 Z486 106)⟩,(R (R Z1336 u94 94) u122 122),(R Z2274 u124 124),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z722 7),(R u93 Z1583 93),(R u121 Z2519 121),Z3599⟩,⟨Z901,Z1818,(R u37 Z2708 37),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3929,(R u1 Z16 1),(R u1 Z16 1)⟩,Z906,(R Z1839 u164 164),(R u101 Z2736 101)⟩,⟨⟨Z285,Z4035,Z285,Z285⟩,(R Z1127 u94 94),Z2055,(R u57 Z2928 57)⟩,⟨⟨Z499,Z4146,Z499,Z499⟩,Z1341,(R u110 (R u101 Z2307 101) 110),Z3258⟩,⟨(R u71 Z736 71),Z1589,Z2537,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3952,(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,(R u37 Z1876 37),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z331 71),Z4069,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1169 71),(R u110 (R u106 Z2148 106) 110),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z538,Z1384,Z2383,(R Z3313 u124 124)⟩,⟨(R u14 Z769 14),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2604,Z3696⟩⟩,⟨⟨⟨Z87,Z3992,Z87,Z87⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1908 37),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z368 71),Z4091,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1217 120),Z2217,(R u57 Z3106 57)⟩,⟨Z582,Z1434,Z2427,Z3382⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),Z2645,Z3824⟩⟩,⟨⟨⟨Z160,(R Z4012 u22 22),Z160,Z160⟩,Z1022,(R u37 (R u7 Z1973 7) 37),(R u120 Z2898 120)⟩,⟨⟨Z436,Z4116,Z436,Z436⟩,(R u121 (R u93 Z1268 93) 121),(R u60 Z2243 60),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R u14 Z675 14) u46 46) u142 142),Z1559,(R u110 Z2475 110),Z3491⟩,⟨Z864,(R u106 Z1758 106),(R u120 Z2679 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3937,(R u65 Z21 65),(R u65 Z21 65)⟩,Z910,Z1845,Z2748⟩,⟨⟨(R u7 Z304 7),Z4039,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1135 7),Z2064,(R u121 Z2937 121)⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,(R (R Z1362 u28 28) u155 155),(R u101 Z2316 101),Z3262⟩,⟨(R u71 Z745 71),(R u93 Z1594 93),(R (R Z2563 u58 58) u178 178),Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3958,(R u1 Z44 1),(R u1 Z44 1)⟩,Z952,(R u37 (R Z1888 u5 5) 37),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z337 7),Z4074,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1175 71),(R u106 Z2158 106),(R u57 Z3012 57)⟩,⟨Z546,Z1390,Z2389,Z3320⟩,⟨(R u14 Z773 14),Z1641,(R Z2615 u179 179),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3998,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z999,(R u110 (R u101 Z1933 101) 110),(R u120 Z2839 120)⟩,⟨⟨Z387,Z4099,Z387,Z387⟩,Z1222,Z2221,(R u57 Z3117 57)⟩,⟨Z596,(R Z1445 u124 124),Z2435,Z3388⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1703 65) 101),Z2650,Z3868⟩⟩,⟨⟨⟨Z178,(R Z4019 u26 26),Z178,Z178⟩,(R u93 Z1054 93),(R u101 (R u71 Z1999 71) 101),(R u120 Z2908 120)⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4120,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,(R u121 Z1276 121),Z2254,(R (R Z3206 u94 94) u122 122)⟩,⟨Z705,Z1571,Z2488,Z3506⟩,⟨(R (R Z889 u22 22) u26 26),Z1787,(R u120 Z2686 120),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3942 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,Z921,Z1866,(R (R Z2776 u22 22) u56 56)⟩,⟨⟨(R u7 Z316 7),Z4044,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1148 7),(R u121 (R u106 Z2093 106) 121),(R u121 Z2941 121)⟩,⟨⟨Z520,Z4160,Z520,Z520⟩,(R (R Z1366 u28 28) u155 155),(R u110 Z2358 110),Z3294⟩,⟨(R u71 Z751 71),Z1604,Z2583,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,Z964,(R u101 Z1895 101),Z2798⟩,⟨⟨(R u7 Z342 7),Z4080,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1199,Z2185,(R u121 Z3036 121)⟩,⟨(R (R Z569 u28 28) u140 140),Z1421,Z2406,Z3327⟩,⟨Z777,(R Z1654 u94 94),Z2624,Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4003 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1005,(R u101 Z1937 101),Z2850⟩,⟨⟨(R u1 Z398 1),Z4103,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1226 120),(R u60 Z2229 60),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R (R Z625 u5 5) u29 29),(R (R u93 Z1495 93) u94 94),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3424⟩,⟨(R u65 Z843 65),Z1728,Z2657,Z3900⟩⟩,⟨⟨⟨Z184,(R Z4023 u26 26),Z184,Z184⟩,(R u93 Z1067 93),Z2026,(R u57 Z2919 57)⟩,⟨⟨Z480,Z4128,Z480,Z480⟩,Z1316,(R u106 Z2262 106),Z3231⟩,⟨(R u7 Z716 7),(R u93 Z1580 93),(R u57 Z2499 57),Z3550⟩,⟨Z895,Z1813,Z2700,Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3947,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,Z1870,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z321 71),Z4065,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1161 71),(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨Z526,Z1376,(R u110 Z2369 110),(R u120 Z3304 120)⟩,⟨(R u14 Z762 14),Z1614,(R Z2592 u122 122),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3987,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,(R u101 Z1901 101),Z2817⟩,⟨⟨(R u71 Z364 71),Z4087,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1210,(R Z2194 u171 171),(R u121 Z3040 121)⟩,⟨Z574,Z1426,Z2414,Z3359⟩,⟨Z794,(R Z1658 u94 94),Z2641,Z3818⟩⟩,⟨⟨⟨Z156,(R Z4007 u22 22),Z156,Z156⟩,Z1018,(R u101 Z1941 101),(R u120 Z2890 120)⟩,⟨⟨(R u65 Z421 65),Z4108,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1250 57),(R u60 Z2233 60),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R (R Z647 u69 69) u78 78),(R u14 Z1516 14),(R u110 Z2464 110),Z3443⟩,⟨(R u65 Z851 65),Z1750,(R u60 Z2667 60),(R Z3904 u26 26)⟩⟩,⟨⟨⟨Z188,(R Z4028 u26 26),Z188,Z188⟩,(R Z1123 u94 94),(R u120 Z2049 120),(R u57 Z2924 57)⟩,⟨⟨(R Z487 u78 78),Z4140,(R Z487 u78 78),(R Z487 u78 78)⟩,(R (R Z1337 u94 94) u122 122),Z2276,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z723 7),Z1584,(R u121 Z2523 121),Z3609⟩,⟨Z902,Z1819,(R Z2722 u181 181),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3930,(R u1 Z17 1),(R u1 Z17 1)⟩,Z907,(R Z1842 u164 164),(R u101 Z2738 101)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4036,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R Z1128 u94 94),(R u120 Z2056 120),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z500,Z4147,Z500,Z500⟩,Z1353,(R u110 (R u101 Z2310 101) 110),Z3259⟩,⟨(R u71 Z739 71),(R u93 Z1590 93),Z2541,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3953,(R u1 Z40 1),(R u1 Z40 1)⟩,Z947,(R u37 Z1879 37),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z332 71),Z4071,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1171 71),(R u110 (R u106 Z2150 106) 110),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z540,Z1386,Z2385,Z3317⟩,⟨(R u14 Z770 14),Z1637,Z2606,Z3701⟩⟩,⟨⟨⟨Z88,Z3993,Z88,Z88⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1911 37),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z369 71),Z4092,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1219,Z2218,(R u57 Z3110 57)⟩,⟨Z593,Z1437,Z2430,Z3384⟩,⟨(R Z806 u78 78),(R u37 (R u1 Z1678 1) 37),Z2646,Z3825⟩⟩,⟨⟨⟨Z161,(R Z4015 u22 22),Z161,Z161⟩,Z1023,(R u37 (R u7 Z1974 7) 37),(R u120 Z2903 120)⟩,⟨⟨Z440,Z4117,Z440,Z440⟩,(R u121 Z1270 121),(R u106 Z2250 106),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R (R u14 Z676 14) u46 46) u142 142),Z1560,(R u110 Z2476 110),Z3495⟩,⟨Z868,Z1761,(R u120 Z2680 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3938,(R u65 Z22 65),(R u65 Z22 65)⟩,Z913,Z1849,Z2753⟩,⟨⟨(R u7 Z305 7),Z4040,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1137 7),(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨Z514,Z4153,Z514,Z514⟩,(R (R Z1363 u28 28) u155 155),(R u101 Z2317 101),Z3263⟩,⟨(R u71 Z746 71),(R u93 Z1595 93),(R (R Z2565 u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3959,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,(R u101 Z1889 101),(R u120 Z2795 120)⟩,⟨⟨(R u7 Z339 7),Z4077,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1177,(R u110 (R u106 Z2161 106) 110),(R u57 Z3013 57)⟩,⟨Z547,Z1391,Z2392,Z3321⟩,⟨(R u14 Z774 14),Z1649,(R Z2616 u179 179),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3999 u22 22) u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1000,(R u101 Z1934 101),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z389 1),Z4100,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 Z1223 120),Z2222,(R u121 Z3132 121)⟩,⟨Z597,(R Z1446 u124 124),Z2444,Z3390⟩,⟨(R u1 Z819 1),(R u101 (R u65 Z1704 65) 101),Z2651,Z3895⟩⟩,⟨⟨⟨Z179,(R Z4020 u26 26),Z179,Z179⟩,Z1056,(R u101 (R u71 Z2000 71) 101),(R u120 Z2909 120)⟩,⟨⟨Z469,Z4121,Z469,Z469⟩,(R u121 Z1277 121),Z2256,Z3211⟩,⟨(R u7 Z710 7),Z1572,(R u57 Z2490 57),Z3545⟩,⟨Z891,Z1788,Z2689,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,Z1867,(R (R Z2777 u22 22) u56 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4045,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1149 7),(R u121 (R u106 Z2096 106) 121),(R u121 Z2942 121)⟩,⟨⟨Z522,Z4161,Z522,Z522⟩,Z1372,(R u110 (R u106 Z2361 106) 110),(R u120 Z3298 120)⟩,⟨Z758,Z1606,(R Z2588 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R u65 Z65 65),(R u65 Z65 65)⟩,Z966,(R u101 Z1896 101),Z2799⟩,⟨⟨(R u7 Z343 7),Z4082,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1205 u22 22) u56 56),Z2188,(R u121 Z3037 121)⟩,⟨(R (R Z570 u28 28) u140 140),Z1422,Z2408,Z3328⟩,⟨Z778,(R Z1655 u94 94),Z2625,Z3811⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4004 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1008,(R u101 Z1938 101),Z2858⟩,⟨⟨(R u1 Z402 1),Z4104,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u120 Z1227 120),Z2230,(R u121 Z3142 121)⟩,⟨(R u93 Z637 93),(R (R u93 Z1496 93) u94 94),(R (R Z2460 u64 64) u176 176),Z3425⟩,⟨(R u65 Z845 65),(R Z1734 u42 42),(R u60 Z2661 60),(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z185,(R Z4024 u26 26),Z185,Z185⟩,(R Z1072 u69 69),Z2029,(R u57 Z2920 57)⟩,⟨⟨(R u106 Z481 106),Z4129,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1317,(R u106 Z2264 106),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z719 7),(R u93 Z1581 93),(R u57 Z2503 57),Z3551⟩,⟨Z897,Z1814,(R u37 Z2703 37),Z3920⟩⟩⟩,⟨⟨⟨⟨Z35,Z3948,Z35,Z35⟩,Z935,(R u37 Z1873 37),Z2784⟩,⟨⟨(R u71 Z322 71),Z4066,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1163 71),(R u121 Z2109 121),Z2999⟩,⟨Z529,Z1377,(R u110 (R u106 Z2372 106) 110),(R u120 Z3305 120)⟩,⟨Z764,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3988,(R u65 Z69 65),(R u65 Z69 65)⟩,Z971,(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨⟨(R u71 Z365 71),Z4088,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1212 120),(R Z2195 u171 171),(R u121 Z3041 121)⟩,⟨Z575,Z1428,Z2415,Z3373⟩,⟨Z801,Z1659,Z2642,Z3820⟩⟩,⟨⟨⟨Z157,(R Z4009 u22 22),Z157,Z157⟩,Z1019,Z1958,(R u120 Z2892 120)⟩,⟨⟨(R u65 Z424 65),Z4109,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1251 57),(R u60 Z2240 60),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u14 Z655 14),(R (R (R Z1522 u22 22) u26 26) u29 29),(R u110 Z2465 110),Z3449⟩,⟨(R u65 Z853 65),(R u106 Z1752 106),(R u120 Z2674 120),Z3905⟩⟩,⟨⟨⟨Z189,(R Z4029 u26 26),Z189,Z189⟩,(R Z1124 u94 94),(R u120 Z2051 120),(R u57 Z2925 57)⟩,⟨⟨Z493,Z4141,Z493,Z493⟩,(R Z1338 u122 122),(R u37 Z2291 37),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z725 7),Z1585,(R u121 Z2525 121),Z3610⟩,⟨Z903,Z1822,(R u101 Z2729 101),Z3926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470950 ok2470950)
