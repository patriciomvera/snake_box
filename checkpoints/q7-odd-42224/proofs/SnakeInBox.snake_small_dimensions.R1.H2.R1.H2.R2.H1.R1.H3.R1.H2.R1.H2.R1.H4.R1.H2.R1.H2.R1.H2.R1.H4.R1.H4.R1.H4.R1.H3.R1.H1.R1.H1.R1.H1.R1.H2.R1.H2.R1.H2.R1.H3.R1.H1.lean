import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2485736 : Store4 := (node (node (node (node (node (lf 286739) (lf 12550824083) (lf 7181492323) (lf 3227941)) (node (lf 1812127763) (lf 117111478853765) (lf 16175145161) (lf 3391845)) (node (lf 8117414157133615939732) (lf 8855378520966094717072) (lf 9372026984762365821102) (lf 10470227996)) (node (lf 6912598055) (lf 6376104027) (lf 139105067180221) (lf 15436734566))) (node (node (lf 78582687194285503361908741) (lf 172631513325610) (lf 59930162274341) (lf 3424567)) (node (lf 117108525670547) (lf 8486466157489704943750) (lf 9224444023324234498218) (lf 3309935)) (node (lf 14966579355) (lf 1744981) (lf 203417839222866) (lf 16912679036)) (node (lf 10994736874783114616866) (lf 53332555767837) (lf 17114800353) (lf 16644866148))) (node (node (lf 13490004101) (lf 1135012671898615964) (lf 13208364209916567371846) (lf 3227973)) (node (lf 10805780631) (lf 1925339) (lf 132507057873125) (lf 3219847)) (node (lf 123705863938201) (lf 990910679573102740) (lf 16577781975) (lf 138550008840236)) (node (lf 8707655931444491223180) (lf 139103322218653) (lf 3227907) (lf 8707655931444491223180))) (node (node (lf 1695903) (lf 1630403) (lf 62129454243913) (lf 3490133)) (node (lf 120409073885339) (lf 909391) (lf 9298240007368015970476) (lf 1245319)) (node (lf 3020202019) (lf 119311441764553) (lf 16980599003) (lf 13423370312)) (node (lf 8781505959783715651750) (lf 140202833862871) (lf 3244303) (lf 8781505959783715651750)))) (node (node (node (lf 1335429) (lf 20669825044) (lf 15772459235) (lf 3326247)) (node (lf 12013723795) (lf 125908377182341) (lf 7449976939) (lf 3359079)) (node (lf 1302559) (lf 6107603027) (lf 62129856716849) (lf 1245251)) (node (lf 15503581351) (lf 14832853203) (lf 1720444884832075870) (lf 16913129596))) (node (node (lf 13221666949) (lf 9224227824150620029098) (lf 13134568226422339960868) (lf 3359035)) (node (lf 117108525670533) (lf 8560262142083443769540) (lf 68726792478821) (lf 3441009)) (node (lf 1318945) (lf 1531274456545771540) (lf 2023603) (lf 116558702215196)) (node (lf 129205167038635) (lf 68725718556749) (lf 16980582625) (lf 138553901154406))) (node (node (lf 24740957921293) (lf 140200551866527) (lf 13208364209366475784230) (lf 3424585)) (node (lf 14563942553) (lf 6241755205) (lf 130307900350637) (lf 3441021)) (node (lf 2617548835) (lf 52232641372183) (lf 2056315) (lf 13087801408)) (node (lf 3288719403) (lf 139103053652125) (lf 3318163) (lf 3288719403))) (node (node (lf 5435957257) (lf 46734412161093) (lf 136904835916005) (lf 3424599)) (node (lf 1286173) (lf 1958095) (lf 69826572574823) (lf 1597575)) (node (lf 6778298373) (lf 136903762043081) (lf 17114816699) (lf 16107044931)) (node (lf 62126769446959) (lf 1843297) (lf 3178773) (lf 62126769446959)))) (node (node (node (lf 1335443) (lf 2539542) (lf 15772442787) (lf 3375413)) (node (lf 1946329107) (lf 8412670172895966150788) (lf 8255299691) (lf 3506535)) (node (lf 2080595991) (lf 102157552558725185994768402) (lf 13577312605488510795824) (lf 1695896)) (node (lf 1908903) (lf 1810525) (lf 17114718431) (lf 16644735060))) (node (node (lf 319495) (lf 9224227823600260169882) (lf 1044961022799544484) (lf 3350935)) (node (lf 2080563219) (lf 8560262142083443769480) (lf 62129722662957) (lf 3539313)) (node (lf 53328528777233) (lf 119311307530437) (lf 1859795) (lf 109962706092076)) (node (lf 1053937981860438178) (lf 123709890977949) (lf 16980385985) (lf 17047683198))) (node (node (lf 112711552966797) (lf 21475368992) (lf 9076870068535266394278) (lf 3244363)) (node (lf 32437673631771) (lf 14832738501) (lf 132507057823917) (lf 3359103)) (node (lf 6644097059) (lf 1540282755446259734) (lf 8389615675) (lf 117660629778496)) (node (lf 7449468967) (lf 53332690034775) (lf 3449251) (lf 7449468967))) (node (node (lf 10805715085) (lf 55531042086981) (lf 136904835915977) (lf 3375457)) (node (lf 103914654638235) (lf 53331750395921) (lf 110620845065368920025317422) (lf 14362001415)) (node (lf 125905692565667) (lf 123709622493337) (lf 68727732019293) (lf 16913031292)) (node (lf 62126769446929) (lf 12986944728738600452128) (lf 3277079) (lf 62126769446929)))) (node (node (node (lf 2483101701) (lf 2040001) (lf 59930162520101) (lf 3506485)) (node (lf 5704425477) (lf 98531217821735768159698950) (lf 15906726115) (lf 3309933)) (node (lf 10805829783) (lf 14698602707) (lf 8892402629997261095088) (lf 15302066276)) (node (lf 1400875) (lf 68725718605909) (lf 17114833137) (lf 126458870415456))) (node (node (lf 1630343) (lf 139101174472877) (lf 61029942616103) (lf 3473729)) (node (lf 118207768879251) (lf 1794253) (lf 68726792429645) (lf 3539315)) (node (lf 88521357631641) (lf 990910679573217476) (lf 16712130791) (lf 123156845821996)) (node (lf 130303739125901) (lf 123709890928845) (lf 1144050660901912768) (lf 130303739125901))) (node (node (lf 9961593105864873607174) (lf 581699) (lf 9076870067985174806694) (lf 3227987)) (node (lf 102815008792731) (lf 15906480269) (lf 139104127590573) (lf 3473791)) (node (lf 15235080355) (lf 9076770979996205891734) (lf 8255266875) (lf 131954281152576)) (node (lf 16040452267) (lf 69825498701855) (lf 3547567) (lf 16040452267))) (node (node (lf 1204243) (lf 97926681115943859833552900) (lf 16175145189) (lf 3514795)) (node (lf 121508719763613) (lf 62128917192721) (lf 140203907735783) (lf 16107233392)) (node (lf 125905692565637) (lf 123709622395033) (lf 1711436586065690716) (lf 131954818023496)) (node (lf 11879686289) (lf 1859683) (lf 3244315) (lf 11879686289))))) (node (node (node (node (lf 9518817198302440767492) (lf 102266595197074) (lf 6913024035) (lf 3211559)) (node (lf 10134659219) (lf 125907571875973) (lf 16712016073) (lf 3424613)) (node (lf 8117414157133615939724) (lf 8855446076609906966672) (lf 9372026984762097385646) (lf 11543969836)) (node (lf 10847144907794593103878) (lf 6241869851) (lf 16980484317) (lf 16107823216))) (node (node (lf 11074084997) (lf 172631513325594) (lf 13134568226422340206660) (lf 3473719)) (node (lf 86321931657349) (lf 1646665) (lf 1941613) (lf 3342703)) (node (lf 12819095703) (lf 51132995624981) (lf 2056439) (lf 17046896766)) (node (lf 102816082665643) (lf 68725987057741) (lf 17114734817) (lf 138553766936676))) (node (node (lf 10268844169) (lf 106115691405487) (lf 13208364209916567371814) (lf 3211591)) (node (lf 14563877015) (lf 1053962173398220994) (lf 139104396091627) (lf 3375485)) (node (lf 123705863905425) (lf 1761367) (lf 2040055) (lf 139649520484396)) (node (lf 8707709974640019669132) (lf 139103053717709) (lf 3252619) (lf 8707709974640019669132))) (node (node (lf 1695919) (lf 1728707) (lf 62129454227529) (lf 3539285)) (node (lf 120409073868947) (lf 1712335) (lf 1957999) (lf 10470088732)) (node (lf 6778298403) (lf 136903762043093) (lf 16980598971) (lf 14228676692)) (node (lf 1450033) (lf 140202699612375) (lf 3260687) (lf 1450033)))) (node (node (node (lf 1597573) (lf 20669825044) (lf 15369789603) (lf 3309867)) (node (lf 12013756563) (lf 8412670172896167502018) (lf 7315742819) (lf 3408231)) (node (lf 2214846491) (lf 5704933395) (lf 62129454063665) (lf 1597592)) (node (lf 1035923583015338118) (lf 14832853147) (lf 210015244730478) (lf 17047347326))) (node (node (lf 13221798021) (lf 9224227824150620029082) (lf 130307497435301) (lf 3391803)) (node (lf 702645114753925252) (lf 7969930299079227113608) (lf 68726792478765) (lf 3457393)) (node (lf 35736342749213) (lf 1531270608053633044) (lf 2056419) (lf 131951865233436)) (node (lf 102816082649251) (lf 68725718556701) (lf 16980582593) (lf 139653412798566))) (node (node (lf 86321394720901) (lf 1144019871287591070) (lf 131407277777063) (lf 3490121)) (node (lf 14563877001) (lf 7315628109) (lf 139104127639725) (lf 3473789)) (node (lf 2885984291) (lf 1540282755446358086) (lf 8523849851) (lf 12885549120)) (node (lf 3288719399) (lf 9298167940976811344076) (lf 3326211) (lf 3288719399))) (node (node (lf 3288604689) (lf 55530505183301) (lf 128108608659657) (lf 3490135)) (node (lf 18143888236565) (lf 1712209) (lf 62129856897071) (lf 13422878792)) (node (lf 10773348923200854310916) (lf 119311441666201) (lf 16846250171) (lf 16107724912)) (node (lf 35737416605713) (lf 53332690051105) (lf 3227925) (lf 35737416605713)))) (node (node (node (lf 1597587) (lf 20804059158) (lf 8634112179769926238370) (lf 3391797)) (node (lf 5704425491) (lf 1630279) (lf 7449960491) (lf 3539303)) (node (lf 6375596059) (lf 14430150867) (lf 13577312605488242360368) (lf 14228324436)) (node (lf 1908901) (lf 53332555817045) (lf 17114718399) (lf 125358687682646))) (node (node (lf 581639) (lf 103916399599773) (lf 1062975421309026468) (lf 3375425)) (node (lf 5838659603) (lf 8560262142083443753096) (lf 68727060930637) (lf 3359091)) (node (lf 53330676293661) (lf 121510330785989) (lf 1859763) (lf 13892943916)) (node (lf 1053944579064422562) (lf 139103053766869) (lf 16712081633) (lf 1053944579064422562))) (node (node (lf 918828891648401540) (lf 175926222913568) (lf 8781695141208057757862) (lf 3293515)) (node (lf 32437539397651) (lf 15906480325) (lf 139104396091597) (lf 3383707)) (node (lf 15235063971) (lf 9076798002144061571270) (lf 8523833451) (lf 123158187999296)) (node (lf 12819243183) (lf 69825498701915) (lf 3457285) (lf 12819243183))) (node (node (lf 10805715081) (lf 55530505150469) (lf 16712016103) (lf 3408225)) (node (lf 121506840682651) (lf 62128917192777) (lf 110621361578709332567638062) (lf 14362402902)) (node (lf 11611185285) (lf 136903762026697) (lf 1711436586065690716) (lf 117661166649416)) (node (lf 11216124826914795126800) (lf 1585320401457250336) (lf 3293463) (lf 11216124826914795126800)))) (node (node (node (lf 4630585349) (lf 2039961) (lf 59930430971973) (lf 3522869)) (node (lf 10182981046450943836164) (lf 127008023060679) (lf 15906726059) (lf 3211631)) (node (lf 12819112095) (lf 14430134419) (lf 1007715) (lf 15436284006)) (node (lf 32438747504683) (lf 68725718605853) (lf 17114833121) (lf 16644833376))) (node (node (lf 40133315338245) (lf 139101174472861) (lf 61029808365607) (lf 3506497)) (node (lf 118208171548823) (lf 1925325) (lf 68726792429613) (lf 3252619)) (node (lf 123705863954585) (lf 990910679573217428) (lf 16712130775) (lf 125355869110316)) (node (lf 130303739076749) (lf 139103322218709) (lf 1135043461647171776) (lf 130303739076749))) (node (node (lf 1302673) (lf 680003) (lf 1908841) (lf 3375445)) (node (lf 120407194837147) (lf 663631) (lf 130307497500845) (lf 3506559)) (node (lf 15235113123) (lf 9076798002144061472918) (lf 8255135803) (lf 16644571200)) (node (lf 12819226791) (lf 105784551419033653416149022) (lf 3383707) (lf 12819226791))) (node (node (lf 1543675923) (lf 125907840344261) (lf 136904835899593) (lf 3539297)) (node (lf 121508719730829) (lf 132506252353737) (lf 140203773485287) (lf 2031623)) (node (lf 1368103) (lf 136903761928345) (lf 208915598770268) (lf 16644636744)) (node (lf 16174686381) (lf 6913040483) (lf 3326235) (lf 16174686381))))) (node (node (node (node (lf 1106053) (lf 2523172) (lf 106993846205060452603936802) (lf 3227943)) (node (lf 10403094675) (lf 125908377247941) (lf 9150666052579048063176) (lf 3457381)) (node (lf 8117414155484147122316) (lf 1728595) (lf 1974385) (lf 12483493946)) (node (lf 11745419427) (lf 6376087579) (lf 1139548160517701820) (lf 2031695))) (node (node (lf 13221601413) (lf 102816351084699) (lf 13134568226422340206628) (lf 3506487)) (node (lf 117108525703317) (lf 12101532530700077023300) (lf 62129722712165) (lf 3375473)) (node (lf 14966579351) (lf 51132995510293) (lf 2023651) (lf 13087506460)) (node (lf 102815948431523) (lf 53332555702301) (lf 17114603713) (lf 139653278580836))) (node (node (lf 13490069641) (lf 106115691405471) (lf 13208337187768711561254) (lf 3227975)) (node (lf 10268876937) (lf 1679437) (lf 132507057873069) (lf 3391869)) (node (lf 8265006124671624741008) (lf 52232641470487) (lf 2040041) (lf 16644522042)) (node (lf 8707709976289488437388) (lf 121510330736797) (lf 3260675) (lf 8707709976289488437388))) (node (node (lf 927837191354318982) (lf 1859779) (lf 1621353597059760200) (lf 3359063)) (node (lf 837756402579759250) (lf 1695943) (lf 62129856929895) (lf 12885426183)) (node (lf 3020201989) (lf 119311441764505) (lf 17114816747) (lf 14362894422)) (node (lf 35737416622125) (lf 140202699579551) (lf 3293455) (lf 35737416622125)))) (node (node (node (lf 1204359) (lf 20669825044) (lf 15772475619) (lf 3326251)) (node (lf 7748434236364146507923) (lf 7822338331541218279556) (lf 7315742763) (lf 3424615)) (node (lf 2214846487) (lf 6107619411) (lf 13577312605488510992464) (lf 13423018056)) (node (lf 1368229) (lf 14967070875) (lf 210015244730462) (lf 117661971955796))) (node (node (lf 7231862348606289805445) (lf 9224227824150619963546) (lf 1062977070778040516) (lf 3440955)) (node (lf 954846693886673028) (lf 8560226109437932765320) (lf 68727060930661) (lf 3482023)) (node (lf 53330676293663) (lf 12544200348022960848916) (lf 2056403) (lf 16644276252)) (node (lf 129205167022243) (lf 68725718491165) (lf 16980517089) (lf 16644964464))) (node (node (lf 95118293082253) (lf 1581121) (lf 131407143297191) (lf 3539273)) (node (lf 7969714099905612644488) (lf 100344827939109294114897932) (lf 139104396091621) (lf 3506557)) (node (lf 6644080675) (lf 1540282755446358038) (lf 8389615723) (lf 13893107776)) (node (lf 7449485359) (lf 9298167940976811278492) (lf 3350935) (lf 7449485359))) (node (node (lf 5436088337) (lf 55531042054213) (lf 15638257893) (lf 3318163)) (node (lf 51129505521685) (lf 62127843418185) (lf 69826572574767) (lf 1695879)) (node (lf 11611185315) (lf 136903762043033) (lf 16846119099) (lf 2031683)) (node (lf 62126769446957) (lf 1585320401457348688) (lf 3211543) (lf 62126769446957)))) (node (node (node (lf 1597603) (lf 20804059158) (lf 1876069) (lf 3424565)) (node (lf 1946329093) (lf 56630687899719) (lf 109412288176133265261609002) (lf 3309929)) (node (lf 6375596055) (lf 14698586323) (lf 13577312604388730732592) (lf 14362542166)) (node (lf 1908913) (lf 68725987057755) (lf 17114587327) (lf 16644751446))) (node (node (lf 1237127) (lf 139100906021037) (lf 1062977070777794724) (lf 3408193)) (node (lf 5838725143) (lf 12175328519692063703106) (lf 68727060930605) (lf 3391859)) (node (lf 53330676293649) (lf 117112149942421) (lf 1728691) (lf 116559775957036)) (node (lf 1417261) (lf 121510733455517) (lf 16711950529) (lf 1417261))) (node (node (lf 253969) (lf 175926222913568) (lf 9076843046387410583718) (lf 3342667)) (node (lf 50031738724379) (lf 13758931085) (lf 139104396091565) (lf 3408255)) (node (lf 11476983971) (lf 8191327264458147414166) (lf 8523833435) (lf 125357211287616)) (node (lf 11745452199) (lf 69825498701911) (lf 3482023) (lf 11745452199))) (node (node (lf 11879587985) (lf 55531042021381) (lf 15638257865) (lf 3440993)) (node (lf 121506572230797) (lf 53331750363153) (lf 110621361574202983892762670) (lf 15301927012)) (node (lf 15369347237) (lf 119311307448473) (lf 208915598884972) (lf 125357748158536)) (node (lf 11879702701) (lf 1585320401323032608) (lf 3326231) (lf 11879702701)))) (node (node (node (lf 1409392645) (lf 1531963) (lf 59930430971941) (lf 3359031)) (node (lf 86321931657363) (lf 7896134315035445444742) (lf 16040943787) (lf 3244399)) (node (lf 10671579287) (lf 14698569875) (lf 1007699) (lf 16107372656)) (node (lf 32438613270563) (lf 53332555767885) (lf 17114833089) (lf 126459138850916))) (node (node (lf 10268778629) (lf 139100905906333) (lf 56631493189671) (lf 3522881)) (node (lf 711652314142883974) (lf 1794243) (lf 68726792233005) (lf 3449251)) (node (lf 88521223381137) (lf 972894631594852500) (lf 17114783975) (lf 126455380754476)) (node (lf 6936768500368374268044) (lf 123709890928797) (lf 3162371) (lf 6936768500368374268044))) (node (node (lf 1433745) (lf 811075) (lf 62129454243941) (lf 3391829)) (node (lf 102814874558611) (lf 647239) (lf 139104127393965) (lf 3539327)) (node (lf 8338730055520019054755) (lf 9076798001593970114710) (lf 17114833147) (lf 138551351017536)) (node (lf 16040452263) (lf 123710025195735) (lf 3162383) (lf 16040452263))) (node (node (lf 1812111379) (lf 112713432342661) (lf 16712016101) (lf 3342691)) (node (lf 6936696433977169445004) (lf 123709085524113) (lf 131407411994799) (lf 2031751)) (node (lf 3154436131) (lf 9150593986187843240136) (lf 16980598973) (lf 14228774996)) (node (lf 16174686353) (lf 7181475939) (lf 3178785) (lf 16174686353))))) (node (node (node (node (lf 1204357) (lf 2523156) (lf 15504023779) (lf 3309863)) (node (lf 10403111059) (lf 125907840311429) (lf 1925227) (lf 3539301)) (node (lf 8117414157133615890572) (lf 5839167571) (lf 62129856913457) (lf 12886147136)) (node (lf 15503515811) (lf 14967087323) (lf 2089087) (lf 2031823))) (node (node (lf 11074183301) (lf 7010609527555859234970) (lf 13134550210374361710628) (lf 3522871)) (node (lf 117108257235077) (lf 12101532530700077023240) (lf 68727060930667) (lf 3408241)) (node (lf 8191210140627843104918) (lf 1531274456545771588) (lf 2023635) (lf 13892812828)) (node (lf 129204227498147) (lf 68725987057693) (lf 16980582641) (lf 16644882534))) (node (node (lf 13490135177) (lf 140200551866543) (lf 13208364209916567142438) (lf 3408201)) (node (lf 14563877013) (lf 6241787981) (lf 139104127639781) (lf 3416479)) (node (lf 1335331) (lf 47834326425623) (lf 2040025) (lf 12885450816)) (node (lf 1433647) (lf 139103053717661) (lf 3293443) (lf 1433647))) (node (node (lf 3288473609) (lf 1613893) (lf 132506789404901) (lf 3408215)) (node (lf 981871590655615122) (lf 1827023) (lf 69826572574827) (lf 12886007872)) (node (lf 6778363941) (lf 123709622509721) (lf 17114816731) (lf 15302418532)) (node (lf 62125695688749) (lf 9371954918371161129118) (lf 3326223) (lf 62125695688749)))) (node (node (node (lf 1335431) (lf 2539558) (lf 15504007331) (lf 3309873)) (node (lf 1220629) (lf 8412634141899923931268) (lf 7449960547) (lf 3457383)) (node (lf 6375612447) (lf 5839151123) (lf 13577312605488510992432) (lf 1245263)) (node (lf 1368201) (lf 9224371956933029675162) (lf 210015244632158) (lf 126458065109076))) (node (node (lf 188423) (lf 9224218816401005428890) (lf 1062977070778040484) (lf 3522875)) (node (lf 1237015) (lf 8560262138234951729288) (lf 62129722662989) (lf 3506545)) (node (lf 35736342732817) (lf 1531274456545656852) (lf 2056371) (lf 105564659515436)) (node (lf 837765199746654370) (lf 123709890978005) (lf 16980517057) (lf 16913465468))) (node (node (lf 95118293049477) (lf 21475369008) (lf 9076870068535266394310) (lf 3195211)) (node (lf 1269787) (lf 15906513101) (lf 132507057823949) (lf 3539325)) (node (lf 2886000675) (lf 1540278906820018198) (lf 8389615707) (lf 116561118134336)) (node (lf 3154468903) (lf 1826911) (lf 3416479) (lf 3154468903))) (node (node (lf 5436219409) (lf 46734143692805) (lf 16175145191) (lf 3342687)) (node (lf 88521223397525) (lf 62128917192781) (lf 69826438324327) (lf 14228185172)) (node (lf 15369281699) (lf 123709622493385) (lf 2072701) (lf 2031811)) (node (lf 62125695672337) (lf 1585320401457348640) (lf 3227927) (lf 62125695672337)))) (node (node (node (lf 873787397950718084) (lf 1581209) (lf 57731139264549) (lf 3473717)) (node (lf 5704491029) (lf 98531217785703672605851654) (lf 16040960235) (lf 3391851)) (node (lf 10805829787) (lf 14295916691) (lf 16175177905) (lf 15033630816)) (node (lf 1044931881714614408) (lf 53332555816989) (lf 17114833145) (lf 125359358771296))) (node (node (lf 1368199) (lf 139100906021021) (lf 1892455) (lf 3440961)) (node (lf 10256777031044682629126) (lf 1679555) (lf 62129722466349) (lf 3424627)) (node (lf 10625756950164884652048) (lf 121510599237829) (lf 1126035161941164210) (lf 117659287601196)) (node (lf 59926672416811) (lf 139103053766813) (lf 16175079617) (lf 59926672416811))) (node (node (lf 385055) (lf 565315) (lf 9076870068535266164902) (lf 3391821)) (node (lf 10404368998033204142098) (lf 15906611405) (lf 139104127590605) (lf 3441023)) (node (lf 12013854883) (lf 9076798002144061571222) (lf 8523833403) (lf 126456722931776)) (node (lf 12819226795) (lf 53332690001951) (lf 3514795) (lf 12819226795))) (node (node (lf 14027071633) (lf 97926681079912863791333380) (lf 132506789388489) (lf 3490145)) (node (lf 88521223348365) (lf 62127843385361) (lf 132507192090855) (lf 16107044871)) (node (lf 15369281669) (lf 136903762026649) (lf 208915598884956) (lf 126457259802696)) (node (lf 16174686383) (lf 8302034753247350751392) (lf 3195163) (lf 16174686383)))) (node (node (node (lf 2483200005) (lf 172627285327898) (lf 57731139018789) (lf 3408183)) (node (lf 117108257235091) (lf 8486430125394151096454) (lf 15772442795) (lf 3285391)) (node (lf 12819095707) (lf 8043744303020015894674) (lf 811091) (lf 2031768)) (node (lf 58827831877675) (lf 68725987057749) (lf 17114800369) (lf 131956697071716))) (node (node (lf 110511187370117) (lf 864795044787617948) (lf 61029808136231) (lf 3547567)) (node (lf 963857191810515078) (lf 1925315) (lf 110016382146554406048989228) (lf 3187075)) (node (lf 106113677893785) (lf 990909030104334484) (lf 17114783959) (lf 16644407340)) (node (lf 8707709976289488486564) (lf 123709890863261) (lf 3195139) (lf 8707709976289488486564))) (node (node (lf 1302663) (lf 1614019) (lf 57731273498697) (lf 3424597)) (node (lf 120407060603027) (lf 778319) (lf 8855504637150434525356) (lf 1245191)) (node (lf 1351717) (lf 123709622509781) (lf 16980599019) (lf 139650862661696)) (node (lf 16040583343) (lf 140202833862875) (lf 3211535) (lf 16040583343))) (node (node (lf 5570207763) (lf 125908377215173) (lf 15638241481) (lf 3375461)) (node (lf 8117288054694580748428) (lf 8855446076609906966728) (lf 140203773452463) (lf 16912539772)) (node (lf 6912532515) (lf 1794139) (lf 139105067180253) (lf 15302516836)) (node (lf 12550824099) (lf 6778806307) (lf 3178789) (lf 12550824099))))))
set_option maxRecDepth 524288 in
private def p2485736 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140a209c26508250a8613082a0853b098414e429f84c20a7a24ec1d9093904861738120900b00d440248cf919e15da43ec29b11a921862f8822d845a0162428c0b7000621f42f6435b87560d6a3f6c46d10a11b4e203842e83c306240f045bf8b7e000a35fc6d1040d18fe31586c70da918be0d381be8c5318fc31741d38da618a203ac07503a519f60fc88608b7b000c0b585bd0d7e17fa2e5c6d30fd9101600184050b9618c433e4875834a08a2327c56b045117e60d3815c8b83035c00185c10bf1183615a84f10c9e1b0434d424583420ad4122860c8c2b21d430a490589a210d20abc1570a6d17762ee80588bfb023c06645dd8bba1afc2fe48ef89a2178e0ba843486b7025c477435586aa149c1ad452f82f6083a116c69f0bc5089e116852f044d21d643a884c9207013407e429184be0a42480c09711b523fe2a5857691fb013c0b981c28c3718fc30d820691f702e41ab48f982ea2142475c54b11d523de23c88f5898220fe204842e8cc3198441f857a91e7147419348f185e61452477c8eb040d23b6057835691d7185443a857691d302bc1e78356893b12740d848e782ee10ba472c16d034a06f2471c1a502b9238606e810091bf0c341e8834a91bb152c2c648378d7e16f400146418d76190241ac1cb0a1d0dee1bd8483008e0aca334c8350cd11b1641b86c491b7081c3fa832891b315441d385768cab195415a48d787660e3a46ac047055d234e230826f11a21114220817f09ca1f1a468c40108061f1a467c51d065122e613688b8919b1a0c21148cb8ffa1452423c47d08611a1614a84448c3b211c34245df8bbe01622edc61d0bb623263198250918f0fec22048c584361ec2461c2d508652306233842e917f205c1fa48bd85e60fd2328c651056922ee183832691730fec21148b784da118c21448b58aba22ce45787b08baf025c45945d5840e18642eb86610c2e1754342826d102506de0db82209027204c21348b3874222c6136832e915f086c39148ad82ea10ba09fc13f020d22ae295847f085d22a626b842e914f0a14219415583aa05540d948a5850610c2451c2350352070a446c40708da22323f8c13b0fe122862038541053611ac22a489f83da12d444ec5510aea226e3ee824e913300bc0188212912f109428d857491270ecc44946658da619922f4c003013616f435f85e8912b0a1419c4893862a0cfa448c177051210c21eec3dd06320d4a447c12904a11fde3fb8628911b05bc21746d18da21b4c30841f783ee0192445c4c1111310242164887814e0cf2442c40f030e1152441c03f05020aba440c4e907aa163a43fc211041e02cc0c0817f0fa121f636085be90f707c417c851490f30a8423a829c90ef152c2ba48758d7a1b22408c4970a02077c0ec8228871b0a6c408853108a90486090838d07cd21ce2ab82209097146c3e6c7cd084d197e35e865e8ba3185430c85d10bae1b24330884a90e309fc216486f89d21432436c64f056921ae123824900c921a62ed86290445219e0d2822e8b9b02941e38313067509162e686548487090c122486587aa1632431c11710af08ac117811b10ad21860fa806490bf0dd405280cc90bb14c419d485b842e1c1c10c871e90b31fd4195485783ae019242ac4070859214e26c842e90a3101c2184613899a10ba2e7c5cf0c25204614d854106b1173e2e78810909f152c25d8574909b15442bb484b865a14742bb48498a4a10ba423c6ad0d95211613f8430908705b40fa8185032d210600b825f04c20aba122c24500c920fe33c86cc83a7074c08d8064907b05bc218483b8d4e1a06363868090731a042e786a70a2920de2e7867307e917ce18a833a8b9317242f948358ba219d2415c531081620ac19e45f78bda1b042fb48138a3e0caa32ec8130cb920ce0ba847f032d20c627586348ec71d8c00b482f85f60ac2416c37b06ea1e4210bc21b042e1d6a415c09f002d20a618b808c8d071af434144398872162a413c37b06d61e5221dc43b0b15209640586709047016415a85df0d82193a410c531066210c240fc2510fab1f54108481d8fba095240dc7d7049d20661f788178c7619de33c8676902b1b14409c6c70ce5204631a8254901f0c4c1ac47fd8fb61a9a346c7fd0da1189e35e868c8bb31764313480d88fa10ba405c6d30da1202634686bd0dad201e203846d08a1201608e80870179200e36b86218d7a1882400c6d70d7a19a23ffc3150a6d1ff636986328ff7176430d47f986260d4a359c5210aee1acc3fbc6d30d85106e20d86c90ba2185432f8205083e0c9a20dc57b083a106c10283270feb1f8430c47f3813e0c5c19d47f1828601923f7c5db060a1fb635985208bcf01642e685e68fd70e9c1f747e982ce08120c5c15503151f9e0bd81968ee70db43b947e5840e1f8e3e186c88fc3175c33047df84a21f7631a87db8d8e1b123ecc31d0a6d1a2636986888faf083c3eac6330fa71b4c30e47d1800601642df86c10bbd170e00185c18b8617023e7c6ad0d091f3634285d50c2e081231ec5d90c791f2e05782108f931b1c32e47c780060ad42e086bb0ca11f1631b82050f87174430a47c1800617342e547bf8aa215d2275c6c70c250afe15f80168887060427584428f7b02d410843a585de0e941fa47bb872e0f441f747b984fe0ce23dbc73f0f6b1eb43d9c1ed049d) (ReplayFast.packedGroup 6 0x18f4127480989d220224bcc7db0ccd19a633483ec92ef023c1c8833a9197232c2bd4973896a15ea253c4a712e525d60f486eb104625ce2a6857489cf13b4273882292e30bcc230886e902b20542bd48098e922024223496f88c20a5415346698cd20d2a463c45d09d2231a30ec61d0af525b63ef887692d7099c2114969873e15ea4b3c5850a5610ba4b2c40b086210bc26b828c92c70d641a98125010602f24b0c17b12bf07b440d46578b1e23a410846258e92146c22045098a12182c2a9858a869b189431086570dae0d324aec2f307e5256e0f882548cbb197419349538aa6254a4acc3070695255e0f4825291a3129446846af85f204d40f886af07e52556189833887a713a43a4858f0aa60f4a4a9c555104525461d9833a929f0a04443460b85f2182a1a6c34d0a3a21923eac7d504a5253640b8252906313ac10345cf8266025c2e746919062081a2c4c4410d22189c32b86d7069614742c4494b85a210d24a4c21b0e09251e0b88179057d25162038454928702bc1e786c6928314d419d461388f2184a49fc375067924f62f086c88faf1f5c49dc12d04a124e63fa8206926f194c31c49358a760d8c3fc420982d2082243ac1ff10e924ce10080dd045507f604b86e683ef07f40fb493185f60aca311c5e50c4524be19c833b00520a3a044c08900690c36186830f0f8d24b60d6815c925709fc218886d8a620cf240ec81d0af51ff643b87fd0a1d16261ea85888bf71f8c1024269865e21b41348822891b108c28f832681af088c04082210446123406b85fb0ca924a61848399124e15da247c48f0b95249e364865f064d2496185832a9247043408a83ee924309440858222923f0734306469987fa108a25fc65107fe170a15ac4bf056a1a6248ec1110445246e12d8257064d2466203846b085d1e7e205843284e3220c13884af0cb11a5e3c480150016004c34b477d879e1632335c77d0cd50b7616e84cd09ae1e0e3c180150016004c00b42dd8f3e1dfc269801500160b7248bc13304a1245613182650a6d244e19482c9065524462df8602921f13642c2490d8aae04542c6490b821e1632484c2e105be1622483c25b04ba172a46bc55711ab0f642c648d38aae13b42c54271910610a4138865891a312bc32846af8d5e144a451c3f30a12163a441c4a507fa1092436c30907260ca241bc4e7094a143a415c55f098e1612335c00b0cd51bfe3a686fe9003200410344f3801613ca2e7c5cf040d200641882508ee31a04323476f9076143a357c6770d5d1dae2ab88648ecf101c234842e8ecb155c3a441dd889e11540ee85008ec71624400834a8ec30e4c1ce86548d1b155c127868d0e9313a42c5447188e21142379c00b0de50f4e1e983d910450b7600982dc8e4b0c2c194470b8b2e1d7a37fc0150026002c33646f99006162a37ac4b1116d182e17788228343000c30581a08bef035c2fb80b685570a6c15544f3802a004c279466b802a19aa2e0c3850b811bce00a80130cf11bbe218842f05a60a3208ec53d09f6113a043c11d010e00d2376c52d0675031606281968dd707a425388228dd305ec10980af031f063c06645fd815e17f2327c1a50c9e0052373c211040e13ac30f46e38ada0e3a363c35506ae150414b46c1881214da35ec20103fe0af235dc2d705a60cfa34fc56d0d3e08aa35cc3fd0b951ade10088288d6b15ec2ba839b075a153432846ad83fe08ba355c52d06791496100822e88a7114c29284568d3f038c15e466b802619aa2ffc8370b8617fc32884b902d5017e02f882a802f1be400b46978dfe1aaa347c6e10d3d19e637e86968cdb1b9c347466b8dde1d8a318c6f30cf113ce371866c85bb1bd433542c38dd618c2150c56109e5060e172818284c31bb4161418b8072098201bc03703150a7e17282a0853b0b9414e429785ca0a7a019c2dd0065096616e829680670964019429784b20a5a161c6e90585005600a82c28017002c161401380260b0a00bc76b002d1aae3b880168d3f1c2c00b46978ede005a347c749002d19e63b280168cdb1c9400b466b8ece005a318c761002d0af615e801684c3098400b426384c6005a15bc2b7002d097e12f801684cb099400b46098c6218222fdc6310bf517d631885f4856b19b415a40598cda0162001c66d0005171634f85c486231aec18846058d761812300c6bb0c0117be35d85ee8bd71aec2f546458d76191232cc6c110d916fe36085be8bc31af42f046498d7a19222e9c6c70ba512563638494859b1b1c166462b8d8e18aa32bc6790cd5192e33c864a80431ab401046538d5a1aaa2f2c6ad0d1d148635c85208bc31adc29045d38d6a148224ac69709290c4632c8310859b195c16642b58ca60ad202cc5e500b1171e2f080588043174c01040038b8e000a2e2c5c5000521e613488d28c1b0b84306486384ba2342408c2e9102120ae030886289eb0994415438d8a820e32279c31511ad13c61ba888287cf132c451418384c221e2018c03103050c4612d831087b70b84279427784ae09da181c2e109e10c0617084f485330b7c1ed427984ae09e2019c03305310a5e0198296816f00bc05b428d84be0a32171c2e306010bfe1718302817f0b8c17f4035806a02fa05ec0350179062e0ea818a85cf0b9c1f3431f84c60c7a145c25f05150a3e12f828e8a030ba4280450385d2)) (q (ReplayFast.packedGroup 6 0xf1c02280ad80a60174125404586260a7c28280ad132e02fc022807709060dcc4e682ae815b0c4c14f81bb049a00242a2828f139a0cc424182b1043601140a2400f8376161c11b856303fe0ae41e485a90b0a128c26b82d905a60b3c2a2853702b2054c0ad8229045e0364090800f0a8e0ce2007c24d001e0a5c354835506a60db438c400f801e0024008848306f602b4083814500ea25d2354c24d0e7a1174274873503da1d3c39888b90d061aa439c82f310dd1cd622e850f0d4e1a043ae873511721cc239ec73d132a1e3c3cc877702ce22dc39bc46305e620e22a2c587049a086c2a2854700be0c4c14f82a906aa1c6c3b781ed0e6e1ce428f87308edf13a43ae870286ab1e743ba879680bf07fc0048011015a0c7c083810500be0514090880500e60d5415982968e8706ec11b856303fe0024008801501c20edc11789c302b61ffc3c443898e8208dc2b181ff001200442a1876f03761d0c2cb87a5081605bc23e8537085e135c26380150ffe0e243c4c21b01591dbe2cb878a8e871d0417287430b2e1eaa3a1c7410b2e20343a1475d89621dba3a0c78903761d0417287a90eba102c40687a28ebb1e240dd87410a0a20443d1816f08fa10bc21882d309c20ba40bd821912be1d72408c2e50f521e240dd8741101b26ac34387fb0fd11dbe4d5845d0edd19f60b7880c89fb0bbc1e942e58a0a103c29c818708e60b94228821904361c8429c840f03fe158c29b8597046e158c0ff84fc87130ae40708389138513f6408840f03fe14b42c28389079200540d686ad094213f411480d9049506ee4338233001e06940dd89d111ca01d40b6867d038603644e949d1846606940dd89d1044d219e119800f0012219c0d281bb002a274435648978c2e1f0c3e786c9112d11c629c84708f971b542c54183846606ec0c188e48c9f1f4c3e541838466003c0d281bb0c9e07fc33e80d9044e08bc03a818313a70b5c08148e98fa6202c10888e90b190aae1b482aa9237246c04985be8c9f08cc0d281bb02da070a0ddc00f0012219c11980510376193a471c18711c5274606c867d801e19f447249cf8f421eb425687ae939b0cd41998106914f05c426d88a69397152c43249c78992271a121c29d08b106ee0d2800f0012219c11981ff00a2013400a824310d61044356856b023e092c0ed81df037612824e4c4dd099600524e3c4db002927163e2824e8f631ec43cd85a30f59270e080810500e2014a433c23301c215b435e886693830dcc3dc49bf835a1ab62b586ac937b15b4070822a91f70c6c47d49bb89720e8c2bd45dd89d6081209bc5dd026d238e0ff840f02da238a4bac073032d259610d872089ef06a426284f7094108c62b5849b046124b6298842c925321b4216469f90e209fc1ba886c8a130b6c2844697801a1a7a174c4110d2d0b9617282e908a521e61cf854b0aee1b0c4058864865b07c44ba4269865a09a2305c25710f1139e17084e688cf0b6c305406988ce01a2186c00912c9096e12d830c8c9f07fc32748c18a9e24a2245c4c909151a7e2b6869e9173117c45c42ad88fe0ab2379c40711811a5e0ff892c80bf016c02f4279899a09e208ec40d023918be3c386f2830715ac34b40398072060a14fc039053d0a5e01c8296891705c43174405891610124dcc3791261192e30886190d12192c43c89b2936f06a411749b584fe0cf24d9c2f308c20a922edc5db041d25ae4b583388fc71f8c2bd4793875e0ee400a47758eea147c3c949938f220c4c3ca469f81c60804008800705821a7c4c9822e936302a433c49af88fe10b2444c47f111125162368944935b12c44d5883b10dd0a7601c829c9357059c25889908a3f1184274851e9353103c0c3845085eb0bd409a83f4934f0bd41f949a58466037408249a3931625f21a5c3d510ca14741a549a182420d722bcc5790d92197c341848c8d8b0e9c09986c4933b2244144899d08120f141da800a8c3b0cf419d826707221874211499f867a0cec168828e933b22440548531067d0ab602082830559266e25a88769333128c2884997859e0bfa148c2d305211d4627184528e6f1d440f687368e9f1d3c0f68734932b1d5c0f6873c8e771d540f6873a8b6b16cc2da87589327075c0d848d591aa177a4c8c3fb08ba10924c7c1ed0e050cb612d82570659233e09a8221029607243e847638c321f0c3f086c9119d1c9e04b871289e71c9c27945898cba0fb228fc29507aa162428d851f0ec5134e3c384c709ae1bca261c78709a6130c37944578a8211d414d84568efb0c1428e877d071d1a5e2b1856d0d2d076e0eb81db02b9230e16c88c2931b00544c64085863a02141c7498d8026002c13082031229262e2a684a90ae92626195851f084512fe1fe84be93030e6c4c0497782c605a42df8091040d25260b185c284f3119c42a4069880e1344456406780ce01a428a401b803609e23a2c9490e891b16362857a92c716fc0a48204926b0c4c1b1833a904b153425585748dd707c425986ea86a319941a8480f840e25dc2bb46238c461112173c58d104a0fba092c31306c614ec49a880f12c6049419d838705cd1be622a844f02f6138c37c820e930f02941a0477188461dc415249798a9e237c4bc8576930b149c19e4983872a26062a7857692ff0e8c259857a92fb15dc2ba82cb072a19424bdc5150d62) (ReplayFast.packedGroup 6 0x1f64049832a82430dac06380c90196030c090818d0f5a1e9c3d982f303da11b420385410c6a18e440d84eb0ca605ec102880702be138c4cc842e831b13343d386f304f215040af818d04ce081440386110c321f0c271880b0fc218dc2c7858b04a2054e1f588f2824304843d687b305e611840f684e902a5048621b82970686133423c87850e6e0814103815f012e1cb437e8849085e10d418685310a6610241ae89590ea60484132802501fd1cde37d86110f861f4c31b8211041e24ec127817b0302078c0f585c7032e17bc0bb816f016e01e433c46f5846e21ba258c167096207b439b86f4936705d442449b187d6254c2c649ad82c20812229c4530a820a72121c5270a621f4c405820f0b1e05ec27182428e530524059872893571b0c2bb424388e2090a4d3c2d500a5047e114811f045d26860e8843f05e1265e19d8585062a265a178c4670606183435182f10bcd250e3e9880b0422250c46e498d82660e9c4c6434d869a0842378c7d30cca202c378495f89ce254c2c547d9860e0c2c05b472581261c9232ec7d30b96083c0c0895285cf0b9c1f7851d0cb9047e08f80e68ea308043ec46f1841e20ec3a8858e8497158c11b809d04020374499822f0352068c12580fd020201441db80128c1f257c3784509840203744db801282f3158c11b890f076e0f24027817907ce002a0f9c30b11b501be03780590a12183c0f9499d8f22200604b8800932f130c2dc49958a5214d4476821083b7028c0ed47ab813a1eaa4c8c097040d26363ef88fe930f221c415852d0ac2098419f4975804a0a3a4afc02f069a22623d5c20101721eaa125c11b04950b2e165842890df0384437406d80da04da4adc1d100611fc602787f08f47013c08380fd005a0e2c3d149598636268404647ab86361eaa49bc4e300710abe023827f08fe0aba473c8e7051a10b2497c0a70cf1247e18a892e923b029447249038332057226ac0a509aa2392475c4e30b1d225e06c8896858f0b1c3dd882291cb0f1c11e86ed0b091a7e23b869e919f0a0401648b78bc218b2450c7c504a10c3e187807b069d11160a48444802f147c00b47cb84a2093c03581e5026d1ca600f85e889df100427785d30f950dde39683770e511e363ca83770f19225e09c80fc910f161426685b890eb148c408400d801a0374481806490df0edc08041ef874207ba435c20701d703ac111486780f617a2098c131134d215e095812f0b8d214e11a890e90770f544ac483989ba0562408c58509ab13542dc480d8ede093a3fec12d07dd1fc6083802d07920a2a06bc91d01ad1eae06e808c8f17002c00a878a8f530a2444342178e3e093410b47a58ad224ca3d1c2d107951e7614481790865130626784c10c5d1e663a9872c84fb09f4317458984da16223cbc17702de19e23c9c17510a5136e26d84c90c5d1e3e10b87068f17004c3474789876a09823c3c0a3013a19e23c0c3c7130d1d9e1a1839f0f22264c1b287668eff0ee4317477789961cd4009800b0d1d1dd636082608edf04b4467476787220e9c19d80a50e591d7609988008ea305ec149875088b3262c48f403988b200e42284757814226c23aac4cb0c5d1d4e1db83c90c5d1d3e26384328e9b128c25a842f02ea1cfa3a5c5670e8f0984218474384be10c2130c289050a0984009801504bd1d0614284db08691cf644b82048e770a041a0473993321d9a199c531066610ca1b0c531094610ba0ddc31306c1017e02f81ba8e6b017c4e4473380be271a398c05f0f25060e02f81828e5f017c4c6471180be26720fbc05f03ed002e02f800a8027017c009401580be005203ac05f00e91c2e02f886a8dcb017c3f846ad80be215a032c05f00c91aa60f4824e850f136c0bc8287086919f60b185fe8a8b0ce4014833a8a070ecc1e1862e83bb101c41581dc89fb23ac10244f7881a15ac27b436186c21ee226fc55f0ac218ba1c4c7a70f2a1dec45087a086f709fc1a0436d8f221cb41e387ae858f0fbc16383f286d30f1c1d983c309e50d563d7873f0f5a158c26a8584869b0f541a64331917220ec28642e5846a161216cc267059f0a544d942b1826a256a148c557044507be18380970651079e0f684b50ff9077e0a487d083b7013c08241c789660eb42bd41598ac616120a9c9370a25017e02f8786817f0d943fc406380f6084a030c65903ca07ac2ef4045849e1f7443b400f85ca1d04007804504321d32022c2190e1608643ab84e90ac608dc2d487530e8e1d2c37281bb0e5e150c0228743058a0f242c284d70eaa26ac3ae867f03de079c40583d2808b1d5c27485870e8e1d2c37282370ac607fc2828411035a1ab411480d9008a092c25081c703b6128c263815f0eaa264422e875d0cfe26b40f7880b09f9003e3a082e50712150c2c38563046e07fc282800f0b0a0f2405680610e8610440d684a1008a08a2030c587049a018403187810efe092c40688750e6502b6205867c801f16a4007805f84361c4202ec16f02da137a022c1df0a05003e0ff8563046e1414126800f0e8606b411486ad01b2104429b82c10376161c00480110946131c022831f052202b4125805d03b6265c0af80bf0d52120c1bd83690b06017a05fc24d0e762712056c587049a00240564045849a003c3a184c7035a08dc35680d903fe158c11484110a6e0b040dd85870012))) (q (q (ReplayFast.packedGroup 6 0x18f43148251044604a406780cd01fe00f402189a685c30d0c18985cd0eda1bec396827d8266176c48b86330fa6084431d86770c6a13ac10282070292007c04780910b7e0cec2f68391071a02da098c05506420d9430787850eda1e341ba877b02620ddc1a680b304fa08dc11e87450e7e1dac170816502c21b742f4861a82630d3405a83d5026109f602a832106ca1e341a680b30eda1e14307856f06ee0db405289870b721e8413e85050ade158c1aa858502ce130c1be88a0858f177c4bb820480ab015410d87908523272c36e87fb0bb2081c102820f0e52084202ac21b058e01543ad832f05e20a441c4823306190b1e10d80550eb60e241ae83430f5e1cb41cf82f1061a23fc27e82c70d9e057c01e80a30f4618f44474389826620021aec795065f21e43d742f18f5e21e4178430d8f5e152c1cf85770e8a17dc36142f18f5e0e7c27e873f02ce0e22163c7ab00be19e2098c133122e176c319863b101619dc432858f0262154c0e882c685cf18f43fd862905cd015610d879100aa1d6a090c409098e10ba02ac055024208f4148c6f30e59048609083a10f0a1db437d873f0e5a08dc3a2818d8aae0a4440588650bed04860f98121069a02d4186873e82431bcc39f83890e5a059c11b82050e8a17dc308405582421e143b686fb0de61cb402a879507aa0c1c1a680b3016a02bc186873f031a1e8413a82f10c2218cc32d867106ba0e441ce8393065e18ac3a2435d86520c9c1f7808f04da04a43bd804701990bc60c687a1060e0f5437d876d0f0a1f4c332880b041e20ec2c6858f0ed610fc2a9855503a21d1417881db065e1dec1c88588861b0f5437d876d0f0a0d743e9866510160c34107883b0b1e10fc3d3846d08ea11bc3d0877b09621eb22fbc5570fa6074c40582110446235c2c68081070a17da148c6110c66081c49d809306b90156379872d0df61db43c281210de21cfc0c687a100aa0e441ce83930522184431986d1065e1d141038323012618ae2ab84bf116e0b9a197c18d0ade076c0c1824b0cf200f40b980a3009e00b441c828a852321d40c687a10df61db43c287d303a60844197829104ea12fc0e48549102109d604c827510b21b42148c18d0f42020431581db05221d12315c0930ef609b40a9c93902a50cbe182851d11d107263f788e880ab1e8439f83430de61cb437d876d0f0a05f402a86110c66196c3388725071a0cbc30f81c90c56076c1738744865f0844197820e871b0f643fe42e78aae094440682048393188436b861f0c561c943d0817d0e7e1bcc39686fd0df61db43c2856f0ef609b445882f5064e023c182851d061216342c583cf0d8e02e41738129071a19e40a381830b7e1d1446a82210392093a1c6c03d02e61fc2173c25307ea073403740558f4205f439f83430de61cb43e9880b0422083c02a867b0ce61fec3e48725065e0f6409688d705ce1d1413681db0ef50cbe37d876d016e258c2f640558fa6083c108880b0f4205f40f9805482fb026413a86d10fea0cba02ac92302f602bc1a186fb0eda1e1402a817d02fe0bd43d3877b08ea0e32378c3430df61db43c286f10f42059c10286110c321f0c3e9880b0fc218dc108824f04a224ec39b81eb03ca024c1858725122626c2378c343082a0e241c888870a5a148c2a4856111d2134c30886f102be08121c4c6fb0eda1e140f983890c6624ec1ae438983e61bec3c287d31016084410787370c6a18ec418867701320e2239bc24f127607ac0f28861016d0e260bd86fb0eda1e14491805502fa05fc17a838883e7024c0f9417d80aa02dc0be88608da3026410443eb929a22f2090c1210f210df609486f4824304843ad41538126249202ac7c10b8a16fc2f880b700ae015449188d50aa61d82090c12102a60df430787850eda209c379834d01661cb40c687a103b609f63a285570ed60b8436e81690c7a18a4127876f04a1076e11e80470ade060c125867902e6013c1f3875303b60384051827d00590b8610286d10ed506360ba82e082a704841a1836b0eda1bec0c6815f0de61cb417087a102c605a40a983eb041e187c3e984eb0c66081c49d809310a10fae3bd87a104da1bec3b687850e6e081c30886190f86202c3f0863711620cac12883eb0a3a163239bc09300061f042e286070be202dc02b83d9127604b401882e70c6e0fec19187610aa617820a9c7a102d2058c3bd826d0df61db43c282110c3e1f4c31087c90c661b5c373893b049e094404981350b86171c0e6858f02a6162a379c13313390b8626c823d0de21d4c20482e0831b0dac1a1812110921cdc0c686f3041d06363bd87a104da1bec3c282050c321f0c3f086371276093c12881cb026a0632424c6fb0f0a13640ba87370de6083c10286190f861f8431b89171276093c128872d039604d411e85c70de217bc1c88725016d1cde10886f38bba187a170c6130b710b7e17082df0b1d1bc64b384790b710486090879084f305840b285e882431cfc3ad812106fa183c3c2876d104e0f541a680b501660d743e9866510160c34107883b0b1e11d413c435d8c2218cc1038205049e02640b081eb03ca1f42186c3d50fa6199440586f1041e20ec2c78279887e1e9a090c36b0ef60d0c09087850df61e840b3826d040a184430c87c30fa61f8431b8211041e24ec12781eb0396063611685f1016e) (ReplayFast.packedGroup 6 0x1e8413885550a410a663e984e905321d22089c4bb04b21d1437d876d0aae081c102858d0442088c04c814b0225130e23684c28a1709443a286fb0f0a04dc08785570b1a18fc490411382261702087c251049e01ac08745098132246a084c135021113be2a984ee89e711d427944bf913221fa198c39512f10b6e230833080db0b6c036425d84ba12fa006c233001913ce1b5887c887708f421d404b846a012a276c375129d094e119825289cf11b447c44d58816229a1aac53906a9131e16a89748987101c3c944bb8126081a258c4d30b09125624a82590f5d0a662c781910aaa08441a48298892b09643d682590f0a1bec2a5815907d20d6c146887711fe273c25884950f4d12c612c87850df61db40ac83e905e20c8c1fe449988da1b4a24ac46d080e1d32241c1ed1136266a1f7c107009e19e212cc1590b6605642d4896502b20fbc12c847d07d2152c1ad8473080e086c38e86df0e1e0a344cd88770e06128c456425982b216cc0ac85a902b20fa410d871d0e421b7c384870f0a9609621f7c1590b520fba239c21b0e35116624c841287df11641f743a18742081a22cc5b302b111362a584ad10ee1b0c40589090d9e1b7c384843f87b20a321f7c3ef0873086c38e43ef87de0fca1fec54b0d7e1d221f9c21b0e310fbe0ac83e904361c8436f870f0a9612b443b835b05190f6631e87fb05c10f4e34887b28793157c2b084f2874323a4308438d8a96174c35985e10c6a1b541d486c9049e11642c5410f821e04da195c221029e00c2173c25704ba108a146c54b0d861b3c405863d0b162374127825109da043c0f8813684b30bc43a486dd0daa1fec3ed8207064615da129c5090ad6004a0efc84f09761b2434188b883331204417418d8aea1b2434188b90f4105e61cc857682b3161c126832100090516012828c8243113428c410983e20be445f82528207205c12840f788fa13642f1406f931e093a002c0430e0e01bc00280430e1e1c2436f87170e42152c1cf88ff0d861b3c3e9880b0c7a1fec2c683d901df081c0ef8204800b0014037c0430e25001602180050e2d012e26581a9037d00160028043009608f4084404b800a0fbc021806f0e0a012c380807701d203dc0af81030e32058c09080ef040d048636f87090e1e026404985c50b8617c417386dd0ed6235c46980b70b8e04d40f887d48207136423e842f12ce10241e483b70f1503de10280ef82421842037c0430212010c00283ef0ac6169c38e81b502f210ec38c83a102b210e408184a30996023c09480f701de1e2c128863509d601bc106400580861c0c1c48701000a08dc38286df0e121c3c0c6400580860fbc3818389000a1c1403b87b30c660486405876b0bed001602183ef000a0426380804b8e4e1d72002c7030b4e1c743d9863510621c0c2b7808f0212057c0b387190b4e11f438e800f000a0f241db81210f1500162b185851056135c3c580e10d2e1bd4082868f004a012c00284310a661ab2084c07300ef169c38e40738f8a1eca037c37f025205a40b1815f0e061b7c384870f00de0e7412c81e303e207a40de819906561b5436d87c90d0219dc1c6810907b205144ae83f300e601dc386850b09062624133854705650e364a9882309ce0ff424a432b83d207c40f181290dbe1c2438783d30e3611cc4af810907b2051445180730ce20ca60cb82ab8fa614ba12cc37f02521b7c384870f04a618cc31a86390cca202c3e486530efa0cac133826d083e1c3443d88370a2a143c32c82eb09ce13a432181090e3609640a2883b00e60aac38a406f887e255c12981f100de1b5436d87c90cee1c941c687d080df0dfc3be83290cbe19d41fa838d00dd10fe319863510161f243be832888770f240c1c4dd0b09040e2b1856f0306161426e84cb0f160384081804f0372149434741798ac615bc0c1890f02f20f241db85090d1d10e62b1858509ba132c3c580e10dea041402681b9028a046c11343ef80861c7a1d0c56f0306158c1e483b70a121e2c34784cb035223f2165c15f0c250b2616482ca80c324ec030404380862312030c061049d0df63f484bb0fc5077e00f821100f6077a1a8c93b016a0f5c1a8863286ef029c27a41538126054a1aec35d03d207c401887d70bbd0d7612786330c721f4c329820f12b6144a1aac4731109077e1278251041e01ac0e581de868b152c3e9880b065e08441a288dc85e3152c1ad84ef065e184431986c3040a081c178887711fe007c0498399075217fc43181490a420d2e2ec820e865f1f4c40585cb0876083a186c7d3101610e410742f184a21f2c086890b10060842170c24f04a21aa4035812b058d0646274868910161892098c16d030e065a07cc51d1226254a021c21b008503ce204874e8087010c3cd40cf862a2542021c21b00861d6a02ac19105d1010e10d804300aa03cc190876d0df61ebc067879481e701541898343008604c43d786fd0a96263439680a505c21f4c2fb894311d208443a280470a52148c057833b10be04f407c80f30d590b862a582918c221b0c407413186ca0c84307876d0f5e1e34067c98d0521010e10d813100aa0b8430787850eda1e541ea834d016a02bc0218133122e176c319863b0cca202c33b88650696163c3dd83f30aa62682021c56f06421cb41b680a50f0213543768997046e1d142ab876b0dba)) (q (ReplayFast.packedGroup 6 0xeec1b885ad0f5a054439f84c309b206343d3891d0e8a1d9439685570dba18f43fd862904a203ac106418d8ac6214a0a8c00f021e161c126871f008616b403987ac825f003c3bd871f0b0e0934021810f0f4204bc0a7c5ad0f5904be0078587049a1c7c02183e908c60484092c745040a228430887c3101618dc4698271078104860878563001e01142c3824d0e3e010c1dd83e90f0a1bec10286110c2e1f0c3e9880b0f9e18dc107824f0d521ecc12882df03e21cfc09588570bce08d4302866f0b0a0a64251803102a21092053c0a70e7503be14480ee821f003c2c3824d0e3e010c1f487850df6043c10284eb01ed043e00787af0a961e1437d876d040a13f430887c307360eb43e9880b0c6e1b24107821111ba162c128887703a20454244812f104503be0538340805700ac12f4045801e01143d7879101f21eb42c3824d0e3e16b40214045808a105400787910b0e093438f804307d21e1437d876d0a9603bc1ad80f709d61f6c10384bb10ee15dc19180990ba60bc40a6840481ef18d430f824f04a2083c03581cb092900fe23b803f050626e2077c00f0f22161c126871f00860fa43c286fb0a9608141ad86110f861f4c4058637041e16342c581d1021d0116007879101f21eb42c3824d0e3e010c2d6800f0f2203e43d680f70f4e11bc3d08587049a1c7c02187850df61db43d7812502be059c39f81fb008a128c20e841901de10843bd814f008e0bec0cc8121032d01162a58877008a25b436186c900d61f4c10782110a0e072c12540ef801e1e443d080f70f5e1db4092826d029e058c0b481670a961e9c3c286fb031a1e542a081c90c2219fc36184bb0846262c077418d84da03e418388c10719053e00781690a9603e42c3824d0e3e010c3c286fb0eda0d9c0a988c10f2a0c1c1c68419082e09741d48578824b152c07c820509fa18443e1839907521f4c40586370d92083c2c5824f1316072c30640f7801e1e4407c87ad0b0e093438f804301ee16b43d740f7801e1e843c880f90f5a161c126871f00860fa43c286fb0eda152c17883070f2a0d9c07b804709020664498829304ce049418686110d86081420e8876824b0fec3e6815f02ce1cfc0fd819702f6188c10740f7801e161c126871f00860fa43c2876d0df60bc4183879506ce0c2c18483050a961e841fd86fd0ef6250c22f826d031a077c30887cd09521b4433e40ef918217fa03bc4e903ce152c3b2819110121b74361862910ee129c47f8223044212cc1c1814f039e0912037c31504c20d04053826309aa005200ec2610671003e10d80ef0e42003c00e871500de1c6c29c85a709861c7438185a903da1ecc38b881b0c660f540bd880b11d6201a037c01d0e2a16a438b807704b21c4c28f88810e1a1b7413f863d01ee01ba00ec2590e26161c29d85a90b4e1c5c092871d003a1c3414b82f309861c0c0f687b3103618d431c817b09d6194c403820509c6057c39c401d837609fc1e183b30b0622243c5400f8a8e03bc38c82090e42007438d82590e2614e42d4871707aa0d0c2d3871d0e1e1c2436f800f019e09cc376833b0486184431982e10f661c04381843b0eee2392139c70f0e121b7c1e183c70f161c04206813307b2176c36e817b126e163a007c2590e26023c10386110f86202c31b876b122e1c14380800f0825082607787210a8e09643898719003a1c6c29c85a90e2e169c38e87150b0e049414d870d05e6118c189870f0e121b7c10483c704fa1c02104c313126a25542a2808f04ce0a3c1d0884b058a154c2aa81630ca21964302835c803b0964389870f0e121b7c2d4871705221c5403b83d507f613a422e88810dba1b5436c87fb0bb21a042f28211118e110c05a83470d5e13bc2e984bf0aaa254c0b48209003a119c25782c904e60b32148c587062614ec09282930b4e1c7427488c70d26189c2ec86d70cad03be2a382590e26152c077871908fa0a4438a834d0fa6202c1a2820f0b161c6c0bd84e30a72201a1a6c54b0c221b0c102880f10ee057c1b042918a760a42077c54704b21c4c22680ef0e3614e41a682918a960c4c24988e9072226aa077c54704b21c4c226854b07f603bc38a83130a76072414844938a960c4c49a808f0741113638b844d0b661c721a6c71501df1c3c38486df069a272c05a86dd0c7a1fec2ec80ee88270284054868e86070f141da8252849708b402c85f10c0e1f6401881510bc1056e3e981d31016083c439858b03a2124c0fe83030c121a8a0acc49f02b6104a089c00b002a245207cc0f904960564319863503a6202c275811282b3092c07c815907d209641e042df90160b7c3e98899049e09440f884958a0e04da1e0c251049e1aa4035850a849703e4282849504b205642c3824a80db01b428a424b849a1c7c39681410782092c39f87b30c6a13ac11b8563040a081c0b3808f0f421bd4258424b846e092a283c10d0421092e125805f07df1e1c1f7432b8aae084446981fd121a181c2e48223010202da138c7d303a6202c44c82df10ae18143b281fd8aae0cac10740f981f218d4275899081f31ecc1278251025607a40f8809702b20fa4282849504b21bec3b687850e7e07f410388570bbe179c30886190c2e1fec2f786050cde1f4c40587e10f9e1f6410782710a0e03e42c5427190161e143b682990f4e00c4261814902a2) (ReplayFast.packedGroup 6 0xf741f1804286570c6c05c8358864b0e9c4b94323824211fc157889102de062a186c5570b1500162d48597000a1d7a182c5b50eb2167c17240778ad601da17dc05f0e050be631485d9041e08840bd8902826f07c40f4813680d71394035412b9302093c128812b06590bde099825485e311f42f141ad835a08a2176c03f0e450b96021870685c30c541da8567071d045608a821085bf059410242d383ca093a166c33d0f120cea164c4c9107d0aae0ba871104ca1d0a08cc3a7117902f640280bd023203f2079c17501e50a6626e875480830104467429391b21f7448b40c584c20312148c7e510990a3616b84e084fb18dc48b42738a561d2a138c6510a9e25f212cc1490b79094e0b4894883770e741c983250375049e3278126849704140388100848b0c641f18356848720641284103820622f2106c7df0ae9082617c83f483fb05e43e341e78eda1bec3c2862f058a208a0efc4db0e7d076e1d481c9897a15ea0bcc54f02f106ee12e8426830b0674439415d830a05720ccc56b136d06464d2805104a5051616a8144831b05440adc09902ca08320a8c9ad0b8503de13d80f6829f059c039401d8a5a157c2b0801c821f08040c540f7899e10d2076c4bd09561952075c56b0d810316267842c80ef15b4130406b88021102022c317133d00fe2c3824d001e1c7c02180770f5a16b400780770f5a03ac0af871f0b0e0934021804506e21bf4062806b04fe11dc01f84f5086101ae062800f0f5e152c03b87ad01d6057c38f87850df61db43d081670e7e011c24081fb032e05ec10785db0c3e1f4c31087db0c661b5c43b85771316093c46e858b121612e40358381039a208a062c00f0f5e01dc3d680eb02be1c7c2c3824d008601141b880ed08f223d40a780ef081610c4217826109460c5443b833b0d861f4c2978517018903b600787af0a9601dc075871f0b0e0934021804506e20c841f486fd0f0a1bec3b687a1021e1d1407687d31016056c10888dd068a02bc1e7879513261b1a076c16302d2152c30886330d86081c12888770aee106407680f70bd2049603f85d2821f003c03b87ad01d61e840b3873f008a161c126871f0086043c3d384f7024a053e1d7877e824b003c38f804511c6029c03b87ad08de1ebc2a58587049a010c1b8885d0676149c189829d0df1043e007871f0b0e0934021804501d6057c3d081670e7e01dc3d681fb0f5e0fa43c286fb07f6043c1828125001206940a7815107221cc447f82e905561b0a0a8c00f0e3e161c1268043008a0dc419c414f898e0a3c16981c0824b003c37d87850b0e093438f804307d21ebc02280eb02be1e840b3873f00ee1eb40fd83fb021e0c143bd845f06e2029c3d0833b067a18741d783b9098e128c31781a90381043e2a5832f0d66174c308863301ee081c0768250814f027c497407781d6057c007871f0b0e0934021804506e21bf403b810f07761fcc0538679008e04843d081670e7e04943d384750262210c0f186e5049e18cc31a87d309d608442fe8206824b003c2c3871f008a01dc08780eb049a010c1b886fd02be04843d081670e7e04943a283e90f0a1bec3b687650d1a1b740f881e90c7a0f642854125849a010c1b883bb014e1fcc33c87850df61db447181db025e1e9c39684a30e6a0fec22e83d9062a1a1c4b5410f80ee1414075815f001e1c7c2c3824d008601141b883e90dfa1e1437d876d0f5e048408787a0824309fc23f884506ee24aa03bc00f0e3e161c1268043008a0dc40908077024a1d142ab814f098613643d3891d0eca1cb436e863d0ff618a44358250829f003c022812100ee1c7c2c3824d00860dc41dd80ef024a1d140a3850501d61bec3b6873f0f6e05940f686330d1a1f4c0e9880b065608444698150824b003c090871f008a161c126804306e201dc1dd80ef08161dec28280eb02be1e1437d876d031a07fc39f81ed103605ec174815d0356140409287a708da114c4d44125849e18cc3e982110c72194c40584e908c206443a4858f0a2610f428e811505da0bdc32e4077808a0484075815f001e161c126871f00861ebc0a7874500ee0e441d783b911fe18bc361840910161d940924077829e1d1400787af008a048438f8587049a010c1b883e90f0a1bec077840b00ee1e9c236834d0e9a202c43b896d11a609c41464077801e1ebc0a7871f008a161c126804306e21d143bd83210f0a1db41fe8461011e01dc19d82951325053e00787af0a96011409080eb02be161c126871f0086053c1c883af077223fc31786c30812202c3a481258f4e11b421784db0249053e090800f0f5e152c075815f0e3e161c1268043008a0dc4077840b03fe120c39f88e3034a1e9c0ae874902f60d2c36e412589061cfa077c0ef0fe619e2090c0eb001e1c7c2c3824d008601141b887850df61db43d0816702d2058c39f81210776049448e872d025e1d141ec86dd0eca234c0a787d303a60844195815183fa02cc488414f8c2218cc170412f8ac60b92092c4dd0996247c3174121801e1e84282871f0b0e093402183e90f0a1bec3b687af021f273c43b843f0d9d03ae007871f0b0e0934021810f029e003c2c3824d0e3e010c1f48125001e03ac3d080730e7e1c7c0228587049a010c08783bb06e21fcc09780a70cf20484471845d0f4d03ae007871f008a161c1268043021e)))) (q (q (q (ReplayFast.packedGroup 6 0xb7618b8262847f1f6c08d817883d706d411f41e583d6079402e400d8ad208cc04e893308d6091c124813d00190b5618b828104c50b1e23f892a858b1c1438082fb08250abe0bb82ae85870e9c40a87ea83af11fc422418d8f921a04246411b89760632069c0d301aa09a2038c1c5037e01c408d81d6856b045c11341d783ae019213dc21b0e2508362b680e10419008647a8746803b0c541d787b8802f069c26581be800b22d400b801d007e001200ec021003a1d6a138c2b504e1092e15a824a82170ad408541fd856a07f209bc2b5026d05e615a817884df0ad4468412b856a04aa0ddc2b5037503b615a80ec84d30ad43e3425d856a0f6212dc2b5058d018615a806084770ad412e4239856a215a116c2b50c95085615a89a284170ad43b041e7856a0cb206bc2b501ad077615a825a836f0ad4134419b856a208a0c9c2b50cb1061615a85e6827f0ad411640f9856a177a02cc2b500b1028615a865080bb0ad42e34049856a1baa01dc2b50d69009e15a860a804300fc45a401d8076009c11c823b058a005c02e801d02be22d42b0855f0ac61524295817702de0adc03c80a10e8a1e4439f872d0ef6025c10586110c2e074c15a86fb0eda088c110818501a203540cd819f03ce1f1c024826f0041028613d89ae8077017400e85610abe14ac00980150056064c2164027803a064c2b18745003a05d439f876d002e1e440bb816f056e01e402e836f058a057c45a85490a4614ac21682d505a2010c3d6871f004e082c308880b0ed600ea013c08f012e009a01dc2b50fa6074c40582230442235c01d830d0e920e140cf84e308a619540bd85f5016e085202ec5610abe135c009800b002a22d420a82dd002e19ac07c866d0432134a002c5ab0009009e09f872c803b22d42b0852b0c26007410c84d309be1eb421788ab06a6230c22d877b0ac61d142a4857d06de0bcc274830d0dba1b6431486530a2625c40f181c5036e1cfa00ec8b5007e15842af852b0eb61bfc23e88a8802f005c25880170abe1584130852b085a10c444884d7099a15fc02e8013003a0b0c1b984aa802f157c2b08261116a1574291852d0a56028421684311122135c2c084cd0afe0174009833f031600fc0ee878f002e009a050c55f0ac2098445a852d0a560ff423c81930866135c2bf8013002a002c19f8017007e19b4013c0ab01d2009a00bc55f0ac2098445a852d003a0cfc1b88365013e005c31840278abe1584130852b004e0f2426b842d08fa1cb2013c55f0ac2098429580270a0a14b41b4833f014210b421884d700ba08643ab40a18abe1584130852d06d20cfc295847d0142134c21940a182de1d5a013c55f0ac209842968369067e14ac20a82dd086610b4013847902de1cac3c180a1056d12c623e847f0ef512ae2b084d289330e7c4b943d58bf625ca176c3d5073621c20c3c40f030e0bb2062c2b9018911ce1b5847287d311e447740438b5e010a1e6c3e907990f2e1f483ca87ef0fa42dd42ff87d20bfa0aec3f702b9050e0a1815c827704ec0ae43b1876205721d7c3af02b90d7e1af815c86f30de40ae42fd85fa05721efc3df02b90f861f0815c87730ee40ae43bf877e057224ac5a302b90ef61de815c828305040ae44938b6e05721b8c37102b911a62cd815c88cf16940ae43bb8b4205721b7c5b102b90d861b7815c86970b5c4a540438b3216b402142ed880a0a6c1dd42e582ea0d4a15ac78504361c3a090c3750241010e02182ed05c9092e1b082b483f309fc1ba846683eb07e40fa8064841b092c23481008217154444e834b041a042c09b4489840e08140488252890b06a426481c2855f11fc452412184fe011c09082af02de05dc14f846d0626027c19e4265881609920aec15d0f35120e13f892b10420cfa23ac39b0a6d11ce14d832a86470dd419141ab906a083a0aec21b0e2d047e0ff81ab02b9004600881a500be047a1c0c313080a14da015c38100550c8e1c0832285570e0415541138702044a090c381024101be1c0806e88e30e044a341f7870207da237c3810d79097e1c0825e84cb0e0413242bd87020af2236c38110810afe1c082be84c70e0413142b787020ada03ac38100e911ae1c0870a88d30e043564467870213d2032c38100c90d76251835c886f0e6c206843082b310dc0ac435389320d4a22fc9a906a5116621b845888af130c1a944558fda0d4a098c13106a50d561aa835288a7201c1a9445189ce0d4a227c4f306a500e601c8352889b11c41a941dd83ba0d4a225c8e306a5110e22b8352888325141a9406980d20d4a21fc85506a510f648c8352823b04741a941e183c20d4a21dc88d06a506260c48352830f061c1a9429b85360d4a212c44b06a5108627f8352882f13ec1a9440f881e0d4a206c46906a5101e29e8352880b15041a9440188de0d4a1fec46d06a50f7623a835287ab11ac1a94037886e00da1e0c45106a50eee22a8352875b113c1a943a989f20d4a1d0c40d06a50e6e2038352853f10dc14f438d886e121214bc437052d0e0637e821b0dc10dde3b1820686cf0e7c426411982660462157c375055d0d86129865086bb1f942bd435986260d9419d435388e61e9a1a6c54f072a15ca01dc5570b19008601d80208697088c3fb8574868f1ccc3cf4345817603320fec4bb03f905e641281db02f21942197c31906a6) (ReplayFast.packedGroup 6 0x1c74261847d0592122c3c583b5062a270438682f30e8a0a44426808f0d921b3419f89350c9219dc1338715053a0fb416783cf073608341aa82e10116080a014c4890e421c2436f841507de0e7c014874506ce154426482910d86026404981d30b7a052c1104029849a12241f784c30e420e7c00788b305aa1c2436f8415046600a4124846b03ea01340e284a30af61b0c36787d30ff6083c25d8207040a052404c85bc8053093400788b309120b541f7805f0466130c23e82c90642150c3d2868f009e0a1c3c589bd0a6610bc42384a304ce00a419380bd0a8e091438a4489801e11d62cb88b288e71dec10a877888db1bec10a86f687bf0f7c45944698eda08543b44445807e0f0e45985970e3d060e1e18182886f11a44594349869200ca089c20102250aee04a809104d1031615d80c48397226410781cb096109ee13d8790885300dc0e0442784660c12208c7c302550dbe0d4836e881b125445943e18aa2241a1dcc93d0ae904de1f088b28093154431986c304a2093c2bb87bf026e0e5402442d986ea0b6217dc1ef0bae0bea1dbc31506e20ebc19d4107820e0c1216bc3b7060905061da830481570ee444a403b88061112006c56f0df61db420a875b033e1eb44e7803b0e8a053c006403b8f7e02ac085400d8eb60644459819f0f5a1c7c2b78415139e1bec3b6800d0d9e15ec1c88141060a04ac01d87c309110506119814105ad003637d876d0ff609741038305011e08cc02f8141001a0b5c33c83b1077e013c005889703520ef2202c3af0be5067e10a8505092606443d8419d833a067c13443ef87de0ffe38e82150e3d0fbe39081ed0e121b7c11f8635049d08fe275823e877b07d40b981bc860710041e04191807e1d6a089c3030321007613f801d0225089e0a083048113021c1178227024602220e3c215064902960528304825718dc36481c70255020e0028082864709fc191809f062e24fa0c3c36b080a061a0d5c3bd060905ae0e881aa800305ac000809a830f0f74023818708e611b21c2c5590d710c16396821b0e010b5e02f878711c20fba089c11305ad08562828219060a167c01f88ae81c708544dd847480ef01dc10086b701c61dd2193c7210e260e7c1838661064d0c2e20881a709410b5639080230e0106ee44184291026109c25781bb07fe0c2a139c5670ffd083621b840d0592098413987fe836b0b5419d4191841a06420b8c171070906be0da81ae801b00341c2418383060e1200bc017070913163ce8384832306441c2407180e20e12242c48507090046008838483eb07d41c242e585ca0e12228c451070904c609883848897112c1c2428d836a0a32178c2f10709066e0cd838485330a641c2430386060e12079c0f307090aae155838485930b241c243e987d20e120ccc199070901be037838487df0fbc1c2412f825e0e1222bc4570709012e025838489171d041c2406980d20e1202fc05f07090a1e143838488f71ccc1c2447189160e1221cc4d507090fd6238838487cf0f9c1c2437b90660e12026c04d070906e60dc8384835306a41c241a7834e0e121b4c1b509c10d8e2658384809f013c1c241a5834a0e1211ec23d0709014e0da8052836306d40d841c383860e120e0c1c107090146028838486bb13741c241bf837e0e120e2c1c507090d6e2628384868f13641c24235846a0e120b9c173070905b60b6838483f707ec1c2423384660e12120c1b504810c9621c87ac833710442fc40678a1a064c0cd869b00ce25bc18042ed86ca0bb20d1c1a307090bb618989550fe6151412f42eb82c605a40d041d183a2083a090c47f024106f60de838485b31014239829b008e0f740c384f108d907e629884ed03f10b5e1a38384858f0ac4159c93b049e07a402e42a986d2081a153c55901a504662df84b08107243c1c240238e0e0464011808282eb13441c241198e260e9c480851d06b5008e383811903da0e140ba83a700461c341b9827f058e0bc4047835c80471c1c08c81ed070a0e9c09982f300460d8c1fa86c50e2a19d4251864905e20b641724119874e04cc12a85cf0c6a18ec38987db0cee15ec19284a3070a0bc413f81190e19090e36f8709095a15ec055c25d0d9d020e041871c8047008c3834083807e167c3914023874e04cc01f8723122e090c31a863b079e1f6c33b80230b3e1c72011c3a702660fd4175857b0946150c0748119095a1c3438c82ed04fe11ec15482b3125210d4496829f004602ac0418356839b1f4c0e9820f039e087a0c5c515039a14320b8c4791365006e153801b0549044e0b88384802b26d41bd8535062e0c5416b8112802700540058013031513363a284c98c2a0812261c175070901b6478806c83930e8c0e444ab920a0e1224ec6a9095618ca0eac3a7026620720d7c49d035e07541e044bf8b8602d402e435f86be1fe2258c12d026a03e2248c393064d0c2e193830b061209a21e4c16f07910d860cf8559044106b62b581ff035900d618b8313006900761b0801c891f124424744ab8fa606041074209826a0822246c40b03fe14da241c4230d320fec18044758a9a153c05043d9800a11d216ac2d50681061e1ee81868793102c0eb43858e7e086c381436f874212821b4c6190c2e1f843e78988865b249c1b3430d813e20a217dc8270ee61dea0a1c47f090504ee0a1813b00c9)) (q (ReplayFast.packedGroup 6 0x22ec2f880b70421018e236846907fe0c940fd806308e6011c240807d095212e404586c30d9e1f4c3fd820502be14bc0cb408b88da11a40d189830c221f0c0c987d30c6e01fe12781cb04a101f61cf873d0af6057c19486c280c70e7c136817d03e6230403184a90972092c11d87cc80c715ec2bc86c90a362332020c78f001a07fc020846308ba01fc386808b04f6018c1d3824280c71c7c04586df0e1212b403e83730dbe1c24256821d08960b140d281b507220b342bd878b0d861b3c1d082870fa618f43fd844d05620acc102820702f6018c129408b8dbe1c2425689690d9e1fec25d863d0562016203fc00d0a0a086c1fb407d8e8a0abc045405986460812020c1ff001a1e3c02084ad074e15ec364868305ce1b3c36187d311320972020c1ff0f1e0034256873d02c605a40af8335064201f438486df0e3e0c443a282c502160164386837300fe1b3c31e82b10566094c03c868f009e010203fc6df0e1212b41a6857b12fe262c134839100f20d04140868e80b30bcc256873d02c625ec0f481f101620cdc36186cf0d961f4c31e87fb0ca624ec15982070a1a03e402c860504a6018c350807f0062120c24783fb04d60ee42a7819280fb1e3c0ff800d066a0d54256873d02c605a419083270e8a1efc36187d307c2226403e4327814a07fc3c7800d095a1cf40af810b04361db43bd8375008e0d6c1c8857b0d861b3c3e9863d05620c9c03c8679009e233a1adc427014a250406b435583fe12b439e816302d20c841aa87450f7e1b0c1f0807d04361bea1aac00d0216086c37d876d05e60a8c0ff84ad0e7a058c0af850512f6078c0f481f101621b0c36787d30c7a1fec15982070c0a094c031807902f600c433c838d007a065a058c1e9095a0d344bf80e31316064c0f38253096202c440f43378d0e1a0c31e86c912760d344bf81e6866b12b413d89690d96194c43d86c90d060b9c36787fb0c7a1b0c3e9873d09760c9e44c832384a60aca069c21f074a034a155c475041a1eb203ac28700e9035e15580d686231cf4157c16902c601f62a887bf0d861b3c3fd82070bd201f443440c98192032c083833700590aae09e80d8810b05c41d78315080a0214072838e801b0b1c00642918432085a0a6c14d0c5d003621b800c83fb0fec2e587d30dce0e14107855b016605fc134400d83fe0aac00641a383fa081206cc42701b2068c032400d801a1eba114c21b0f5d07f60b18169131607f2112c2ab0f6106f62138744821704740cc40d781b2068c0de81068113022406640498aa2022c08580490966026410386e7052218441cc81d301ad07fe1f987a0833307fc0cc41b3801206cc1de40d9823a092406c41a3823a091c0d140d9884e036411541bd809a01920a0c3250f42118c3bd40a9809e02a429a817303f607140de86bb06b6089400581410209068e0d1822884c70c6c1578262808b001c0224137826e052c1af401383ae14ac0b8814d00260eb20abc40f02ad0c261b880a503560cea182c30b084a066a178c0a506b1090625184b5098610ba0d2c1410be5066621381a500220384117415982b211640e1418b81ba0662033c18b00cd03a6074824083d703a40f542eb81d20f32073c0e901cd039607480e481fb03f418240ff81fe0c12082c105060904060808304847b08f418242e5877e0c12170c3b1060904e609c8304809b013418240fb81f60c12027c04f0609028e0518304815302a4182413d827a0c1216ac3c7060908de11b8304813b0274182405180a20c12166c3c506090386070830481e303c418240f581ea0c1206dc0db0609036606c830481bf037c18240dd81ba0c12163c46711650aae1dd88b2850f105c4594247848e22ca124c249116509ce1f188b284b30f944594257884222ca126c595116509161d488b28467164c45942158b2222ca106c599116507e62ce88b283af101c45941718ace22ca0a6c5651165052e29f88b2823b15a4459411382ce0baa03bc31700ed01be18b806e821b0c2424840f78ada1d4203ac56b06dd00460ff801080e301d403840eb88ee03da05ec215098102b60ba8170810307e4191405f82c21ecc31986350fa613ac11f821110ce081a024c55100be18cc02482511242043431686210421017e2a887d303a6017c10880810445022e10287c30d9218440e987d30aa2132411187bf04220e0c25980d680bf083c44f825880530eac04b89910f86174412b812a801f086c007402382920534342400f801e22cc1dd84890e42085438e80230052227c3a2402988fa00a413d824d001e22cc24482d50a8615a402f84130816123419a883c80bf003c4598569042a1c742448721004612d40f6802904f6093416a85430e22022c205848d03fe05bc0eb884704e60c4c3868261053a0bcc02f811c8117003c4598569042a1c742448721004612d40f6802904f6093416a85430d1e0b7410080eb0a6e0b341cd83730e1a0bcc02fc46112f5008e014827b09121c84126802305aa022c10e823300be0b14089847d0555022e24487210e8a1544014827b049a003c459802305aa085438e87090dbe150c20a847d09860b24245878b06fe0c541da89c10e1a022c1d180010c9a1b3c3df84a7094609c417280ad05e210bc155826707f201e416783110a41000631e87fb058e081c10285eb0c02007c000408b842a) (ReplayFast.packedGroup 6 0x1ebc3f487c306fa18dc36483a3072a262c0304009800e07fc0b380730f1d001e02082ab0f1e003402081ff000e002411a87450266200448b881f0bb609ec31986350c7200bc222821b0fa6074c27586530eda081c102808f012a02440b182530b7e180c00b850306b21e543de80a9006607a40e881cd039e144411082ef054d00ce018825b08ba21ea00bc133103e00bc48b863509d6081c04a8091040a058c2df85ed0bb605ec243801700ae060405b81d707420a1c1a18038802f245c31a84eb040e025404881630b7e180c12986390ca618cc0e981130062087c22e80d501a209bc43d825a80131e3c02084450f1e00340038133008222d40ff8009093a0e2413d821b0eda1bec12e867b0d0e005c2c283910a06121c01680330e8a245c31986350bb6074c275817f040a081c0b480910342034a019c21b0b0a140c1d980110436029c1ba8047035204cc48b881f0c6a02bc27580cd040a057c0258071056a07d2016c8bd0ef5005e10d81ff08ba0fec25182990b06108c18a82671126031c19c40098f1e00340038133008222d40ff81d704361db437d825d0cc6005c13d81830012161428183a1050e01f418580a70bb605ec01c836505b20e0402282028013003410d876d03fe1bec12e86b10d0e19ec326813309460a642c1802d0012245c31a84eb040e023c0678893105a0a3a016c37f0df61db4282800d03fe029c17680cf11261e544168267074a05043bd869905e625741eb8066802f086c0f785d70b9e0bec3ca877b03c6061c14d844f02e6009419782990389001e020802d0786010411e88b5000e0b540c1858508ea0294190823d0532033c0198892800f07fc020823d0f1e003445a827b000e086c3cc85850f321bec3b6849d047a128c1ae862f00c61d1402c817f00f61dec00b8795104e0c64139807f029623b203fc6e7103e02640498118802f01640bf849d060e01fc13a839d0162005c2df838509622322058c3070976024c0fe861080f70bcc03d84e505b5018e085809d0161001e11e88b506c6001c2c24017860e01fc13a87c10415001e11e836308ea00340ff849d0eda1bec031805902fe0e4403f8795029622d400b800680ff05f40f981090b8616fc02e84b1016a207a003c1ff090e1db437d805902fe01ec3bd82c1093a001c03f82be802f0d8c11e88b502da005c18581a703c607d411982150386093c09c80f5024e18ca03fc3910df61db403c817d0212170c2df82b300ba12c431d881f0cee248a003c047000e0024051804f02e6080c0ac81c50a6e07d418f813900fd01ee22e849d07f609b40a987cd02d21f042df820b0962040a031c23d0216018c15f80658402062a031c04f02e60f9a016c041005a08f445a82d508ea16140c1832105321c7c18a80a5067e0cec019c82d098e0a3c0b980c8805b01041e1827b008208f43c788b5043600b401987990b0900ce0ff800d0eda1bec02c817b03ae121c1d082870072110c01940598bb6083c09a861f0fa613ac319820509760c8a019c6fb0eda14140ff877b028209b40a9803307260e7405082530baa1f3404c823a806709b40a98063021201ec31e87fb00b100b63c780410436035c3a286fb0eda09ec11e800d0a0a22d40ff84a306ba0d8c14c879906fe00cc183802d01b601943bd81410219036e18382750df61db4047809d040e1b9c46d81470c2202cc1ce80e280cb0d8c3cc8299047a22d4032813901b60402032c3dd008e07d4098867901be0c740808105071e04f40dc824d042a0784032410d84ea09b40318153073a08ec21187cd0cfe058c071c38504d100b6051804f007a05cc083802d025204e414585db03ea0f743f3403386fe141400681ff0f2a0c64139838f01be036c0718187028200ca071c0a301c500ce3ca86fb0eda061c33c877b028e09b41798063073a0aa41368099012616fc321823b00661dc2071c04f007a05cc1de81b3005a05540ec84430515035e11e810b00fa1e6404e80b1053204ba04ec0a3013a19e2058c0e101ae0414027846e81531294257841904de07742ad85d2811704f409c806480ff0dac1a2407d86c601d2020c04104521c8203dc26d0cc61a1c086826f04a6175404c81ba80c70bcc136818d021218d430f86470ce60acc10882a507da19141a440418f1e00340ff804108d2018c13d807d00f612a425c841d040a18443e187d30c6e1b244c1819300fd01ee234808b07460e5403d82050f8613ac364898b0151022e2bd80b10bf501f6031827b011612e4254846d08d201f41ca8571015212e425484eb0bba081c20c8125049502a60c980a880fb022c0e3832503f6038c36186cf0fa618f43fd8205040e05a40b1807c81c712e4254846d08d2260c07181a3106217740b182ba834718d448b40e3909a1d144c184b90952128c23684690216109c071815f0496071403c804f0cf1038e4c181930bba02a631a861f00fd022e39e816902c6022c03dc16302d2071c236846907fe0c941d380a90d861b3c3e987fb00f6081a054c3a7014a0e443df80e30e8a094c085842700f219e405480d68163058c0b4808b8af61b0c36787d30c7a1fec103807d922e01ee23684690bd201ec108406388da11a41cf806300fa107410287c30d9215dc28e841a80fb0e7c2bd86c30d9e1b243e9863d0ff6197c49d820509761b440b1841f0b8a))) (q (q (ReplayFast.packedGroup 6 0x50c19f80cf05b90006000800f04320002001c0c702e601f2000c0030002076421b400183b2000c20687ad00221d6c00087910f5e00c400180010f2200443ad871f044e004c3d781d9081a1eb43b686fb00821d1408e80430c5e0b94026803f884e00fa021c1d900221d6c3d78003081a1eb400087910df61db402087450026010c026c07302ca017a021c1d9036201d2009c7af0006076420680110eb600043c887ad002600c637d80288027000c17080130ef607641ef82c1057200043c880110eb61c7c3d7840d0f5a1db437d815900821d1407086e306321e5401884b503da0da411f812f0c6a187c353845b05a609543de806c8063109c031401383b200043c880110eb61ebc001840d0f5a1bec014800300021e44008875b0e3e0de40ec83df044e0b840ae82fd05820ae43d7840d0f5a1db437d80410e8a0384371853501b20da4039815f029d00460ec8003058d0026033805a8007004402187ad00021e440d98003002600243ad4013802207640fc4003802206cc001877b00861eb4179800103b21e443b686fb00261d1401884a303f21d6c0f687b30c6618d431c87d303a613ac329811b0a220d8434e81d1060100c600881b300861eb40ec816302be07e4039875a8027076400981690006075c008800102b208dc04280e305ae038407b818d0e3e050408c808b028a028c07f4003854600040ec80110f221db437d8159036607e43ad804d040a12ec0ad815f038e05840a787ad0006128c30386950f6601ec31986390fa6194c107816b0061013630887c30fa618dc02687b4810b00142c2800102b20554168812e80231ebc10b875b00021e440c8876d0df6021400087910f5e085c1cf83770132025c04781f3032200043c8871f0f5e0e7c3b686fb02d2004c0dd808b00221d141b384c90d8605f43e98149041d021611f861f0c6a021402687ac810b0e7c1bb82d3127612641ea82b10d92058407c865f0a11013629780848023109c008809d071603f4027804d08de036204ec16f079502160eb8159048a0c0a037c6410169004e0eb82570025016e06d8145038900060ef821b03b201bc00080e303ae016c002815902d206840b18155030606340848201010901be0ec81d70002077c0f0815900de0a7402187ad00b60a440a689610eb5021614384a102b205a40a981ae81030b54178406f86260d941d9827300de0bc43f982a106ae02ec072405b83660002022c2d5047a020a009c18902cd000600081d90f5e01143a280130f5a0a4444f875a8027004c0ef40458002076402240138102075c0ef8159048a100406283ad0782004c14e836506260e040ab81af0406027c47d833d04e6008439780a90941011602d811d03ae05640b480d7008a034c14380d105ba14dc237820102120adc1b4809c80b704740eb8245080201160ac83ad03be020406b845f021e0a72003c0b105d500060ec805b0f5e01143d680850e8a0a443ad82930df60c840ac8169000e000436787be810b07640f4406f862a03dc0e681130579012e1b8804a80b7077c1b881d702b202040b480d7037601140c981a3039e01bc18a817107be0ebc042838f00b6045c171815c83d3075c0c9c15902d2035c0dd81930896073c07b825e821f043c1c041e18102077e38f81dd8432003a0d0c15902d2035c18a82dd01c6054a006c2010019016602c8324801f003c3c7406f86e20564052830903560edc29a852d05ba01bc0e781a10609076610b803281a705a40ac816301a6125c0588368839f034c09c8108839b15b40c540078482001a0e5c265000d012613180068083010402440eb81d6001a062c0c5000d02ae0558006838f0b2c003400180820002007c00f000d070e47b800681030204003407780ee001a00ec01d000d03ce07980068377130c00340bd817a001a0dcc3f5000d06d61a380068367115c00341b183be001a00dc041003502b605680068353131400341a38916001a0d0c47b000d005600a80068107020c0034199936a001a0c9c451000d06363cb80068317123400341878792001a0c1c3d9000d0016002800680430084003417d808216f20a1c143000d05de24280068243048400341759116001a0b7c34b000d05a61fe800682cf114c003416386a6001a0acc39b000d055621f800682a710ec003414f887a001a0a6c441000d050622a800682730b24003413187d2001a097c8e7000d049e47a800681df03bc003406f80de001a092c69f000d0466377800682271ea4003410d8666001a084c261000d041e2388006820710e400340f59112001a071c4d3000d0376156800681b712ac00340d79122001a06ac37b000d034e218800681a305bc00340cf82ee001a064c477000d031e1418006816b010413b40b389ae001a058c285000d02a62158006814f0a24003409d885a001a049c42f000d01fe219800680fb10d4003407b80821192038c40b000d01a6204800680cf05d4003405988f2001a02bc27f000d014623f8006809706ac1ad404580d2001a020c415000d00fe0cc809d0023041c0808051009e0374070862f0cf215ac0084039816612fa019c03f0f1d001e003802f807e216a00bc1710299001e1488006801307b42e74007801208343c78007064a053c0ff400d823a037429b822b045e091c24f81b0801307fc00680070f1e00240e3846908da) (ReplayFast.packedGroup 6 0x22c31a861f0022057c10286190f861f84364800f012d004642d80310a5e065c0f1824e801b00c401a8067037604c40fd80d504ce00dc04381bd037d002642d803503ba1db437d8831040e18d43e180550d92099c4c185770af604c42a684bd00c1000e02c81dd0f5a00d43b686fb0006051c004877b002201ec03981fb000e00b400e817d084e1332004c00301a200bc0ee80eb002e0d0c029807102961db437d809300ce02f4045831904e6187c4ca85368007002442d802f0686014c018814b006a0774001815f0376063410284c900760c6c3e18745005609f4006820101e20232004c02f02960774011877b0022019c0dd813103f60024040825f038201e401b8033032d004642d803503ba01ec01680730eda1bec04586350c3e19cc49d82d305ea03e42df803d041d0026033813103f60042001c02f0686014c018814b03ba1db437d812701d618bc18c827300de0d5c33c8045008e000c0fb808b032e187c02b4007800e0022007c013001d00fe01f81de812f22ec00740418082003a04ac22703bd00a6014800e8123046c007408b847e003a044c5cf001d00061678000810f0cb40074085893a0002040c007028901fe14883f6806f00dc000407d853e000203dc377001d01ae035800080f30cac0ef40778976003a03ac801001d01ce0f9800e80df23ec0ef406d8a12003a031c00f045a000202fc20b001d016e0db800e80af1ba40ef4027801e009c00040558ba2003a029c82703bd013e2018000809b0e74007404b8726003a024c307001d011e05d81de808b03040ef40438302000201ec17f000100ee05c81de806b0e7c00740338196077a018c04703bd00b604c800e805703340ef402588920002011c2970001008614a8000803f1184000401d812e003a005c427009e05dc005401b829601a402880f5012603440158049001900660ef8101020a04f417f80dd00a5005613983190dc5000e03380c9000500460ef8001037600f40128429032d003e13d8007801e0a440198007086d003e14881df03ba1d6c3b686fb0f5e004404780a50032003a008c2910002077c0ee875b0f5e003c3b686fb000e0dc400881ed096a127400a8079062e1fcc18483910256006440e87c3012a054411c401580020a440ef8033000e07743ad87af001e00440908297026e227c3a2811d096a07b428283b706e2063400a801b01de0b741c881ab021a0a3401e881d01d2126c09480888037000414881df0a6a14c4019800702420a5c09b8371023e04ec00d801d05d2063c0438035024608c200ec1df000e0edc1b88109051a0d0200dc1df0a62001c1db809300fe0154084401583be0a44019800706e2077418480ab022603a43178679137e06b412480e680230a440ef800103ba1d6c3d7800f0eda1bec019800706e2005418b8309033204ac14b877b0f86189c008813708c208140118794802b0a440ef8001000e0edc0ee81b106e2015c3d7800f006619e40e58147003a05b40818031052e1dec00b862f08b604dc185879509c60a540088309009614d43a2819b0aa20be40bd8693088d004614881dd0eb61ebc3b686fb025600643e18095012205f4102400f800e07740cf87ac800f077c000829103ba1d6c00781330022006c0f680070f5e00143b6832102421dec17b846105e618dc31c863b0c92194c33b851311e200b427284a3096e0e441cb8585014207ac32080150522077c01981dd06421e544c982ed0296062a007c1df000200440ee800706420db4052800f0ef61ebc0408795052a006c3b686fb003e0a440ee87b30eb5007e31986350cca13ac026401b8522077400387af0eb601143b686fb000204cc48b85db0c6a05fc2758205040e007c048817c80230a440ee80070f5e00cc155400783be0a44008875b0df61db4003808f014a00662088206800f0a4400081df0eb61db437d80110ade0c8409082970ef6118417980190f2a1d9c00d80070041006e25a81ed11950066000829508c21274179833106a2006c36186cf0d921994344863d0ff619241588207040a25bc07c830f003200ec2df401b80020bcc23084a712fe079c050824f0c8218dc324801a80430a4400081df0376048414b803306421e544c9836506b2052c02d8113067a0694166832b04b2097c0d8862f03ea069c08380fb0381005600082f3002900460ef8011011e0294148875d0eb5001e14881df00660c843ca899306ca001a008c32500be018c00881330df61db402c827d0f8618841038205012a02440af816102a2070c3e0804306fe03b40ea82c3022a0792008c1df0002017c031802f064a0c8400886fb0eda1dec02c80210f2a0a5403686c30d9e19943fd804d840a0134103406d83922094198827100c217ac31986350cca13ac102820702ca0c3c04d40218002077c008829702960c4c1b281130656069419e81cb0042097a031c05f064a019c031813300b202b409882930062029c3a2867900ee02bc40f406383be0c940338059026206ec01880a70386024c33c80430a66069406f80c30619017e148875a80b7052c3fc4057814e21b40d4404d861e09e2010c0d10041001e0a58359017e0cf41c38006808702f4084807c806301c40b68092801306ec19280590011005614a801a8027076c03781788023032402b8375014a04940ba86ab130a0052007c18700ae)) (q (ReplayFast.packedGroup 4 0x774004876d0df600343ca80110e8a1ecc31986350c761f4c0e984eb0cee083c108807705be00f4021803906c21f0402f82088023216c0ee800d0f2a001c004805103da0224001801107221e642c1806901ea024c133815f012e1fd4102401190b6001c0ee800903da02240018237001a01f428280050b0a038c05980e10032023c1e9400d90b6001c0ee800903da02240018343001e00343a2400f90b6001c0ee80090eda1bec3d986330c6a18ec3e981d309d619dc107821100ee0b7c01e80430f8216fc1b085ed0962017c05b811502220fc4111821f05de156c0ce400d805e08dc00587990b06006a005c02f046e00142c280e301c20052004c85b00060774004813300e900260dd81b5047a020c3cc80f30272014404081950389001e01782ab0007216c0ee876d0df61ebc0018007005201043a28009011618d43d94009805e047404a810b084e00fc17082e50c5e01940dc800b0cf1001e01782250007000c0ee850500fd000e0ee87af03ba1eb402c8009011e000c3ca800d10b600bc02481dd0f5a002400e802d006a1db437d877b00420d44003808b0c6a1a2c333867305a60d3c17a8039030a013c01e86a30d6600942a683da800f00d409881fb000e099c21380870e8900360ee87950092002400e802d006a1db437d82a3001a) (ReplayFast.packedGroup 3 0x5e000c21b885b000e077437d8009001a1dec0028745001e1ecc01086330c6a18dc332868909d6192446f8077004e0002002c85b03ba001c006877b010a0bcc00481ed0eda1bec0058795009200841a8800500e60fac334813507a201740318090800b216c0ee800d0ef6002c3ca8021000e00240f68089000608dc00f80050eda1bec1c8804b009a161425188f10d4a1ac4344863d00d60182005c85b03ba001c006877b010a00240f6808900061db437d834300160e443cc807307d6121c0968135096204fc02e85f1012202dc30886190fa61f84109805b007a01b2006c85b000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485736 : (runProg 6 (evenMask 217) (s2485736,get4 s2485736 0) p2485736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h26 h27 h30 h31 h44 h58 h59 h60 h64 h84 h92 h122 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2485736 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z1280 121),(R u57 Z2499 57),Z3491⟩,⟨(R u1 Z398 1),Z1753,(R u84 Z2692 84),Z3776⟩,⟨Z701,Z2060,Z2856,(R Z3939 u12 12)⟩,⟨(R u27 Z935 27),(R u37 Z2278 37),Z3193,Z4123⟩⟩,⟨⟨Z61,(R (R (R Z1469 u25 25) u30 30) u31 31),Z2560,Z3575⟩,⟨Z473,Z1817,Z2748,Z3824⟩,⟨(R u71 Z746 71),Z2117,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),(R Z3958 u12 12)⟩,⟨(R Z1046 u5 5),Z2342,(R u128 Z3296 128),(R Z4155 u60 60)⟩⟩,⟨⟨(R u84 Z183 84),(R Z1552 u90 90),(R Z2615 u59 59),Z3635⟩,⟨(R u92 Z578 92),(R u101 Z1901 101),Z2780,Z3868⟩,⟨Z797,(R Z2169 u122 122),(R u121 Z3039 121),Z4015⟩,⟨Z1125,Z2371,Z3321,Z1125⟩⟩,⟨⟨(R u71 Z331 71),(R u101 (R u65 Z1698 65) 101),Z2653,Z3713⟩,⟨Z635,(R u37 (R u7 Z1974 7) 37),Z2803,(R Z3896 u12 12)⟩,⟨(R u26 Z869 26),Z2251,(R u121 Z3137 121),Z4080⟩,⟨Z1177,Z2414,Z3385,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u121 Z2519 121),Z3506⟩,⟨(R u65 Z427 65),Z1758,(R u37 Z2703 37),Z3784⟩,⟨Z705,(R u57 Z2070 57),Z2869,(R Z3946 u12 12)⟩,⟨(R u84 Z950 84),(R u101 Z2307 101),(R (R Z3232 u59 59) u64 64),Z4129⟩⟩,⟨⟨(R u65 Z70 65),Z1495,(R Z2567 u58 58),Z3589⟩,⟨Z484,Z1865,Z2758,Z3828⟩,⟨Z758,(R (R Z2140 u44 44) u58 58),(R u121 Z2938 121),Z3971⟩,⟨Z1058,Z2346,(R u128 Z3302 128),Z4160⟩⟩,⟨⟨Z261,Z1595,(R Z2620 u59 59),Z3654⟩,⟨(R u92 Z591 92),(R u37 Z1910 37),Z2786,Z3876⟩,⟨(R u1 Z814 1),Z2188,Z3105,Z4066⟩,⟨(R u7 Z1132 7),Z2375,Z3326,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1723,Z2675,Z3719⟩,⟨Z652,(R u101 (R u71 Z2000 71) 101),Z2811,Z3914⟩,⟨(R u26 Z884 26),Z2257,(R u121 Z3144 121),Z4095⟩,⟨Z1191,Z2435,Z3412,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59),(R u121 Z2532 121),Z3563⟩,⟨(R u26 Z446 26),Z1763,(R u37 Z2714 37),Z3791⟩,⟨(R u7 Z716 7),Z2086,(R Z2883 u64 64),(R Z3950 u12 12)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2329,(R u128 Z3245 128),(R Z4137 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1499,(R Z2591 u122 122),Z3613⟩,⟨(R u27 Z505 27),Z1869,Z2766,Z3832⟩,⟨Z773,Z2145,(R u121 Z2942 121),Z4005⟩,⟨(R Z1072 u69 69),Z2359,(R u128 Z3306 128),(R Z4166 u60 60)⟩⟩,⟨⟨Z293,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2642,Z3665⟩,⟨Z602,(R u101 Z1936 101),Z2792,Z3880⟩,⟨(R u1 Z827 1),(R (R Z2195 u44 44) u59 59),(R u57 Z3112 57),Z4071⟩,⟨(R u7 Z1148 7),Z2383,Z3333,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z362 71),Z1729,Z2681,Z3758⟩,⟨Z681,Z2026,Z2829,Z3923⟩,⟨Z897,Z2262,Z3166,Z4100⟩,⟨Z1202,(R Z2459 u64 64),Z3427,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 (R u84 Z1438 84) 92),Z2548,Z3569⟩,⟨(R u26 Z460 26),Z1791,(R u101 Z2732 101),Z3816⟩,⟨(R u71 Z736 71),(R u121 Z2102 121),Z2908,(R Z3954 u12 12)⟩,⟨Z1023,Z2335,(R u128 Z3292 128),Z4148⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1541,Z2601,Z3617⟩,⟨Z523,(R u101 Z1891 101),Z2770,Z3841⟩,⟨Z785,(R Z2164 u122 122),(R u121 Z3027 121),Z4010⟩,⟨Z1112,Z2366,(R u128 Z3315 128),Z1112⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u1 Z1672 1) 37),Z2646,Z3701⟩,⟨Z628,(R u101 Z1941 101),Z2797,Z3884⟩,⟨(R u65 Z853 65),Z2220,(R u57 Z3123 57),Z4075⟩,⟨(R u71 Z1171 71),Z2392,Z3339,(R u71 Z1171 71)⟩⟩,⟨⟨Z387,Z1737,(R u84 Z2686 84),Z3763⟩,⟨Z694,Z2031,Z2837,Z3932⟩,⟨Z909,Z2267,(R (R Z3183 u30 30) u58 58),Z4110⟩,⟨(R u84 Z1220 84),Z2488,Z3445,(R u84 Z1220 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1282 u90 90) u91 91),(R u57 Z2503 57),Z3500⟩,⟨(R u65 Z415 65),Z1754,(R u84 Z2693 84),Z3778⟩,⟨Z702,Z2061,Z2857,(R Z3941 u12 12)⟩,⟨(R Z940 u20 20),(R u37 Z2285 37),(R u128 Z3198 128),Z4125⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1470 u25 25) u30 30) u31 31),(R Z2562 u58 58),Z3577⟩,⟨Z477,Z1818,Z2753,Z3825⟩,⟨(R u71 Z748 71),Z2124,(R u121 Z2935 121),(R Z3959 u12 12)⟩,⟨Z1051,Z2343,(R u128 Z3298 128),Z4156⟩⟩,⟨⟨(R u84 Z184 84),Z1581,(R Z2616 u59 59),Z3644⟩,⟨(R u92 Z582 92),(R u101 (R Z1904 u69 69) 101),Z2781,Z3873⟩,⟨Z802,Z2170,(R u128 (R u92 Z3085 92) 128),Z4016⟩,⟨Z1127,Z2372,Z3322,Z1127⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u65 Z1703 65) 101),Z2659,Z3715⟩,⟨Z644,(R u101 (R u71 Z1988 71) 101),Z2806,Z3898⟩,⟨(R u26 Z873 26),Z2252,(R u121 Z3138 121),Z4086⟩,⟨Z1182,Z2420,Z3386,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),(R u121 Z2523 121),Z3524⟩,⟨(R u65 Z430 65),Z1759,(R u37 Z2706 37),Z3786⟩,⟨(R u7 Z707 7),(R u57 Z2074 57),Z2878,(R Z3947 u12 12)⟩,⟨(R Z969 u91 91),(R u101 Z2311 101),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4131⟩⟩,⟨⟨(R u65 Z71 65),Z1496,Z2586,Z3591⟩,⟨(R Z487 u90 90),Z1866,Z2762,Z3829⟩,⟨Z761,(R (R Z2141 u44 44) u58 58),(R u121 Z2939 121),Z3976⟩,⟨Z1060,Z2348,(R u128 Z3303 128),Z4161⟩⟩,⟨⟨Z284,(R Z1604 u91 91),Z2627,Z3658⟩,⟨(R u92 Z592 92),(R u37 Z1913 37),Z2788,Z3877⟩,⟨(R u1 Z817 1),(R (R Z2191 u44 44) u59 59),(R u57 Z3106 57),Z4068⟩,⟨(R u7 Z1135 7),Z2376,Z3327,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1724,Z2676,Z3722⟩,⟨Z653,Z2011,Z2813,Z3916⟩,⟨(R Z887 u20 20),Z2258,(R u121 Z3149 121),Z4096⟩,⟨Z1196,Z2439,Z3415,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2537,Z3564⟩,⟨(R u26 Z450 26),Z1765,(R u37 Z2716 37),Z3792⟩,⟨(R u7 Z720 7),(R u121 Z2093 121),(R Z2884 u64 64),(R Z3951 u12 12)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2330,(R u128 Z3246 128),Z4141⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1534,(R Z2592 u122 122),Z3614⟩,⟨(R u27 Z509 27),Z1870,Z2767,Z3833⟩,⟨Z774,Z2148,(R u121 Z2943 121),Z4007⟩,⟨(R Z1075 u69 69),Z2361,(R u128 Z3307 128),(R Z1075 u69 69)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2643,Z3668⟩,⟨Z605,(R u101 Z1937 101),Z2793,Z3881⟩,⟨(R u65 Z847 65),Z2217,(R u57 Z3116 57),Z4072⟩,⟨(R u71 Z1163 71),Z2385,Z3334,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1731,(R u84 Z2682 84),Z3759⟩,⟨Z682,Z2028,Z2830,Z3924⟩,⟨(R u84 Z902 84),Z2263,(R (R Z3179 u58 58) u64 64),Z4106⟩,⟨(R Z1205 u20 20),(R (R Z2460 u44 44) u64 64),Z3428,(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 (R u84 Z1440 84) 92),Z2553,Z3570⟩,⟨(R Z462 u12 12),Z1799,(R u101 Z2736 101),Z3820⟩,⟨(R u71 Z739 71),(R u121 Z2106 121),(R u57 Z2923 57),(R Z3955 u12 12)⟩,⟨Z1025,Z2339,(R u128 Z3293 128),(R Z4150 u60 60)⟩⟩,⟨⟨Z154,Z1542,Z2607,Z3618⟩,⟨Z526,(R u101 Z1892 101),Z2771,Z3854⟩,⟨Z791,(R Z2166 u122 122),(R u121 Z3028 121),Z4011⟩,⟨Z1121,Z2367,(R u128 Z3316 128),Z1121⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1677 1) 37),Z2647,Z3707⟩,⟨Z629,(R u37 (R u7 Z1962 7) 37),Z2798,Z3885⟩,⟨(R u65 Z856 65),Z2221,(R u57 Z3124 57),(R Z4076 u60 60)⟩,⟨(R u71 Z1172 71),Z2404,Z3341,(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1750,Z2687,Z3764⟩,⟨Z698,Z2054,Z2843,(R Z3933 u60 60)⟩,⟨Z917,Z2269,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4111 u60 60)⟩,⟨(R u84 Z1221 84),(R u57 Z2490 57),Z3449,(R u84 Z1221 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2511,Z3501⟩,⟨(R u65 Z418 65),Z1755,Z2694,Z3780⟩,⟨Z703,Z2064,Z2859,(R Z3944 u12 12)⟩,⟨(R u84 Z944 84),(R u37 Z2291 37),(R Z3209 u122 122),(R Z4126 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),Z1490,(R Z2563 u58 58),Z3578⟩,⟨Z479,(R Z1839 u44 44),Z2754,Z3826⟩,⟨(R u71 Z749 71),Z2135,(R u121 Z2936 121),Z3967⟩,⟨Z1054,Z2344,(R u128 Z3300 128),Z4157⟩⟩,⟨⟨(R u84 Z186 84),Z1582,(R Z2618 u59 59),Z3645⟩,⟨(R u92 Z586 92),Z1905,Z2783,Z3874⟩,⟨Z809,Z2183,(R u128 (R u92 Z3096 92) 128),(R Z4062 u60 60)⟩,⟨Z1128,Z2373,Z3323,Z1128⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1704 65) 101),(R (R Z2671 u20 20) u60 60),Z3716⟩,⟨(R Z646 u69 69),(R u101 (R u71 Z1997 71) 101),Z2807,Z3909⟩,⟨(R u26 Z881 26),Z2253,(R u121 Z3142 121),Z4088⟩,⟨Z1184,Z2427,Z3388,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2525 121),Z3525⟩,⟨Z436,Z1760,(R u37 Z2710 37),Z3787⟩,⟨(R u7 Z710 7),(R u57 Z2076 57),(R Z2880 u64 64),(R Z3948 u12 12)⟩,⟨(R u92 (R u84 Z998 84) 92),(R u101 Z2317 101),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4132⟩⟩,⟨⟨Z87,Z1497,(R Z2588 u122 122),Z3593⟩,⟨(R Z490 u90 90),Z1867,Z2764,Z3830⟩,⟨Z768,(R Z2142 u58 58),(R u121 Z2940 121),(R Z3977 u60 60)⟩,⟨Z1067,Z2349,(R u128 Z3304 128),(R Z4162 u60 60)⟩⟩,⟨⟨Z287,Z1606,Z2639,Z3660⟩,⟨Z594,Z1931,Z2790,Z3878⟩,⟨(R u1 Z821 1),(R (R Z2193 u44 44) u59 59),(R u57 Z3110 57),Z4069⟩,⟨(R u7 Z1139 7),Z2379,Z3328,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1726,(R u84 Z2677 84),Z3756⟩,⟨Z665,Z2023,Z2815,Z3920⟩,⟨(R u84 Z891 84),Z2259,(R u121 Z3150 121),(R Z4097 u60 60)⟩,⟨Z1197,(R (R Z2456 u44 44) u64 64),Z3424,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R u27 (R Z1367 u25 25) 27) u31 31) u59 59),Z2541,Z3566⟩,⟨(R u26 Z457 26),Z1773,Z2722,Z3799⟩,⟨(R u7 Z723 7),(R u121 Z2096 121),(R Z2885 u64 64),(R Z3952 u12 12)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2332,(R u128 Z3247 128),(R Z4144 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1535,(R Z2593 u122 122),Z3615⟩,⟨(R u27 Z512 27),(R u37 (R Z1888 u5 5) 37),Z2768,Z3835⟩,⟨Z778,Z2152,(R u121 Z2944 121),Z4008⟩,⟨Z1076,Z2362,(R u128 Z3309 128),Z1076⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2644,Z3670⟩,⟨Z609,(R u101 Z1938 101),Z2794,Z3882⟩,⟨(R u65 Z849 65),Z2218,(R u57 Z3117 57),Z4073⟩,⟨(R u71 Z1167 71),Z2388,Z3335,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1732,(R u84 Z2683 84),Z3760⟩,⟨Z687,Z2029,Z2832,Z3928⟩,⟨(R u84 Z903 84),Z2264,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4108⟩,⟨(R u84 Z1209 84),(R (R Z2461 u44 44) u64 64),Z3430,(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1447,Z2554,Z3572⟩,⟨Z467,Z1813,(R u101 Z2742 101),Z3821⟩,⟨(R u71 Z742 71),(R u121 Z2109 121),(R u57 Z2924 57),(R Z3956 u12 12)⟩,⟨Z1028,Z2340,(R u128 Z3294 128),Z4153⟩⟩,⟨⟨(R u84 Z181 84),Z1546,Z2610,Z3619⟩,⟨(R Z540 u91 91),(R u101 Z1898 101),Z2773,Z3861⟩,⟨Z795,(R Z2167 u122 122),(R u121 Z3036 121),Z4012⟩,⟨Z1123,Z2368,Z3317,Z1123⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u1 Z1678 1) 37),Z2648,Z3708⟩,⟨Z631,(R u37 (R u7 Z1971 7) 37),Z2799,Z3886⟩,⟨Z859,Z2222,(R u121 Z3132 121),Z4077⟩,⟨(R u71 Z1174 71),Z2409,Z3382,(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z392 1),Z1751,(R u84 Z2688 84),Z3774⟩,⟨Z699,Z2055,Z2845,(R Z3934 u60 60)⟩,⟨(R u27 Z928 27),Z2270,(R u128 Z3188 128),Z4115⟩,⟨(R u84 Z1227 84),(R u57 Z2493 57),Z3469,(R u84 Z1227 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u121 Z2516 121),Z3505⟩,⟨(R u65 Z424 65),Z1757,Z2700,Z3783⟩,⟨Z704,(R u57 Z2067 57),Z2866,(R Z3945 u12 12)⟩,⟨(R u84 Z947 84),(R u101 Z2304 101),Z3211,(R Z4127 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),Z1494,(R Z2565 u58 58),Z3579⟩,⟨Z481,(R Z1843 u44 44),Z2755,Z3827⟩,⟨Z754,(R (R Z2138 u44 44) u58 58),(R u121 Z2937 121),Z3970⟩,⟨Z1056,Z2345,(R u128 Z3301 128),(R Z4159 u60 60)⟩⟩,⟨⟨(R u84 Z187 84),Z1594,(R Z2619 u59 59),Z3653⟩,⟨(R u92 Z588 92),(R u37 Z1907 37),Z2784,Z3875⟩,⟨Z811,Z2185,(R u128 (R u92 Z3097 92) 128),Z4065⟩,⟨Z1129,Z2374,Z3325,Z1129⟩⟩,⟨⟨(R u7 Z340 7),Z1712,Z2674,Z3718⟩,⟨(R Z647 u69 69),(R u101 (R u71 Z1999 71) 101),Z2808,Z3910⟩,⟨(R u26 Z882 26),Z2256,(R u121 Z3143 121),Z4092⟩,⟨Z1186,Z2432,Z3390,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59),(R u121 Z2529 121),Z3550⟩,⟨Z440,Z1761,(R u37 Z2712 37),Z3789⟩,⟨(R u7 Z714 7),(R u57 Z2080 57),(R Z2881 u64 64),(R Z3949 u12 12)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2325,(R (R (R Z3236 u31 31) u59 59) u64 64),Z4135⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1498,(R Z2589 u122 122),Z3596⟩,⟨Z493,Z1868,Z2765,Z3831⟩,⟨Z772,(R (R Z2143 u44 44) u58 58),(R u121 Z2941 121),Z4002⟩,⟨(R Z1070 u69 69),Z2356,(R u128 Z3305 128),(R Z4165 u60 60)⟩⟩,⟨⟨Z290,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2641,Z3663⟩,⟨Z599,(R u101 Z1934 101),Z2791,Z3879⟩,⟨(R u1 Z823 1),(R (R Z2194 u44 44) u59 59),(R u57 Z3111 57),Z4070⟩,⟨(R u7 Z1141 7),Z2382,Z3331,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1727,(R u84 Z2680 84),Z3757⟩,⟨Z679,Z2025,Z2817,Z3922⟩,⟨(R u84 Z894 84),Z2260,Z3158,(R Z4098 u60 60)⟩,⟨Z1198,(R (R Z2458 u44 44) u64 64),Z3425,Z1198⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 (R u84 Z1437 84) 92),Z2545,Z3568⟩,⟨(R u26 Z459 26),Z1788,(R u101 Z2729 101),Z3803⟩,⟨(R u71 Z733 71),(R u121 Z2100 121),(R u128 Z2900 128),(R Z3953 u12 12)⟩,⟨(R u84 Z1019 84),Z2333,(R u128 Z3291 128),Z4147⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1536,Z2594,Z3616⟩,⟨(R Z515 u12 12),(R u101 Z1890 101),Z2769,Z3837⟩,⟨(R Z780 u12 12),Z2154,(R (R u121 Z2945 121) u122 122),Z4009⟩,⟨Z1080,Z2365,(R u128 Z3310 128),Z1080⟩⟩,⟨⟨(R u7 Z314 7),(R u37 (R u1 Z1666 1) 37),Z2645,Z3672⟩,⟨(R Z621 u5 5),(R u101 Z1939 101),Z2796,Z3883⟩,⟨(R u65 Z851 65),Z2219,(R u57 Z3118 57),Z4074⟩,⟨(R u71 Z1169 71),Z2389,Z3337,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1735,Z2685,Z3762⟩,⟨Z689,Z2030,Z2833,Z3931⟩,⟨(R u84 Z906 84),Z2265,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4109⟩,⟨(R u84 Z1215 84),Z2483,Z3443,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1468 u25 25) u30 30) u31 31),Z2557,Z3574⟩,⟨Z470,Z1814,(R u101 Z2745 101),Z3823⟩,⟨(R u71 Z745 71),Z2112,(R u57 Z2926 57),(R (R Z3957 u12 12) u60 60)⟩,⟨Z1032,Z2341,(R u128 Z3295 128),Z4154⟩⟩,⟨⟨Z182,(R Z1547 u90 90),Z2613,Z3620⟩,⟨(R Z545 u91 91),(R u101 Z1899 101),Z2776,Z3866⟩,⟨Z796,(R Z2168 u122 122),(R u121 Z3037 121),(R Z4014 u60 60)⟩,⟨Z1124,Z2370,Z3319,Z1124⟩⟩,⟨⟨(R u71 Z327 71),(R u101 (R u65 Z1692 65) 101),Z2650,Z3710⟩,⟨Z632,(R u37 (R u7 Z1973 7) 37),Z2802,(R Z3895 u12 12)⟩,⟨Z864,Z2250,(R u121 Z3136 121),Z4078⟩,⟨(R u71 Z1175 71),Z2411,Z3384,(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z396 1),Z1752,(R u84 Z2689 84),Z3775⟩,⟨Z700,Z2058,Z2850,Z3936⟩,⟨(R u27 Z932 27),Z2276,Z3192,Z4121⟩,⟨(R u121 Z1279 121),(R u57 Z2497 57),Z3488,(R u121 Z1279 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485736 ok2485736)
