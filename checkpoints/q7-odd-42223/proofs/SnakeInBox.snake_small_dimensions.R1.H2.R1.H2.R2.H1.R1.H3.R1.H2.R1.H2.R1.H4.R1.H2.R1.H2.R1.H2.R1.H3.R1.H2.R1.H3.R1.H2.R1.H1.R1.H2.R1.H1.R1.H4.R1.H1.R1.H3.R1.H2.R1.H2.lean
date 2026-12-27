import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2285773 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123157516910646) (lf 155653) (lf 155653)) (lf 6644097059) (lf 8486466157489704943750) (lf 69826438324271)) (node (lf 112711552868493) (lf 6789194545579406164104) (lf 1958095) (lf 2089087)) (node (lf 17044108140563) (lf 35737416605737) (lf 6241869909) (lf 3309867)) (node (lf 88521223397517) (lf 4501284809600976371738) (lf 6644342821) (lf 15436144742))) (node (node (node (lf 4630585349) (lf 13893107776) (lf 4630585349) (lf 4630585349)) (lf 11342749859) (lf 128107668906181) (lf 17248936169)) (node (lf 1433745) (lf 129204361732267) (lf 6107603027) (lf 17248821441)) (node (lf 100615985488019) (lf 11879686289) (lf 69825498701855) (lf 3277119)) (node (lf 4228128799) (lf 69823350956063) (lf 4353927053985891008550) (lf 139648178307096))) (node (node (node (lf 1237127) (lf 13422461000) (lf 1237127) (lf 1237127)) (lf 10846928735012546469922) (lf 1925325) (lf 974899)) (node (lf 5436219409) (lf 97318390292645) (lf 52232641372183) (lf 3162383)) (node (lf 88520954929289) (lf 1499191) (lf 9371954918370892693662) (lf 3211601)) (node (lf 35736342749209) (lf 106115288670369) (lf 7047028777) (lf 100066832859176))) (node (node (node (lf 110511187370117) (lf 15033172052) (lf 110511187370117) (lf 110511187370117)) (lf 8486322024707295297670) (lf 14027432077) (lf 7986798647)) (node (lf 10403094675) (lf 4228259887) (lf 123159866687688) (lf 3277083)) (node (lf 1269787) (lf 12953526455) (lf 141302345474209) (lf 3187075)) (node (lf 88521223381137) (lf 4899512325) (lf 15906726059) (lf 109962706092076)))) (node (node (node (node (lf 1204357) (lf 13087752250) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 44535120453641) (lf 16040943847)) (node (lf 112711552966797) (lf 8560118009301034123400) (lf 53331750363153) (lf 572024230805094462)) (node (lf 47830836387863) (lf 11215908654132681342992) (lf 6241820749) (lf 3309873)) (node (lf 121506572230797) (lf 12550750362) (lf 57181181870116) (lf 94568200896536))) (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (lf 11342749829) (lf 7969930299079227113608) (lf 17248919785)) (node (lf 1433759) (lf 102816082649251) (lf 12470404365078758055954) (lf 3195139)) (node (lf 7895918115861830975622) (lf 12953460881) (lf 69825364418591) (lf 3227973)) (node (lf 4228112407) (lf 69823216705583) (lf 127558852591782) (lf 12483526714))) (node (node (node (lf 22541666164741) (lf 139651399532616) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 1925339) (lf 811091)) (node (lf 11879456905) (lf 130303739125925) (lf 531476438915268630) (lf 3293455)) (node (lf 88520954912905) (lf 34638307581975) (lf 53332689952801) (lf 3227987)) (node (lf 53328528744465) (lf 106115221553312) (lf 128108608430249) (lf 109962437656616))) (node (node (node (lf 110512261177481) (lf 126458199326806) (lf 110512261177481) (lf 110512261177481)) (lf 26940786647049) (lf 15906611405) (lf 1007707)) (node (lf 46730922074131) (lf 4228243495) (lf 1794139) (lf 3244321)) (node (lf 87421711769747) (lf 106115288719513) (lf 8302034753247350751392) (lf 11275395112)) (node (lf 123705863938193) (lf 112713432342661) (lf 893035) (lf 117659287601196)))) (node (node (node (node (lf 1335431) (lf 12482936890) (lf 1335431) (lf 1335431)) (lf 24741763391523) (lf 468414498119122952) (lf 16040911023)) (node (lf 385041) (lf 58826892337187) (lf 123709085556881) (lf 140754603065566)) (node (lf 10256632915856673923090) (lf 106114751783081) (lf 123160135155868) (lf 3309875)) (node (lf 121506572181645) (lf 532525) (lf 61029942616135) (lf 13087473688))) (node (node (node (lf 10000375941) (lf 1695939) (lf 10000375941) (lf 10000375941)) (lf 25841275035683) (lf 8560262142083443753096) (lf 1153052362330144944)) (node (lf 1187857) (lf 1053944579064430763) (lf 51132995510293) (lf 3285391)) (node (lf 18143619768329) (lf 3691405331) (lf 140202833862875) (lf 3342663)) (node (lf 10805829787) (lf 96114251527134608856825886) (lf 860263) (lf 1278031))) (node (node (node (lf 40133852274697) (lf 14362992726) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 6241787981) (lf 1040503)) (node (lf 1204243) (lf 792728653582860428) (lf 122060287959190) (lf 3227925)) (node (lf 119309428072601) (lf 531454995955236886) (lf 53332622835744) (lf 3277151)) (node (lf 10625756950164884619280) (lf 1153027619828400288) (lf 7449976939) (lf 117659019165736))) (node (node (node (lf 7379454313395251101828) (lf 139653412798566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 468400752277356552) (lf 1695823) (lf 8523833403)) (node (lf 10268876947) (lf 16040468655) (lf 4501428942933745877018) (lf 3178789)) (node (lf 120407060603027) (lf 12416524441) (lf 9445746396616225063072) (lf 12886007872)) (node (lf 123708011454617) (lf 1630279) (lf 892973) (lf 102266795671606)))) (node (node (node (node (lf 873787397950718084) (lf 139650460008506) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020234789) (lf 119311039013063) (lf 140203773452463)) (node (lf 647215) (lf 10994736881380318609451) (lf 14027399313) (lf 17114710238)) (node (lf 118207768879251) (lf 97318390276241) (lf 69825498701915) (lf 3309885)) (node (lf 990878240020267148) (lf 35738356211759) (lf 4353927054535982596166) (lf 10201235480))) (node (node (node (lf 13221666949) (lf 15436636262) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 1486246157188972620) (lf 1153051262549885104)) (node (lf 3288473609) (lf 3288703013) (lf 414377900465750036) (lf 3178761)) (node (lf 17593863946248) (lf 12416491669) (lf 140202833862815) (lf 3260747)) (node (lf 14966579355) (lf 4362592305) (lf 7047274537) (lf 15033663584))) (node (node (node (lf 9740205143287027277828) (lf 15436734566) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127005875364007) (lf 7315628109) (lf 8523800679)) (node (lf 3422740499) (lf 1062946280693858444) (lf 123709622509769) (lf 3277079)) (node (lf 7969822190145161576596) (lf 12349530262) (lf 123710025179297) (lf 3285391)) (node (lf 123705863954589) (lf 1613893) (lf 7449960491) (lf 100067101294636))) (node (node (lf 86321394720901) (lf 101716168335497) (lf 909391) (lf 1007725)) (node (lf 10268876933) (lf 1071953480082866342) (lf 122060556427418) (lf 3227943)) (node (lf 120409073868947) (lf 4228341811) (lf 7181492323) (lf 1695879)) (node (lf 2617548835) (lf 1468229559387799623) (lf 130307833036972) (lf 12214460470))))) (node (node (node (node (node (lf 286725) (lf 126456051843126) (lf 286725) (lf 286725)) (lf 3422904355) (lf 1646665) (lf 69826438291503)) (node (lf 95118293049477) (lf 8560118009301034123428) (lf 1712209) (lf 69827243663423)) (node (lf 30238247673875) (lf 26941055115281) (lf 53332555767885) (lf 3326251)) (node (lf 121506840682651) (lf 12550750362) (lf 7315431461) (lf 17046757502))) (node (node (node (lf 2483200005) (lf 12885590080) (lf 2483200005) (lf 2483200005)) (lf 11611185315) (lf 128107668971721) (lf 17248936145)) (node (lf 1695889) (lf 102815948431523) (lf 5704933395) (lf 141304291655872)) (node (lf 118209782145171) (lf 106114751733905) (lf 69825364451415) (lf 3309887)) (node (lf 6375612447) (lf 34638576148527) (lf 130857454854342) (lf 11275567144))) (node (node (node (lf 1368199) (lf 117661166649416) (lf 1368199) (lf 1368199)) (lf 10847144907794660253730) (lf 1794255) (lf 1007715)) (node (lf 9731940489) (lf 97318390292621) (lf 531476438915366982) (lf 3211535)) (node (lf 101715631349911) (lf 34638307680295) (lf 1843297) (lf 3244369)) (node (lf 53328528793625) (lf 141300197695665) (lf 7047028777) (lf 102265856147496))) (node (node (node (lf 110512261111941) (lf 15435874388) (lf 110512261111941) (lf 110512261111941)) (lf 1384489) (lf 14832738501) (lf 7986667575)) (node (lf 10403111059) (lf 7449485359) (lf 123159866687640) (lf 3326235)) (node (lf 1270046982769172498) (lf 12416639145) (lf 141302345441489) (lf 3219847)) (node (lf 106113677893785) (lf 5704884293) (lf 16040943787) (lf 11543371820)))) (node (node (node (node (lf 1335429) (lf 109963645616186) (lf 1335429) (lf 1335429)) (lf 11476983971) (lf 57729259986953) (lf 17114718443)) (node (lf 918820095555379332) (lf 8560118009301034107016) (lf 12396576851988690042896) (lf 572024230804963390)) (node (lf 47832447000599) (lf 97318524526761) (lf 123709890977949) (lf 3326257)) (node (lf 88521223348365) (lf 12550750362) (lf 59380205125668) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (lf 11611185285) (lf 8560226109437932765320) (lf 17248886961)) (node (lf 1695903) (lf 129205167055019) (lf 51132995625029) (lf 3227907)) (node (lf 1253401) (lf 7084346957107568115856) (lf 105784551419033653416149022) (lf 3211591)) (node (lf 6375596055) (lf 69823216705567) (lf 1071984270166769830) (lf 12886179904))) (node (node (node (lf 40133852209157) (lf 688207) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774371) (lf 1053962173398220994) (lf 811059)) (node (lf 11879587985) (lf 130303739125901) (lf 122609976533143) (lf 3326223)) (node (lf 119307280490633) (lf 279253416822489110) (lf 53332555735073) (lf 3342675)) (node (lf 53330676293657) (lf 140750441873584) (lf 15638012073) (lf 11274936360))) (node (node (node (lf 110512261243017) (lf 139652339056726) (lf 110512261243017) (lf 110512261243017)) (lf 468400752277372964) (lf 14832738445) (lf 1007675)) (node (lf 46730922074117) (lf 7449468967) (lf 6376104027) (lf 3277089)) (node (lf 102815008792731) (lf 101717107875993) (lf 9445746397716005191840) (lf 11543830572)) (node (lf 123708011454621) (lf 112163609419970) (lf 7315742765) (lf 123156845821996)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 2751766563) (lf 468418346611163144) (lf 17114718383)) (node (lf 647185) (lf 32438747488291) (lf 14027432081) (lf 17181958382)) (node (lf 10256777031044749778962) (lf 11879702697) (lf 123160135041180) (lf 3195197)) (node (lf 720662262378037388) (lf 173727132631084) (lf 61029808365639) (lf 109961363914776))) (node (node (node (lf 11074117765) (lf 1597524) (lf 11074117765) (lf 11074117765)) (lf 30239321546787) (lf 647245) (lf 1071986469257216176)) (node (lf 2214731789) (lf 1053944579064422562) (lf 50583239802948) (lf 3293443)) (node (lf 18143619751945) (lf 3959840803) (lf 123710025195679) (lf 3162443)) (node (lf 10805829783) (lf 96114251527134608588390430) (lf 7047274569) (lf 1695900))) (node (node (node (lf 40134926016521) (lf 15033172047) (lf 40134926016521) (lf 40134926016521)) (lf 100617059360931) (lf 7315529805) (lf 974951)) (node (lf 1543675923) (lf 1062946280693907620) (lf 118761685827734) (lf 3277077)) (node (lf 119309428007049) (lf 531458844581478422) (lf 53332488618016) (lf 3318163)) (node (lf 10625756967207516225552) (lf 1153027619828400288) (lf 7315742763) (lf 123156577386536))) (node (node (lf 7379454317793297612932) (lf 97318121824421) (lf 663631) (lf 8255266875)) (node (lf 10537312403) (lf 11745452199) (lf 14967087323) (lf 3227941)) (node (lf 120409073885339) (lf 106115288604825) (lf 843875) (lf 1597575)) (node (lf 123708011454609) (lf 56630687899719) (lf 7315497005) (lf 105565330604086)))) (node (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (lf 2751766533) (lf 128107668906183) (lf 9372022478413690945710)) (node (lf 1216014783430770704) (lf 10994736881380318601250) (lf 15101206673) (lf 17249067233)) (node (lf 100615985504407) (lf 11879686313) (lf 53332690034719) (lf 3326269)) (node (lf 990879889489035404) (lf 35738356211743) (lf 4353927054535982596134) (lf 117657945423896))) (node (node (node (lf 13221798021) (lf 17047249022) (lf 13221798021) (lf 13221798021)) (lf 30239724199971) (lf 1695949) (lf 1007735)) (node (lf 5435957257) (lf 7315267629) (lf 50583239688212) (lf 3211529)) (node (lf 17593863929864) (lf 1515685) (lf 140202699612375) (lf 3293515)) (node (lf 14966579351) (lf 4362592289) (lf 57731273269289) (lf 15436316774))) (node (node (node (lf 9740205152083120300036) (lf 17046683727) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 6715398561535624495238) (lf 14027432133) (lf 8523800663)) (node (lf 5570224147) (lf 1433647) (lf 123709622509721) (lf 3326231)) (node (lf 7969822186296669536392) (lf 101167352037526) (lf 123710025113761) (lf 3309935)) (node (lf 106113677910169) (lf 5167980613) (lf 7181459499) (lf 102266124582956))) (node (node (lf 95117487743109) (lf 97318121808009) (lf 1712335) (lf 1007709)) (node (lf 10537312389) (lf 1450033) (lf 1810525) (lf 3309863)) (node (lf 981871590655615122) (lf 4228341803) (lf 6913024035) (lf 1106004)) (node (lf 3422855203) (lf 127008023060679) (lf 1957999) (lf 13893025846))))) (node (node (node (node (node (lf 141839281831940) (lf 139650191573046) (lf 141839281831940) (lf 141839281831940)) (lf 3615787041520735256611) (lf 44535120453701) (lf 13503516619794991923246)) (node (lf 112710479093893) (lf 8560081976655523119240) (lf 53331750395977) (lf 69826438225983)) (node (lf 47830433718291) (lf 35737416572945) (lf 6510321749) (lf 3178801)) (node (lf 86322065875085) (lf 1532074) (lf 59380608024644) (lf 10470227992))) (node (node (node (lf 4630683653) (lf 117660629778496) (lf 4630683653) (lf 4630683653)) (lf 11611218085) (lf 128107668906121) (lf 17248936113)) (node (lf 1302663) (lf 129204227498147) (lf 6107619411) (lf 3162371)) (node (lf 118209782210711) (lf 12953460905) (lf 52232909938719) (lf 3350935)) (node (lf 2080595991) (lf 34638576148511) (lf 130857454854310) (lf 11544002604))) (node (node (node (lf 1630343) (lf 123158724870216) (lf 1630343) (lf 1630343)) (lf 10847144912193109418018) (lf 1925327) (lf 1007699)) (node (lf 10805715085) (lf 130304007577771) (lf 531476438915366934) (lf 3244303)) (node (lf 101715094462601) (lf 34638307680279) (lf 53332690051153) (lf 3293521)) (node (lf 53330676293663) (lf 141300197695649) (lf 15638257865) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 17046683732) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 15906480325) (lf 1040507)) (node (lf 84672462880915) (lf 4228243499) (lf 119311374549144) (lf 3178785)) (node (lf 1270064574955216914) (lf 12416639129) (lf 141302345441441) (lf 10201653272)) (node (lf 123705863938201) (lf 5704818693) (lf 130857723322538) (lf 13892943916)))) (node (node (node (node (lf 1597573) (lf 12482895930) (lf 1597573) (lf 1597573)) (lf 93469629776035) (lf 44535120437257) (lf 16040943791)) (node (lf 918828891648401540) (lf 1400875) (lf 14027432137) (lf 572024230268092478)) (node (lf 47832446984211) (lf 106114751783085) (lf 123709890863261) (lf 3227955)) (node (lf 121506840682645) (lf 532539) (lf 59380607778852) (lf 102264782405656))) (node (node (node (lf 11074084997) (lf 13423370312) (lf 11074084997) (lf 11074084997)) (lf 774711505958748292) (lf 8560262138234951729288) (lf 15638077617)) (node (lf 1695919) (lf 129205167022243) (lf 51132995624981) (lf 3252619)) (node (lf 18143619768341) (lf 3959873587) (lf 105785658228184424664121374) (lf 3227975)) (node (lf 6375858207) (lf 69823216672815) (lf 130857387475110) (lf 1597596))) (node (node (node (lf 40134925950981) (lf 1695828) (lf 40134925950981) (lf 40134925950981)) (lf 100617059377319) (lf 1679437) (lf 679987)) (node (lf 14027071633) (lf 97318390243469) (lf 122060287959238) (lf 3178773)) (node (lf 119309428007061) (lf 531458844581576742) (lf 53332622934096) (lf 3211615)) (node (lf 53330676293649) (lf 140750441873568) (lf 128108541313192) (lf 13892911144))) (node (node (node (lf 6198790635083801870468) (lf 126458870415456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 468396903785332744) (lf 15906480269) (lf 8523833451)) (node (lf 1243006692703223812) (lf 7449600047) (lf 6376087635) (lf 3293473)) (node (lf 120407194837147) (lf 12953526441) (lf 9445746397716005126304) (lf 12214919222)) (node (lf 106113677861009) (lf 109964384813188) (lf 7315742765) (lf 126455380754476)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (lf 3020202019) (lf 468418346611146760) (lf 140203773485287)) (node (lf 385055) (lf 10994520702001000833058) (lf 15101206729) (lf 17181958366)) (node (lf 10256777044239291965458) (lf 12953460911) (lf 1826911) (lf 3244349)) (node (lf 990879889489084564) (lf 35738356244535) (lf 56631493189671) (lf 10201194520))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 56627600613411) (lf 745551) (lf 1153052362329948336)) (node (lf 5435957261) (lf 1417261) (lf 50583239802900) (lf 3326211)) (node (lf 17593863946260) (lf 3959840787) (lf 140202833862871) (lf 3195211)) (node (lf 14966595743) (lf 96114251522628260181950494) (lf 7047274537) (lf 1278036))) (node (node (node (lf 40134926082057) (lf 15034081376) (lf 40134926082057) (lf 40134926082057)) (lf 127005338427555) (lf 6241755205) (lf 974935)) (node (lf 3422724115) (lf 1062946280693907596) (lf 999917878962077846) (lf 3211543)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 141302345490653) (lf 3211631)) (node (lf 88521357631641) (lf 1614019) (lf 7449960547) (lf 126455112319016))) (node (node (lf 7379454317793767399558) (lf 92919941079177) (lf 647239) (lf 8255135803)) (node (lf 86321931657349) (lf 16040452267) (lf 14832853147) (lf 3309861)) (node (lf 102815008776339) (lf 864792845495894168) (lf 876643) (lf 13422878792)) (node (lf 8265006124671624741008) (lf 1468220762757857351) (lf 15906726061) (lf 13087719478)))) (node (node (node (node (lf 1409359877) (lf 109964048269376) (lf 1409359877) (lf 1409359877)) (lf 3020201989) (lf 119310502125705) (lf 17248936173)) (node (lf 1187975) (lf 96218878664867) (lf 8265082710607389065360) (lf 17249067201)) (node (lf 118208171548823) (lf 106114751766673) (lf 69825498701911) (lf 3211583)) (node (lf 1302559) (lf 69823350956087) (lf 4353900032388126785574) (lf 123155503644696))) (node (node (node (lf 7231862348606289805445) (lf 13422420040) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540137507) (lf 1679555) (lf 974947)) (node (lf 3288604689) (lf 7315234853) (lf 1761367) (lf 3227913)) (node (lf 88520954929301) (lf 1515669) (lf 122610245099679) (lf 3342667)) (node (lf 999887088878043286) (lf 4362477601) (lf 860233) (lf 17046929534))) (node (node (node (lf 92918464454789) (lf 17047347326) (lf 92918464454789) (lf 92918464454789)) (lf 8486285992611741450374) (lf 14832771277) (lf 8523800631)) (node (lf 3025491222364862709779) (lf 3288719403) (lf 119311441666201) (lf 3195163)) (node (lf 7969822190145161576584) (lf 101167352037526) (lf 141302345474265) (lf 3342703)) (node (lf 123705863954585) (lf 5704851525) (lf 4501501009324950700074) (lf 105564659515436))) (node (node (lf 95118293082253) (lf 128104984289445) (lf 1695943) (lf 893021)) (node (lf 702645114753925252) (lf 26941189365801) (lf 53332555817045) (lf 3326247)) (node (lf 981886983952621714) (lf 4228341787) (lf 7315677253) (lf 14362402902)) (node (lf 2886000675) (lf 7896134315035445444742) (lf 69826438324327) (lf 12214501430))))) (node (node (node (node (node (lf 1106053) (lf 105565599039546) (lf 1106053) (lf 1106053)) (lf 11208532131) (lf 40136939708425) (lf 13503584176538449985582)) (node (lf 112711552835717) (lf 8560118005452542083208) (lf 53331750395921) (lf 572024230805094494)) (node (lf 30238650343447) (lf 11215841098488869093392) (lf 6510321741) (lf 3211569)) (node (lf 121506572230805) (lf 1532058) (lf 59380608024612) (lf 92369177608216))) (node (node (node (lf 4630814725) (lf 123158187999296) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 8560262142083443769540) (lf 16040730801)) (node (lf 1433735) (lf 129205167038635) (lf 5839151123) (lf 3187075)) (node (lf 6715326495144419672198) (lf 11879653521) (lf 69825364451359) (lf 3178821)) (node (lf 6375596059) (lf 69823216705591) (lf 1071984270166769830) (lf 12215091254))) (node (node (node (lf 1122313) (lf 126457259802696) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 1794243) (lf 1007667)) (node (lf 10805715081) (lf 95119232770189) (lf 531472590289027094) (lf 3260687)) (node (lf 119309428007063) (lf 30239992635415) (lf 53332690051105) (lf 3342673)) (node (lf 35736342700049) (lf 141300197630113) (lf 15638257833) (lf 13087604776))) (node (node (node (lf 110511187435657) (lf 123159664394326) (lf 110511187435657) (lf 110511187435657)) (lf 26940786663433) (lf 13758931085) (lf 1007723)) (node (lf 1220629) (lf 7449468971) (lf 123159866572952) (lf 3211553)) (node (lf 1270064576834289691) (lf 106115288719529) (lf 9445746397716005191888) (lf 1278087)) (node (lf 106113677893777) (lf 11953868503918762827780) (lf 1941613) (lf 11543412780)))) (node (node (node (node (lf 1204359) (lf 13893058618) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 468418346611163204) (lf 17114718439)) (node (lf 253969) (lf 32438613270563) (lf 15101206733) (lf 572022031244836926)) (node (lf 47832447049751) (lf 11879702701) (lf 123160135155916) (lf 3277107)) (node (lf 121506840682637) (lf 483373) (lf 1892455) (lf 105563317338136))) (node (node (node (lf 13221568645) (lf 1597519) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 8560262142083443769480) (lf 1153052362330144976)) (node (lf 927837191354318982) (lf 1053937981860438178) (lf 46734814781461) (lf 3260675)) (node (lf 13745439023113) (lf 3691405347) (lf 105785658223678075989245982) (lf 3260743)) (node (lf 3468267126628559306774) (lf 69823216672799) (lf 1908841) (lf 13423050824))) (node (node (node (lf 22541666230281) (lf 14362001487) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 5436448837) (lf 549504032302579762)) (node (lf 7674638256168252833928) (lf 130303739076749) (lf 999917878962077846) (lf 3195157)) (node (lf 101715631349897) (lf 531458844581576726) (lf 53332622934048) (lf 3244383)) (node (lf 10625612834976808763408) (lf 140750441808032) (lf 1925227) (lf 11274977320))) (node (node (node (lf 7379382255801213173892) (lf 139653010145376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 468400752277372936) (lf 8707854109071898083468) (lf 8523833435)) (node (lf 86321931657363) (lf 11879702695) (lf 6376087579) (lf 3326241)) (node (lf 102814874558611) (lf 12953526425) (lf 9445746397715736690848) (lf 12483354682)) (node (lf 123705863905425) (lf 112163408068740) (lf 893005) (lf 139649520484396)))) (node (node (node (node (lf 1597603) (lf 126456320278586) (lf 1597603) (lf 1597603)) (lf 24741763391493) (lf 119310502125765) (lf 140203773485231)) (node (lf 647199) (lf 10994736874783114616866) (lf 123709085524113) (lf 140754603065566)) (node (lf 100615582834835) (lf 106114751766697) (lf 53332690034775) (lf 3277117)) (node (lf 990879889489084556) (lf 69823350956091) (lf 61029808136231) (lf 13892780056))) (node (node (node (lf 11074183301) (lf 15033983072) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 876623) (lf 1153052362061512880)) (node (lf 2214731785) (lf 3020251173) (lf 46734747664404) (lf 3350935)) (node (lf 13745371906056) (lf 11289668611578869858322) (lf 123710025162911) (lf 3244363)) (node (lf 10671579287) (lf 1581121) (lf 7047274569) (lf 14362574934))) (node (node (node (lf 9740061028098951421956) (lf 15435874383) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 127005875298467) (lf 7315497029) (lf 974903)) (node (lf 1812127763) (lf 1062944631225090188) (lf 122060220711062) (lf 3227927)) (node (lf 7969714099905612644488) (lf 12349530278) (lf 141302345490649) (lf 3244399)) (node (lf 106113677910173) (lf 1630403) (lf 8255299691) (lf 139649252048936))) (node (node (lf 1155085) (lf 128104447402149) (lf 778319) (lf 8255283293)) (node (lf 10537345173) (lf 16040452263) (lf 14967070875) (lf 3211559)) (node (lf 120409073901723) (lf 1531963) (lf 811043) (lf 1105999)) (node (lf 1335331) (lf 1468229558850879559) (lf 15906480301) (lf 109963377180726)))) (node (node (node (node (lf 2483101701) (lf 12885549120) (lf 2483101701) (lf 2483101701)) (lf 10773096719422698307588) (lf 128106595147913) (lf 16040960209)) (node (lf 1302673) (lf 102816082665643) (lf 5839167571) (lf 141304358772929)) (node (lf 118209782161559) (lf 12953460909) (lf 53332690001951) (lf 3244351)) (node (lf 2214846487) (lf 69823350956079) (lf 4353927054535982366758) (lf 126454038577176))) (node (node (node (lf 1122439) (lf 13893173320) (lf 1122439) (lf 1122439)) (lf 56628540203047) (lf 1794253) (lf 974931)) (node (lf 5436088337) (lf 3984712917445207425036) (lf 47834326425623) (lf 3326217)) (node (lf 101715094462613) (lf 12349374612) (lf 9371954918371161129118) (lf 3178833)) (node (lf 1318945) (lf 35738289045536) (lf 860201) (lf 94569274638376))) (node (node (node (lf 110510650499205) (lf 14362001492) (lf 110510650499205) (lf 110510650499205)) (lf 8486322021408760414342) (lf 15906513101) (lf 7986798679)) (node (lf 10134659219) (lf 3288719399) (lf 123709622395033) (lf 3244315)) (node (lf 7969822190145161560200) (lf 12282282134) (lf 141302345474257) (lf 3252619)) (node (lf 123708011454623) (lf 46734143692805) (lf 16040960235) (lf 13087637548))) (node (node (lf 112710479126669) (lf 101716705222793) (lf 1827023) (lf 8188166236)) (node (lf 1237015) (lf 35737416622121) (lf 6510321755) (lf 3195179)) (node (lf 88521223397525) (lf 3959840811) (lf 7315677221) (lf 15033491552)) (node (lf 3422871587) (lf 8486430125394151096454) (lf 61030076833839) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ce262864d069d 0x21d6087851f0736 0x198c43bc10b098d 0x166c325834c90f3) (w 0xf74259487b8472 0x21fe405881110fb 0x22062e382510511 0xf3a441c6130d25)) (q (w 0x764057488583d6 0x1a6c34a488783d2 0x1b043b087049113 0xf4a445c09b060e) (w 0x1adc35a488d86e6 0x1d7c39b46b5800a 0x223e00284390d56 0x3fc1a7489187c6))) (q (q (w 0x1aae35686aa9127 0x1d8c36146ad800a 0x2256002809b0d52 0x225e00480130459) (w 0x15cc44cc2190b0d 0x22761b683ca9137 0xaca44fc07d05b1 0x228616c82d50412)) (q (w 0x228e09d8047019d 0x12da43dc66110f5 0x8e41a648a587b2 0x77c0f980ae914f) (w 0x22ae18f83ce9153 0x33a130c20b04c1 0x1adc36548ad80fa 0x1b2e39886b78136)))) (q (q (q (w 0xe1a457c4fb0cfd 0x1d8435c48b182d6 0x22ce04d805b0d82 0x2ba45ac5b9108d) (w 0x142c22548b783de 0x38c09348b98a1a 0x1d8c39a48bb836e 0x10e445fc6c3117b)) (q (w 0xe9c34548c18136 0x23160dc817a9187 0x231e1b783710f89 0x62464c3250511) (w 0x2ba465c8090ede 0x10ba466c77b109a 0x20cc00c48cf892a 0x23461b882869067))) (q (q (w 0x1f7237fc7630dfd 0xa02469c31b064a 0x235618b822506da 0x12da36ec7630db9) (w 0x116c1f748d7893e 0x2ba22dc42f085a 0x11f421748d98622 0x93414448db88f6)) (q (w 0x9341aa48dd8622 0xb4c236808a91bf 0xf5c216446d85a2 0x16c42c4442d87aa) (w 0x89414548e18ae6 0x1d6439748e3862e 0x239630786928e5f 0x239e112831b0515))))) (q (q (q (q (w 0xa22474c39d0d11 0xa8c16948eb8626 0x23be12680ae91db 0x23c614482070515) (w 0xe12479c29f0709 0x6c41c348f58552 0x23e628e868a91ef 0x12ea47dc1e502ad)) (q (w 0xe9c41548fd8a0a 0x240629a869491ff 0xf22481c4950ad1 0x176c1c04905864a) (w 0x241e2e582888bb7 0x10e2484c3910fd5 0x5bc072490b8e6a 0x243e1fd84d6921b))) (q (q (w 0x12e625085010971 0x2ba471c36d11c5 0x23ea488c8f31162 0xe9c1a748fb89be) (w 0x79441349138cba 0x1f4488491583c6 0x1904323868a922f 0x1a3c31d868c9233)) (q (w 0x104405d840e8c77 0x1a3e24f84c48d1b 0x14fe0dc84f70a7d 0x246e2e885d50b09) (w 0x247605c80b7077d 0x247e1c384f70d31 0x161a490c7630d51 0x1ccc21c49238ae6)))) (q (q (q (w 0xc5405746a78d4e 0xc4c05747338652 0x249608d80ae8627 0x1a5a493c6090b45) (w 0x47426849298a72 0x24ae06580ae823b 0x1c8636387590e41 0x22321dac09b076a)) (q (w 0x5ea496c1ed0646 0x9aa497c0e109ea 0x229a498c5b50472 0x47c1ad48a78cc2) (w 0x7760ee88b69267 0x4da45bc6430b0d 0x82c159493580aa 0xe8c1a6493785e6))) (q (q (w 0x22416c4939846e 0x15cc117859c9277 0x10e43588738927b 0x1ce610b82708d63) (w 0x18e249fc24906ad 0x50414049418b96 0x2516044819a9287 0x47c4a3c36b06b1)) (q (w 0x252e02a813a9293 0x12ea4a6c11f06b1 0xf7446b494f87ba 0x162432484b692a3) (w 0x25560e5813492a7 0x9aa4abc04704e1 0x151c09a4959845e 0x25762b9858492b7)))))) (q (q (q (q (q (w 0x10e24afc49f0965 0x195c40247378e6e 0x8bc1f885a892c3 0xcb41ca88a692c7) (w 0x259e24f84b492cb 0x18e24b4c25106ad 0x6e40be496b891a 0x25be2b9859892db)) (q (w 0x4d2361c6c30135 0xc3405749718216 0xfcc2ce4973863a 0xe0e0b5838292eb) (w 0x25de0858663069d 0x16724bcc22f04dd 0x145426b497b846a 0x25761ee895c92fb))) (q (q (w 0x25fe08381031129 0x168a4c0c6450969 0x141425a498387f6 0x15e42bd888e930b) (w 0x134420e84d6930f 0x262e24484129313 0xcfa39ec73d0871 0x22fc04d498d86da)) (q (w 0xac0a4806e917f 0xd9c46f4149818e 0x263e30785a291bf 0x4da35ec75f0d79) (w 0x1ac14449918206 0x265608581369327 0x22fe21c81a1117d 0x12394c75f0e51)))) (q (q (q (w 0x66a352c7610d4a 0x244448b899783c2 0x265e03e89969333 0x19fa4cdc6650d15) (w 0x145c261499d8c8e 0x17142d2499f894a 0x18442d249a18c1e 0x5bc0ca49a3849e)) (q (w 0x269e151820c934b 0x13424d4c5e3055d 0x2ba4d5c0ff0a2a 0x10fc28849ad8ede) (w 0x112428745118a26 0x26be24f84c68a27 0x18da4d8c6450965 0x23624d9c48108f6))) (q (q (w 0x170c3ba48d98646 0x22d43e449b58ed2 0xf541eb8426916b 0x170c2db87d4936f) (w 0x22e43d148b5916a 0x5ac39949b98f8e 0x16aa4ddc387079e 0x263a4dec043008a)) (q (w 0x11fc34b49bf88fa 0x117421349c18902 0x177c22549c388c6 0x271631b863908d2) (w 0x5524e3c24d06ad 0x46c47749c9822e 0x1622477c35906ae 0x193a4e5c649095e))))) (q (q (q (q (w 0x191433f49cd8afa 0x27461538384939f 0x17924e9c4f5070d 0x3fc1a849d5854a) (w 0xfec26649d789ae 0x2bc18683ce93b3 0x2776309869693b7 0x277e30585f50c69)) (q (w 0x18da4f0c1bf079d 0x1d924f1c5c50c1e 0x10401f876711f6 0x202445c87a893cb) (w 0xfbe1ea83ee9013 0x18d245cc9b71389 0x1f40c949b78bee 0x279e1b983c8938b))) (q (q (w 0x126445649e9864a 0x206428e8812915b 0x195c3ff49eb902a 0x11a428749ed8caa) (w 0x27c6458873293df 0x16aa4b0c65112c1 0xe224f9c22f0bf6 0x1a741e549f5853e)) (q (w 0x1306260859c93ef 0x26a363c7590d8d 0x1352390c3b10e42 0x17ec2d244d587f6) (w 0x1b043b086e493f3 0x27f604d81cf13f7 0x130a4ffc2330409 0x26a500c54d080a)))) (q (q (q (w 0x183c31849fb93f6 0x1a741e74a038d3a 0x281e4e584b2940b 0xc7c504c6a1079d) (w 0x14a429188c09417 0x127c2518112941b 0x28463508884941f 0x18d2509c1eb1415)) (q (w 0x220a50ac45d08d2 0x1a6c3494a178d3a 0x18c42af86329433 0x286e035815e8abf) (w 0xd524d6c80f1359 0xd7a50ec0410086 0xb5250fc0410086 0xd62510c46908d6))) (q (q (w 0xda41e64a23824a 0x289e08d8358944b 0x1d52514c4df1205 0x10e430287350ec6) (w 0x28ae28a868a8e6b 0x59400286ab0dbd 0x1b7e03388ac8d57 0x1792456c2cb0709)) (q (w 0xa8c1c24a2d8c1a 0xc8418780ae945f 0x28ce16183849463 0x14e42b686270d2d) (w 0x28d62fe82428c4f 0x261251bc16f070d 0x5624e7c505139e 0x48c1ac4a3989be))))))) (q (q (q (q (q (q (w 0x28f6332867e9477 0xb5251fc64b0b0d 0xf742c64a418bee 0x29161ee840e9487) (w 0x1a62523c5050cfd 0x17ec2cd4a498a2a 0x293615282d29497 0x6f2527c0bb04e1)) (q (w 0x8e413645338a66 0x294e1ee841094a3 0x291a52ac0e70329 0x1aa40024a578cca) (w 0x10e445e874c8d53 0x93c17c48bd8a56 0x296e1b383c894b3 0x181436d87250eb9))) (q (q (w 0x14742e882370226 0x1a241a6834f114e 0x1b5252ec6651336 0x44c490c0051242) (w 0x1b1e363809a94bf 0x1312530c6a10f71 0x299624f8a638216 0x299e34f85350ad5)) (q (w 0x22ea534c5730b35 0x11fc29f48bb8082 0x24be0c3892e8a7f 0x26a20a4c03f0291) (w 0xfc03949a985ea 0xffe1eb83fe80e7 0x186a12fc04304bd 0xf5c1fe461b8902)))) (q (q (q (w 0x10061eb840087fb 0xfb22a0c47f0a81 0xf541f543ed87aa 0x96e021825a87d7) (w 0x98212ec04304b9 0x104093426185e6 0x4a60208128824f 0x1d224ec47b0939)) (q (w 0xfc0374075807e 0x1b601f806c80df 0x268a038c03f00e1 0x11dc29649a38b8e) (w 0x14ae23b852a8a5b 0x1812297c4770a5d 0x11cc245460588f2 0x181e23c86068917))) (q (q (w 0x244a46ec36711b9 0x16c44914913865a 0x202640788089247 0x226a4dcc7cd1371) (w 0x10b422d489b8b6a 0x116e23c8734885b 0x22e239ac66310e9 0xdac47748759366)) (q (w 0x1abe35780049173 0x26a002c6b30009 0x1b0404d46b38d8a 0x26e364809a8d83) (w 0xcda362c70f066d 0x1c4419b46c98e1a 0x10e639d8438866f 0x12a2386c74b0951))))) (q (q (q (q (w 0x1d8436044a98e92 0x1b3e3b186ce8d83 0x1aa2387c7630e25 0x1d8c48546a98ec6) (w 0x1c4e3af872c8e23 0x1b5a368c75f0da1 0x1d7c37946d78ebe 0x1be63af86f88de7)) (q (w 0x1b22254c75f0951 0x1d6435746c98ebe 0x1cb63a987448d5f 0x12376c7530dd9) (w 0x1d4c04d40058ea6 0x10e63a984388137 0x1b6a35fc7250d7d 0x1c9437146db8e4a))) (q (q (w 0x1bbe39286ee8dc7 0x1c0a37ec7250df9 0x1c9438547038e4a 0x1c6e392871a8e17) (w 0x621eac3d50031 0xf5c00c443d887a 0x111e223801887af 0x62392c82f0031)) (q (w 0x20b400c473b9062 0x1d263ef80188e8b 0x623a5c7c70031 0x1eb400c47539076) (w 0x1d7e41c80188eb3 0x623b0c8350031 0x1fd400c47639036 0x1e463c880188f5b)))) (q (q (q (w 0x112a00cc8370031 0x342254015802a 0x5e00b844a801b 0xfd2225c7730895) (w 0x11d41fb43f588ea 0xfe623a83f887ef 0xffa39dc7790e75 0x11f41fe43ff88fa)) (q (w 0x100623e840087fb 0xf5a130c04304c1 0x1ddc39243d7808a 0x112e3bc844a8e4b) (w 0x1d223a2c7750e89 0x1da43a547498ed6 0x1d4e3c187528e97 0x1d7a3acc7670eb1))) (q (q (w 0x1df43b0475f8f02 0x1d9e3bd88328ec3 0x1eb23b1c7710ec5 0x1d943c8476b8eda) (w 0x663bf80188ee7 0x26ea3c8c66314c9 0x543b147ad8d3a 0x3441082a3054e)) (q (w 0x2ba3e3c821054e 0x1f7e14f82a30e76 0x343fac0150ecd 0x206e42682a3054e) (w 0xe2a416c179088d 0xe0c057482f89ea 0x20c62bb864e8707 0xc36186831d0705)))))) (q (q (q (q (q (w 0xe1a419c05d019d 0xb2401e483582e6 0x274400a48378596 0x20ee18b89e69073) (w 0x1792477c7251129 0x214c44a46158c2a 0x26ee2df87d29217 0x9c24f3c65d0699)) (q (w 0x1b2c1fc4a658432 0x84413646cb88ea 0xf7c25d4a6b8466 0x29be119897e94db) (w 0x29c63c885150d29 0x29ba539c5150a9d 0x5c3fa4a6f846e 0x5c00a87588feb))) (q (q (w 0x5c00a88ca94eb 0x244c537834c94ef 0x29e61d3865d065a 0x29ee00a80170e91) (w 0x66c0cb80f302f9 0x14380829694fb 0xfc42674a7f8bb2 0x2a0e2e08a529503)) (q (w 0x1812542c0fb0335 0x1764543c09b0eb6 0x19c4344838105ce 0x29560b08a549513) (w 0x1d8a545c7911025 0x2a3600b8015001a 0x29ea547c4a30969 0x40c06e4a7b801a)))) (q (q (q (w 0x1241364a918946 0x4d4027897e9527 0x72409d4a958276 0x14844604a97809e) (w 0x3453b4a998a32 0x2a6e1ee895294ef 0x15cc2ce4a9d8b82 0x2a7e33082390b6a)) (q (w 0x2a86359871307ed 0x1cf247cc65b11f1 0x1622551c4fd0a06 0x19c447c4aa587ba) (w 0x3400a876a954f 0x1ee2554c7fb002e 0xe5c47c4aab8396 0x1a9c39f4aad8ce2))) (q (q (w 0xe843594aaf8916 0x3453a4ab1873e 0x2a364108a8c94eb 0x2ace11780ff06bd) (w 0x1b23fac00d0fe9 0x145427c4ab580fa 0x2ae626c84cc956f 0x12d21d5c3ab0d15)) (q (w 0x91255dc4a109fa 0x543a54abd8df2 0xcfa55fc00d002e 0x1f3455f4ac18456) (w 0x2b0e1ec803c957f 0x2b163278581096d 0x84c10d86a90946 0x15dc4e5864e958f))))) (q (q (q (q (w 0x14841d54ac98426 0xccc5644acb8ce2 0x11e423b8686959b 0x2b4606b86aa959f) (w 0x1a2a4fdc9fb03a5 0xeaa569c1a10346 0x2b421d5c6710356 0x248408a4ad189de)) (q (w 0x2b5624f84a31243 0x128427e851909e1 0x128427584b495af 0x7040d5813495b3) (w 0xc140e383be95b7 0x2b4c1d5813495bb 0x1d342954adf8ce2 0x2b8e17d826a95c3))) (q (q (w 0x1a2c572cad90a55 0x2b9e33883a712ee 0x2b3c1d388a71511 0xc241354a898ce2) (w 0x912147c28f03fa 0x2b9e37b874d15ce 0x2ba625a8455096d 0x1542575c4570975)) (q (w 0x20c2576c47308ee 0x1cf435a88318666 0x176e2ed864e95df 0x12ea578c0490275) (w 0x154a579c451089e 0x146c2a74af58916 0x2be62bd859c95ef 0x9b257dc4fd0a9d)))) (q (q (q (w 0x17641c04afd80aa 0x9c409983be95ff 0x3cc07d87729603 0x9ac00f826e9607) (w 0x88c49d8016960b 0x13c0e3813a960f 0x2c2e0d481349613 0x2c3607980fb1195)) (q (w 0x1b0a587c2130b0d 0x6ba588c3af075a 0x25fc36185210386 0x3fc1ac4b139622) (w 0x2c5e26c8824962b 0x1a3a58cc4950ad9 0x13645334b1b8caa 0x1fd642687f494cf))) (q (q (w 0x2c761e483610ff9 0xa841694b1f874e 0x2c8e2fd85e49643 0xd5a592c3350d59) (w 0x40409a4b2786c2 0x3a4447410181d2 0x2cae1d2834e9653 0x11ba559cab304dd)) (q (w 0x2c945634b2d8112 0xf8c39e4ac78426 0x2b342c486730cea 0x1acc35685770426) (w 0x194456f46738d6e 0x176c25785848ceb 0xe0414b85d30aea 0x9c40fc826e8ba7)))))))) (q (q (q (q (q (q (q (w 0x2cbe041803c964b 0x124598c21b04e1 0x2cd629a86969667 0x14c4057807d14f9) (w 0xfd42ce4b378a72 0x2ace55981389673 0xd3a59dc3610799 0x9aa59ec34d14de)) (q (w 0x1cca59fc2110466 0x1ce2313c3cf0c4e 0x1ce659f86ad0092 0x23025a0cae9111d) (w 0x15dc5874b438fc6 0x2d162ba888e961f 0x25844008a670fed 0x15324f6c65713da))) (q (q (w 0x2002533c47308ee 0x2d1e32b89610d3e 0x2d2619f82cd0791 0x2c3c5a2cb450b09) (w 0x2d3602a84129697 0x1ee407980fb0031 0xf245118972969f 0xe9c3fe836116a3)) (q (w 0x4e23bdc77b109a 0x2d225a9c1c3020e 0x2b1c2c34b4986c2 0x1acc09d80490aea) (w 0x1a22563c9fb0d86 0x2b1c5aac3a90c02 0x912563c6750ca2 0x1aa42ee86f70bfa)))) (q (q (q (w 0x193c196833506fe 0x15d459985850956 0x4ec05e8b2504de 0x207c563837f809e) (w 0x2d2a5abc65116aa 0x207c07480eb0962 0x127c0828aee9697 0x4ec34580490a56)) (q (w 0x23040e983a9026a 0x1cf437786750ca2 0x2b9a0e9c7110e9a 0xcd4251864f0ae6) (w 0x2c941378b330d5a 0x244027813b017a 0x1c4439b86ef83a6 0x2d2c573c67516ae))) (q (q (w 0x209c34d882b0ca2 0x19fc28285010a12 0x14ba5abc81f0cd6 0x122c2a9854d0386) (w 0x253c38887410e9a 0x2d6655d8967152e 0x84c1d9828f0701 0x190432b87090e46)) (q (w 0x1b0c339809b0d52 0x1d8c30589d48767 0x19ce0b68169151a 0x1c4402a87410915) (w 0x154c0d5851b0272 0x3a41d981c30a9e 0x12ca1d9cb5901d6 0x160c39e87238942))))) (q (q (q (q (w 0x30459282710d6a 0xecc02781c90aa6 0x58433980af05b6 0x65403e80830112) (w 0x39c07480eb0336 0x150c351868116b2 0x179c3b88821103e 0x2c9405e813a8767)) (q (w 0x1cf40e986b5009e 0x12ec25084a307ca 0x2c5c48141d3896a 0xf7428a8523103a) (w 0x1cf425084b309e2 0x2b340ca86b502c2 0x74c07380e901d6 0x209c34d882b0ca2))) (q (q (w 0x19f42f485ef0766 0xe3c3ee87ab16ae 0x74e1c6881f0cd6 0x19445638b5506fd) (w 0x10dc1db869d10de 0xe9c2ed437f8d42 0x21bc5a38801065a 0x65434e8b4902c2)) (q (w 0x1a843dc87eb0336 0xdfe1bf80e7095a 0x21bc32886750ddd 0x214c38887370d3a) (w 0x1ab21d9c6a1076e 0x214c256c737161e 0x3a407586a10bb7 0x1404284837f0766)))) (q (q (q (w 0x19ac33f838f0a0a 0xe02339c5e906ff 0x23040b283a90526 0x2d641f28acb0d6a) (w 0x299c54b873d0dc6 0x128425184570766 0x12d425d864d0c7e 0x1bbe5a4819a8767)) (q (w 0x19444b087bd0fde 0x12cc19689cc9207 0x1cdc5a484a1100a 0x1ef43f786ad0336) (w 0x2b5c1be899a939b 0x223c1bec66b0a32 0x1a744818acd139a 0x19f41c7866b0bde))) (q (q (w 0x1c2418449cd81ce 0x3a453389cc93ab 0x19f433983b301d6 0x174a4e6c66b06fe) (w 0xcb453c83a70122 0x58400288010e02 0x66c0ca8acd1692 0x1ee43f5886f1206)) (q (w 0x19ac350869d10a6 0x174e07580e901ce 0x174a563c3a70701 0x19f433983b3139a) (w 0xdfe1bf866b071e 0x74a1d9c3a70d11 0xe3441141d386fe 0x24d406d864e86ff)))))) (q (q (q (q (q (w 0x2ccc35483e7066a 0xc2458785750b0a 0x1b0436187090e4e 0xedc4258a970136) (w 0x174e3288b551596 0xcb41d38aff0d11 0x6545a481610ffa 0x19442e980e70336)) (q (w 0xf222e9c7b50fce 0x29e458e467386c2 0x273617582e3160a 0x2a5c35b83a90d12) (w 0x2bfe18f8acb1096 0xe040488233052d 0xcb41d38a89069a 0x6545a481610ffa))) (q (q (w 0x1c0c57f80e70336 0x1f9c3da85d30e7a 0x19fc1c7850709fe 0x1944565884b0cd6) (w 0x14743bd885e8ba7 0x27323bdc6870d12 0x17bc54c49cd9096 0xc7c2e8884b139a)) (q (w 0x8e43fe49cd8fce 0x3045a4845b04de 0x39c2a9819b090e 0x2440278a970392) (w 0x2c7c3458519139a 0x1ed418f877b0ba2 0x19ac1c7867d0fce 0x218443286510ba6)))) (q (q (q (w 0x74c1bf86a10d3a 0x174e15085e483a7 0x1e3a3bdc1150271 0xcb456349cd871a) (w 0x2c0c377878a9513 0x1ad408981f71226 0x128c39e83e50db6 0x12ec4b384b508ae)) (q (w 0x297222bc7890f2a 0xcb448983a701a6 0x39c0cd8b490f16 0x1e243c285e908ae) (w 0x2b2c33f838f06fa 0x1e743d085050ca2 0x1e5433586a10d3a 0xf9410d895286fb))) (q (q (w 0x1e641be89cc88af 0x67c56a41d383a6 0xf7449a894b096e 0xcfc107858c86fb) (w 0x297607384b10ddf 0x29da56ac2570b49 0x20c04488cb02e2 0x203c586819b032a)) (q (w 0x2b562e28ad495ff 0x17ec2fe8b17902e 0xa5437f86c2963b 0x1a1c34482e515b6) (w 0x15d457f8b1d0bba 0xa563ed880d0b9e 0x2c3446580830335 0x4060e08100963b))))) (q (q (q (q (w 0x1a242fd8603162d 0x2c7408086c3073e 0x1cf438886b501a2 0x115c1be880b052a) (w 0x19443ed880d1612 0x2d12080cb0f0682 0x40407480eb0962 0x1cf2080c80d161e)) (q (w 0x1aa435a86c30c02 0x115c56d8b3d0662 0x1a2452e8295873a 0xdd41ce8add0d16) (w 0x206432881010fe2 0x140428488150d36 0x201c406867f0a0a 0x2ca252ec78d161e))) (q (q (w 0x161425a802507c6 0x191433d86670cd2 0x1ea45878a5d0c86 0x201c3c6880d0722) (w 0xefa52ec1d31022 0x4ec09a82670352 0x230414c81c1040a 0x5a403e89ad05b6)) (q (w 0x2c3458e819b032a 0x1cf438186b503ee 0x192425084a30b06 0x12d425d84570c9a) (w 0x1c0e3ed880d1612 0x194440c860b0d31 0x13c42be85150c9e 0x13a42508a770966)))) (q (q (q (w 0x1ad4002873d066e 0xcde1a0880d101e 0x205434c81cb14e5 0x14a41fa4a738d36) (w 0x2c5e39b87131182 0x148c21484d91025 0x167434583f1162e 0x9ac40b83050772)) (q (w 0x2b2431981ff0b8a 0x20643518651092a 0x26b416d860d14e6 0x5a443f83dd1462) (w 0x2bfc58e89cb0b12 0xcdc0fb82130aee 0x201c406880f0ede 0x204407580e90bce))) (q (q (w 0xfbc0ca816100fa 0x39c0cd80830112 0x5a451689ac94e7 0xb1c1118aff163a) (w 0x1b45398375067e 0x66c0ca807d0106 0x17a42f7870301ce 0x19e433e87a90fb6)) (q (w 0x201c3c688110722 0x28b652e85e703a6 0x1a7440a8a571031 0x295456b4a578d42) (w 0xe4c38b86b11576 0x17a42f7880d0f52 0x205440c86790be2 0x295c1db86a10d3a))))))) (q (q (q (q (q (q (w 0x2b4c083813494ab 0x29ce1a4826e94bb 0x74c4088a551459 0x2a340448a7c83a7) (w 0x135a516c5310a72 0x24d420980ff07e2 0x1254272881d00aa 0x28b42b6856b0906)) (q (w 0x277c1878b36945b 0xf7420a4a558ada 0x120c24a881d00aa 0x1dc44108a2d14aa) (w 0x20ac3288ae6945b 0x1eac4138b4b145a 0x1404284881f0fba 0x19fc1c6838f0a0a))) (q (q (w 0x2cda52ac66b03a6 0x29f634a86930c26 0x2b2639b85770d59 0x2b9e07980fb0e49) (w 0x2c5e135822f06ad 0x81258fc67d14a9 0x1ab4149c2310526 0x193432484a30b06)) (q (w 0x2d1625a84bb08ae 0xccc10985770525 0x3a407586ad0527 0x28b44134b45968a) (w 0x207c33a882b16b2 0x38c1af87f2945b 0x8143b18657045e 0x2b341098577051e)))) (q (q (q (w 0x1ab404181f70666 0x39c074819b032a 0x23041848b33145a 0x1cf438587370fba) (w 0x2f4138428f903e 0x12ec09d8583145b 0x2f43bd4b47809e 0x2b3459286550cae)) (q (w 0x2d1c07480eb0d5a 0x2d14147808f009e 0xa3e40f87370dae 0x20ac3bdc60b0d21) (w 0x145458c88270a32 0x2240b08a8d09e2 0x39c40e819b032a 0x128425984b507ba))) (q (q (w 0x17a42f7828f09d2 0xe341c787ab0fba 0x19ac0e98a55163e 0x2956324859c851f) (w 0x2cec3ec8a0b1001 0x27b4327832d163f 0x12ac1ee89ed9676 0x2caa5a4c5750b0a)) (q (w 0x2c7c5a5c32d020e 0x2d5e1d18b3c96ab 0x161249cc32d1271 0xdf44f64b5b8aea) (w 0xdf631e863f0cae 0x215c18f849513c5 0x214c4f6c85b107a 0x2d5a5aec8c11686))))) (q (q (q (q (w 0x214a5abc32d0132 0x2d5c4608b431416 0x115c1be8b55163e 0x128c5628270963f) (w 0x4ec35680bd066a 0x2c7c049804f0e6e 0xdf6587845706fa 0x15cc207868713d9)) (q (w 0x11e423b87e30c7a 0x12b42c2847308ea 0x27b6171845a895b 0x3ac25884ad0bb5) (w 0x14245a4837d01d2 0x19fc1c785050a02 0x12b633e837d8cd6 0x230433a8b5916a9))) (q (q (w 0x18fc5a38737168a 0x2d722edc4b50942 0x2645338acf0b32 0x176c23a8479012e) (w 0x18fc32484a107ba 0x12b425a84bb168e 0x17bc2f485f10cd6 0xc7c31844ad86fa)) (q (w 0x1fdc3ec860f0b8a 0x12cc59d880307ba 0x18fc32b86531206 0xcb445587d88bb7) (w 0x12cc59d857d0c9e 0x19d62f8866b0942 0x240e17582e304d5 0x176c5668675111d)))) (q (q (q (w 0x3ac2f780e90bd2 0x179c2f880e70cfa 0x19d6256866b06fa 0x299c429862710b5) (w 0x19d456784710eee 0x12b4073867d0bb6 0xdf42f3866b0be2 0x12b6251864e86fb)) (q (w 0xdf41474335866a 0x3cc3b3428f83a6 0xa3c1bf437d81f6 0x19d602481368bb7) (w 0x2b161c788ab0fcd 0x181258fc33905b1 0x176a5a1c6ff0eaa 0xa3e0e9828f158a))) (q (q (w 0x176e0cf81ab0a9d 0x27341c788ab0f11 0xcfa147c1d3051e 0x88c19b89cd86ea) (w 0x183431a433783ee 0x2c740b489ad1462 0x1f40b0833715fe 0x3ac0cd81950112)) (q (w 0x17a438180e701d2 0x19fc24184530bce 0x1dbc0e585050aa6 0x1f6c3d4878d101e) (w 0xd7a562c8070722 0x14e459b812904a6 0x4c407876f0a6a 0x14d45454b378d2a)))))) (q (q (q (q (q (w 0x202c58c8b458a2a 0x2cdc3f88b5b07ba 0x2cde2e78aff0f1a 0xe7458c85151335) (w 0x4041ee87f11016 0x2cdc40c865116b6 0x14043ed880703a6 0x20443c6867f0a12)) (q (w 0x1dbc53e4b37851e 0x59c5484a7d901e 0x1ea40e98a7c968f 0x3ac35a4a7d851e) (w 0x266c344829501d2 0x4043f8839d15ba 0x29f440c8651161e 0x14042848b370e7a))) (q (q (w 0x1f6c403880d0cfe 0xa3c3c688110f52 0x12544e5887e8203 0x18341698635041e) (w 0x5a44d68a310542 0x58419b8aff163a 0x66c0ca808900fa 0x1c0c07380e901d6)) (q (w 0x17a42f785e70cfa 0x74c56288150202 0x1e34408880f0ede 0x201c1c887db0f52) (w 0x2c3c4484101851e 0x12d425980e901d6 0x19ec33386690cf2 0x204440681010c8a)))) (q (q (q (w 0x66a080c28f0f1a 0x15d444c429580fa 0x203c3b78626866f 0x145429b8a8a8e07) (w 0x3fc0b685329123 0x202c247893514ee 0x1ccc4488b190ada 0x14ce407876f079e)) (q (w 0x15b4230816d14ed 0x39c448819b032a 0x20541e785330e66 0x1fc42e785ed148e) (w 0x203c408878d1676 0x2d1c35a45338ede 0x192c25883e514ba 0x2c3c10c85870b1a))) (q (q (w 0x1cf438186e11032 0x140428488150d62 0x195c406867f148e 0x14cc2f88b3b0fe2) (w 0x204445587db0f52 0x7dc58e45338f1a 0x276c38a81690d5a 0x1dbc15a807d0726)) (q (w 0x1c0e3d483b7101e 0x65438188990fb5 0x3a407587a90336 0x19ec33c84b501ce) (w 0x40429986430c8a 0xa3c3c6881103a6 0x74e18e889e8203 0x154c259844f0915))))) (q (q (q (q (w 0x2cd2147c1cb0a0a 0x3cc3af431d8d36 0xfec4c745338f76 0x21141fd88668e07) (w 0x125426c85709123 0x21bc424886b13b7 0x29f62fd868694bb 0x1aca080c5bf0201)) (q (w 0x15aa1d1c3a50746 0x2a9a545c56d0846 0x4b42a74ac5874e 0x196c28e8985098a) (w 0x193a57fc505093e 0x3ec3b54b1d8baa 0x3ec2994b358f4e 0x1a844ed45338f76))) (q (q (w 0x161432484b293b7 0x2d1e1ee85c1166f 0x226217bc2f704b5 0xc7c1e94b498be2) (w 0x196c28e868696ab 0xe7432e868a96af 0x9ba5aec66516b3 0x185c3494b5f8472)) (q (w 0xc8424989b68c2f 0x2d860858352936f 0x2d8e19783310d51 0x42608481051129) (w 0x249219bc5eb066d 0xda41ab835904b2 0x2d963238688924b 0x49a5b3c4950861)))) (q (q (q (w 0x1c4c39b4b698366 0xc4a5b6c3f516d7 0x82c1574313864e 0x1cac1fa42af85e6) (w 0x128c2ce83278d52 0x44a5b7c63f093e 0xd3435781a90db2 0x19ac3f84b7186a2)) (q (w 0x2dd61b1893e96e7 0x2cf25bbc1cb077d 0x4ea31fc64d0c7e 0xbc430d4b7984d2) (w 0x1312178c6390c5e 0x2dee08589770c9a 0xa025bec6490b31 0x23025bfc04705f6))) (q (q (w 0x3640884b818cde 0x2e1648c834c9707 0x2e025c3c49f0985 0x37c0934b818cda) (w 0x6ee26984cd0376 0x16b25c4c9730795 0xf642c24b8b8c1e 0x2e3e321867e971b)) (q (w 0x4425c8c3f30825 0x3a408a411181a6 0xaca5c9c13b0272 0x2e5616c82d10bc2) (w 0x23025cbc49f1309 0x16125ccc39f0742 0x75c5c44b9b971e 0x147c28b88c09713))))))))) (q (q (q (q (q (q (q (q (w 0x2e7e0df83c8973b 0xd425d0c4eb08b5 0x29cc09c4ba396c6 0x3a407586a894e7) (w 0x26ba5d3c137174b 0x2ea6330810b07e6 0x2eae2f48213111d 0x1b0a5d6c64d098d)) (q (w 0x14142a74baf96c6 0x134a5d9c1cb1763 0xd442ce80ff07e2 0x2ede1328136976b) (w 0x225611b82331129 0x8bc2cb85a7102d 0x19341f885fb06a2 0x197426284c916ae))) (q (q (w 0x1ac43a8852e9773 0x2ef618d86309777 0x130a5dcc10b1771 0x191c4bb4bbf87e6) (w 0x295652a84c29783 0x2f0e05d80b70aa1 0x202a5e2c69b0d21 0x125431b4bc78b7a)) (q (w 0x11ac0464bc98d42 0x243a5e5c1950326 0xf3c4f580af0366 0x1dbc31184950932) (w 0x14543078611101e 0x20542828810979b 0xf3c2f388a9147a 0x2064407876f0c72)))) (q (q (q (w 0x2bc0d984d6979f 0x2f46407876f018a 0xfec5e8836d0791 0x1a8430e89eb1142) (w 0x1a1c28a8bcd179e 0x184430788190cca 0x2f3619285fb0c12 0xd9c3c68bb90fe1)) (q (w 0xa0a41dc3c91076 0x2bc52c824f0592 0x20ec1e281d703ce 0x1ea44c1881313d6) (w 0x18cc34e88190cca 0x2054407876f0c6e 0x15423b7c3251792 0x199428e883b037e))) (q (q (w 0x296634e86929077 0x20ec5dcc9831025 0x1dbc2418a591032 0xc945e68bc9102a) (w 0x204452b83ca8edf 0x1dbc3ed85f106da 0x16fc40b87c3064a 0x1dbe5e385af0b62)) (q (w 0x2c3412585b1102d 0x1ea42d78283067e 0x20ee1c887db044a 0x20642fd866511d1) (w 0x2ee2474c9a10b4a 0x1a241a985fb0216 0x204252bc665073a 0xfc44098879093e))))) (q (q (q (q (w 0x2064307898f1306 0x205c474822f14ae 0xdc43f8878d0b62 0x16bc18d883b06c6) (w 0x201c1c887db178e 0x16fc3e1476f8ede 0x75c057476f8ede 0x23a618d893a9077)) (q (w 0x202c12885c30f85 0x183c2d789830b4a 0x205c40987f11032 0x194c32a86570ca2) (w 0x18242d2476f8ede 0xc941b68282931f 0x2ee6304898294af 0x166a41dc1e71075))) (q (q (w 0x56a5e3c2e305be 0x266a5e4c15f0366 0x18643494bcd873a 0x1a9439383e68c33) (w 0x29663078a588e4f 0x2b221aec11b06b9 0x19242c24ac98aea 0x128c4474bcf896e)) (q (w 0x17a42c184b70972 0x12e6109821b0bde 0xd425e8c9810cfd 0x17d45264bb7976e) (w 0x133426d8126949b 0xf5c3b0853509ae 0x135a093c015002e 0x16aa5e9c47d08fe)))) (q (q (q (w 0x24aa2d5c5c907f6 0x1ecc53a492b8362 0xbe01783ee8f67 0x16b253ac5310d29) (w 0x4a25eac5a50836 0x1a41454bd7836e 0x2f6609083588517 0x11ec23e802f084d)) (q (w 0x2f640574bdb8876 0x2f76290868a97b3 0x2f7e32e8b110d86 0xfba5f0c83b0791) (w 0x26a434c4be388ca 0x884114875297cb 0x2fa6232863897cf 0x19641cf86030d11))) (q (q (w 0x16840fe824097d7 0x17a42fe85dd0df2 0x196433288c10d66 0x6dc1c341fd8ae6) (w 0x9345f08323015e 0x2f5a120c35906ae 0x37c1ac4bd781c6 0x2fbe332868697db)) (q (w 0x147447c86450985 0xf6c1f0888e97e3 0x16cc2b9897487b7 0x2fce0b7819892eb) (w 0x2fd624481cd0aa5 0x20ea5fbc12309ad 0xc461e583cd0622 0xff2511ca23015d)))))) (q (q (q (q (q (w 0x14645b643fd808a 0x106c2684b6d8a3a 0xf7425b4bf989ae 0xc8e191828a97f7) (w 0x5ea5becb7d098d 0xe1c067846f0306 0xec01682c10592 0x1d4a5fec07b0012)) (q (w 0x2ffe42e8017002a 0xe2a600c3f31091 0x16cc5524c03854e 0x1adc5514aa58ae6) (w 0x13c0248bae980b 0x301e105825c975f 0x2ffa604c4df16cd 0x1d4a5ffc85d001a))) (q (q (w 0x66c0ca808302de 0xffe02283fe9817 0x29da200c0450801 0x1f9453d4a77901e) (w 0x2c0e07b8b0294f7 0x2b5a5dcc5c51771 0x2f6c46d4ad78cde 0x25762d9895c97b7)) (q (w 0x23a2548c3311521 0x216c46048e98bee 0x2f660078bd8981b 0x2db2120c3670481) (w 0x197c5be4b6d88ee 0x2a6623b8a9896fb 0x2d82506c4771419 0x198c5bd4b618cc6)))) (q (q (q (w 0x21ce331887296f7 0x2fc25cec4771739 0x1a843134bf18cb6 0x2dbe3248b6e8c4f) (w 0x303e23e84810b4d 0x13e2548c0e91521 0x18242f24c1182e6 0x27e2609c2a70bea)) (q (w 0x170453249f9845e 0x305648c88a694cb 0x4e260bc36906b1 0x16d45a44c1980aa) (w 0x1b1c36c81149837 0x307e0698114983b 0x269607881e51349 0x200433f85050ff9))) (q (q (w 0x22163ec831f110a 0x66c610c4fb1479 0x221434e83c5100a 0x2cd416c833f0bce) (w 0x1f6418f822b0106 0x243f88b73071e 0x274c28748858016 0x308e350888508d2)) (q (w 0x30960f380790335 0xb422f0c5e10709 0x3cc3b54c27853e 0x20bc615c2a31853) (w 0x30b623485f51552 0x6446168c2b05a9 0x30a2615c0fb063e 0x64416a82d90412))))) (q (q (q (q (w 0x22ba614c0fb063e 0x30ac6148b730bce 0x30ae2f88a3c9853 0xe3c3f887ad100a) (w 0x63427d876d0ff6 0x2aa20c6cc290fb2 0xb52614c50b0a1a 0xab43b54c2d8542)) (q (w 0x1272617ca37070a 0x30c631a86310b96 0x1d6a619c2ab0709 0x17c433f4c358136) (w 0x1f6261bc22b0fb2 0x143c49d8c398be2 0x28f44428c2313a6 0x13ec61b833f0786))) (q (q (w 0x4e2611c665031a 0x30f60e48c3b809e 0x34416d81151182 0x1b5c22484470566) (w 0x12e261fc4e90e6e 0x1a24481821b1652 0x3fc61e88c10752 0x7dc14e80af037a)) (q (w 0x17bc2df85e9187e 0x13cc4e987f11596 0xb4c0c4850f09d2 0x1f640e982d91276) (w 0x1e2c2f38aff0be2 0xf141e187c1147a 0x1fe419f898d06de 0x63427d876d0ff6)))) (q (q (q (w 0x258440087fd0cca 0x240a1e1cc230d02 0x19941d486890b7e 0xf142f88392878b) (w 0x83c3fc873d0e36 0x1a044b084fb147a 0x1a2c1768686878b 0x12e428c83c48973)) (q (w 0x17a434089610cca 0xf1627d8801147a 0x143c0b0846b0325 0x22fa235c4e915ae) (w 0x22fe2a7868b0392 0x2a640e4804f1725 0x1cdc36b88bf0a42 0x17a433287f9078a))) (q (q (w 0x11ac57f84fb147a 0x1ff4400868112c2 0xf2418f8c38878b 0xedc1e2878b06de) (w 0x13ec51e85ef031a 0x89461c43c58786 0x2ec36b8b9288d7 0x148428e8a990e6e)) (q (w 0x153c3c582db0a32 0x6fc0f1883b0aa6 0x17bc23587c1078a 0x1fec3fc8a3d0bd2) (w 0x20043fe84fb0eda 0x20c16c43c38786 0x17c43ec831f078b 0x11ae2f384fb186e))))))) (q (q (q (q (q (q (w 0x22aa45fcbf90939 0xbd431a4b298786 0x63c2a982d50906 0xc7c27d81bf1076) (w 0x1fec2f887d91652 0x13ec51e85e70eda 0x1cca1e1c8010786 0x1a741e583cd03ae)) (q (w 0x2e4e1c787f09653 0xc7c4f88c238fb2 0x143a4f8c76d0ff6 0x184c34b84f3142a) (w 0x30e634e83cf1076 0x30e2620c38f0fb1 0x1fec1e1880513e2 0x27c650883c38eda))) (q (q (w 0x1fc4508c16b0325 0x28f4235838f011a 0xc7c19487d909f6 0x27c43fd876d0e66) (w 0xf0c0f5818d0a1a 0x24a20c6c8050cca 0x27c4399818d0c16 0x1fec1e186a11852)) (q (w 0x1a743bd418d8eda 0x6540b588848787 0x30cc0be446b831a 0x63400481950892) (w 0x5f63fd876d015e 0x5f455481731109 0x234235818d032a 0x1daa046c18d0336)))) (q (q (q (w 0x5ac0b780af11ea 0x6543b687fb1846 0x2340c6819b010a 0x5ac39983c8811b) (w 0x1fec62087f1070e 0x130c3ff417d8eda 0x10ac4ed851507e2 0x1fdc58c84950b8a)) (q (w 0xf6425583dd0d42 0x291c4a988031002 0x16fc10c8a3d1136 0x1b43fe87c112c2) (w 0x17c407d80f706da 0x2014073818d0cca 0x1f643fd876d0f5a 0x2cd2235c17d011a))) (q (q (w 0x4043e0492981e6 0x63407b89db86da 0x236235817d011a 0x16f40bec3dd179d) (w 0x27c61948a0888d7 0x1ff4504c5f1148d 0x30bc5544c238cca 0x308c4004c2982e6)) (q (w 0x2344f88c238fb2 0x2ca41b789da811b 0x6343fd876d0f5a 0x402046c08d100a) (w 0xdb43e0836f031a 0x276e046831f0792 0x27c62fb85f51551 0x6541c482a31251))))) (q (q (q (q (w 0x2c7e0c28b1e9253 0x66c04480831851 0x291c2f38929163e 0x282c1e488010ffa) (w 0x276c3d688050cca 0x1db43fd808d063e 0x27c416a408d831a 0xa7c1c481730302)) (q (w 0x24a62828c2a831b 0x2014399818d1845 0x1db43fd883b142e 0x63604681d703d6) (w 0x276e31b845f0c61 0x17bc54c80c1149d 0x291c5d885530bd2 0x1f042df87fd0a0a))) (q (q (w 0xb424f8c20f044a 0x1f644f8833f0316 0x19c416d81bf071e 0x20043f88b29100a) (w 0x20ec0eb873303d6 0x293e046876d0ff6 0x6fc1c789f10fb1 0x2ca4402867105b6)) (q (w 0x1fec41d81eb1002 0x31024f8c08d0eda 0xcfc0798b35053a 0x1db441d8a4f13e2) (w 0x6343f8808d0ff6 0x293e0c68b9293e3 0x2aa258fc29d05a1 0x2bfc150829d187e)))) (q (q (q (w 0x17a4169893b1596 0x291c44285e70bde 0x285c3fe880512c2 0x1f045b98a4f0fb2) (w 0x1ccc41d87f906da 0x1e2c3fd876d03ae 0x1fc40f5880103c6 0xcec04689f1031a)) (q (w 0x83c19f408d93e2 0x161c442c0e7031b 0x14144f8cb8f17a2 0x2ca608280dc949f) (w 0x115a547c0e9151d 0x11042894b7381d6 0x279e1d389e68a27 0x4d24c5c0531315))) (q (q (w 0x199447c4b938212 0x179c10785869847 0x33a614c2d505a2 0x2af4558495792ae) (w 0x30ae4d5868a957b 0x30be325863d0699 0x1f3a43bc49f10ed 0x19041a54c398b7e)) (q (w 0x4c4137434b86a6 0x3dc19f43538696 0x29065188a408c83 0x2c057816b1795) (w 0x203a5e5ca2f0022 0x5245aa4c3f871a 0x263446a85cb0c52 0x3f20a4ca5706da)))))) (q (q (q (q (q (w 0x1a841e981eb03e2 0xcfc4268a4710aa 0x279e19689e69883 0x2174621c69d1381) (w 0xd843fd823913ce 0x5243e6866b1882 0x16b442c4c418bce 0x30fc4108c41188b)) (q (w 0x2c104820b058a 0x203c15982b10026 0x11f405684450902 0x10ec0f187b28563) (w 0x2142159c443088a 0x4e407f810b09ae 0x6fc159879700aa 0x30fe23e847f079e))) (q (q (w 0x116c620c2eb185d 0xf742848b5b0b0a 0x1a244cd84eb109a 0x19fc61f8821073a) (w 0x20fc2df86570cca 0x30fe42c8c0f0b8a 0x30fc623c9c110b9 0x98c12d8c0f0c52)) (q (w 0x1fec42c85e7015a 0x17e416282b10546 0x213261fc4450876 0x312e3328c49948e) (w 0x794428810b0f2d 0x11ec23f8569099e 0x1cea626c0ff08fa 0x65c0cd816f01f6)))) (q (q (q (w 0x1594626834a989f 0x312c42a87b3189e 0x13ec22184450876 0x2152626c6650cfe) (w 0x20843508c519892 0x303c1178c4d073a 0x18dc4df885d0cca 0x1f342e3848108f6)) (q (w 0xa8c16282cb187e 0x179c222843b0bf2 0x26fe3fd88590562 0x30fe240847d0b45) (w 0x2fdc07388370e75 0x7942728bcf00ea 0xfac627856707ba 0x31243d98855109a))) (q (q (w 0x28c222847b0876 0xb2c151847d0886 0x179c33f84fb107e 0x11fc34c885d0cca) (w 0xd841e540758902 0x171c03a4c4d9042 0x30fc2d785c50c52 0x21642fc82b1137e)) (q (w 0x213203ac4450876 0x26fe2e5883f12ba 0x21443cb8b091725 0x159c26c81bf03ca) (w 0x13ec25888551516 0x2c3c33f8c490436 0x21345f589230b0a 0x11fc21d85cd0f66))))) (q (q (q (q (w 0x11c4221844508f6 0x19942d785730b1e 0x31344df8a8b8f9a 0x11fc240869910ba) (w 0x11c42588a949727 0xcc40818350989b 0x1e5c626872718a7 0x11541e781bf0566)) (q (w 0x198433286030cfe 0x1614587821b0472 0x1734201859b1246 0x19842d785730b1e) (w 0x1f3411c89c110ba 0x2e4c3fd82610292 0xb2416286290b1e 0x2a2c62341498bce))) (q (q (w 0x18a40a48821137e 0x1b20a4c0750bce 0x1eca0a5c14b0056 0x1a8c2b2855d0336) (w 0x2f6c215814b0d32 0x25742c2883f07b2 0x11ec23f843b0902 0x11f422180a3088a)) (q (w 0x1f342da884d0ae6 0xb2662787b28297 0x111421d89ef03ea 0x1c9e22180ab0146) (w 0x1c9c2b2855d0591 0x1ac22184450876 0x20fc1ec8bdb0856 0x11ec2d8895d0b0a)))) (q (q (q (w 0x21342b985e708fa 0xac415185e70296 0x52e16289b30596 0x1a8442e8c4b10a9) (w 0x26cc0a582b18d3a 0x1d42f382c50292 0x1ecc0f5856c80eb 0x11fc21d867f09f6)) (q (w 0x526221844508f6 0x1d42fc414b8cca 0x303a03ac4450876 0x12042d642c58b8e) (w 0x248c42c42c988fa 0x26ce1c887e48e4f 0x2e4e222843b0bf1 0xd4246dc06b11b5))) (q (q (w 0x6141c54c4b81a6 0x313e4ae883e989b 0x92c13c88590856 0x5bc0c2873b067e) (w 0x20c4268be30716 0x8942f3847d08f6 0x240bd838a84f3 0x28c168827908da)) (q (w 0x9e611284430156 0x1a8442a85051099 0x19ac33f838d1042 0xc6c2f38279101e) (w 0x1f345c980750c52 0x171c4df885884f3 0xc6c240847b0c6e 0x2e4c3e685e704f2)))))))) (q (q (q (q (q (q (q (w 0x199434c885c84f3 0x1cea407c47f0902 0x29dc1c5816f041a 0x11b452b8821071a) (w 0x10ec31482850052 0x9e422180a3088a 0x2e4c18d820f05a2 0x18da014c0750f9a)) (q (w 0xc6c240847b137e 0x21642f389230052 0x1f345c98279058a 0x9e64ac8c0e8053) (w 0x422162cc3f10b1 0x11c3cb81371612 0x136421584df10a2 0x2574258883f17b6))) (q (q (w 0xf646248855109a 0x248c5f585850436 0x2c3c33f82c50ae6 0x11f4238847b0cca) (w 0xa441085bf0bce 0x11b634d89c0858b 0x29da4accc4910aa 0x10ec4ac866b070a)) (q (w 0x21744acc443088a 0xb1603a85e7058a 0x86439385bf04f1 0x18dc17d831f0fca) (w 0x9e62f3847b0902 0x9e2393c23913cd 0xa42f382c50562 0x3144407814884f3)))) (q (q (q (w 0x9e42f386290cca 0x52613c8629188e 0x130c1a4840704d9 0xac628e88f9098a) (w 0xac411789d710a1 0x192c32186490b5a 0x171444c858d107e 0x120442a892310b2)) (q (w 0x8642d7847d08fe 0x290c42642b18cae 0x248c42c85c5107e 0x194462342c58b5e) (w 0x7940748796880f 0x2f3c39b856d0d5a 0x1424280885516b6 0x1ecc4268c4907ba))) (q (q (w 0x2174332867f09f6 0x10ec2e2883f1382 0x110c222847b08fe 0x21724dfc5af08e2) (w 0x26fc42c89591516 0x179c16282130436 0x9e4314826300ea 0xa601481491042)) (q (w 0x10ec3d981e30799 0x153a03ac443088a 0x9e628e8149973e 0x18ac159c2b30791) (w 0xda403a42c586d2 0x17c40a54075858a 0xc7c3f289c110ba 0x52e35086350d42))))) (q (q (q (q (w 0xb1623d80290902 0x293a314cb150269 0x256642683610be2 0x17141fa897b10b1) (w 0x1c4441f86490e56 0x2aec4a78985111e 0x141454785af08e2 0x88c115873a92f7)) (q (w 0x17a44bd80e7067e 0x19444078a470bde 0xc7c4fb885d16e6 0x21341b089590fca) (w 0x11f423f84bd17ee 0x1d43cb82c510aa 0x21324bdc5af1042 0xc7c4fb885d15fe))) (q (q (w 0x25643f249bf86c2 0x21544bd8851137e 0x16bc03a8797058a 0x17c415840759042) (w 0x310c42e831f0fca 0x8e416488588563 0xb1603a87fb045e 0x1672159c36f0565)) (q (w 0xac415942c9897e 0x1d43fd88210a86 0x9b401181368563 0xebc5ef8baf16c6) (w 0xd441a58c3d075a 0x17c449142b388e2 0x171402a883e92b3 0x2f4c428497b84de)))) (q (q (q (w 0x1e5c15989bf81fe 0x310c42e86650562 0x208403a87fb0cae 0x1e5c159810b0b5e) (w 0x217433282c50562 0x195c41085af1886 0x311203ac0750ff6 0x2152158c22f0472)) (q (w 0x11ec24080750296 0x263203ac8210052 0x23840a5c0e7041e 0xace28283dd129e) (w 0xb62162c2251319 0xf124e0c2270062 0xacc42643c5844e 0x1a8442a87cd1042))) (q (q (w 0xc9442c883f0c6a 0x1d43e685c70b96 0xa423d84811042 0x9bc207805880eb) (w 0x1af41fc821b0b06 0x2fac48182eb0e26 0x17bc2f48a990e6e 0x14642a38549147a)) (q (w 0x72c4cd88f90d12 0x199432884710776 0xcfc16083848567 0x2ec24ebc0f706ca) (w 0x21342f785e91532 0xacc1df839f1892 0x30f2159c2fb0cca 0x21343cb8aff137e)))))) (q (q (q (q (q (w 0xefc1ce87fb13ae 0x29dc3d982b3039a 0x1f9418d87cd071a 0x110c222843b0722) (w 0xd2a159c5af05f6 0xacc31a49bf8472 0x11ec24086810d46 0x150c03a83b70052)) (q (w 0x6540a183748567 0x3cc0b7833f01ca 0xb6416980830fbe 0x275e3bc80ab0146) (w 0x5bc5f982c70715 0x88c115873b01e6 0x120434c49d793ae 0xace159885d08fe))) (q (q (w 0x1944203869b10b9 0x88c62682d6880f 0x3cc07d87df0e76 0x2a2e3bc80ab0146) (w 0x18d40c985610331 0xe2c5c9c2c1058e 0x8ac111873b02de 0x11ec2408a8b067e)) (q (w 0x12045c94a8b8052 0x5bc1c5802908f6 0x1cee11582230e76 0xd7c2e68ab917ad) (w 0x11f423f84810b5a 0x8bc4bd825c9573 0x20c16c82fb1572 0xe1c1c28a2f0fbe)))) (q (q (q (w 0x2ac051873b146e 0x16bc0148779015a 0xd943cb83630f9a 0x62c2b6473b9516) (w 0xb4c16b862b0322 0xce407980fb0fbe 0x29dc3d98a8b0e76 0x10ec1c8838d0fca)) (q (w 0x28c222847b08fe 0xa43bc84430156 0x2ae159885500ea 0x20fa19cc0bd1181) (w 0x1f3429585cb1722 0xc1406080b90ea2 0xb8c4f688c10d62 0x217434586890ba2))) (q (q (w 0x120417d86350d36 0x16bc014847108f6 0x1f3239dc855080e 0x71c3cb837116be) (w 0x11c422d88c1123a 0x2d840e84779877e 0x14ac3bc809105d6 0x1a9c35886e50ea2)) (q (w 0x11c434586890ba2 0x11b442e46e5877e 0x16bc39d86e508db 0x29dc3d98a8b080e) (w 0x215422284430876 0x1cee569846c8dcb 0x1a9c11c8705060d 0x6ac2e889ed0696))))) (q (q (q (q (w 0x1a6c42e868b0d12 0x1cec1df82fb0c6a 0x12043728095011e 0x101c014847108f6) (w 0x2132047c855056a 0x1b962e5883f10fa 0x133c07f82b10695 0x11f423f848109b6)) (q (w 0x2144291846c8563 0x1b943e683750562 0x13b63fd83b709da 0x2a2c276899b08d9) (w 0x2ac1c68a770f66 0x110c21d8075080e 0x13b61598855088a 0x19fc27685ef011d))) (q (q (w 0xacc05587fb071a 0x18ac2b6408f80ea 0x11fc1ba89d703ca 0x13b6545802908f6) (w 0x171c2e58c4f10b1 0x29dc1db884d09da 0x1114221843b071a 0x2ac3d9867d09f6)) (q (w 0x10ec03a82b310aa 0x11b2276c4450886 0x2f1442e446d8cca 0x18ae23f8481073a) (w 0x1f94276846d011d 0x2ac3fd862b0722 0x1d603a82b310aa 0x1a8a047c4fb0329)))) (q (q (q (w 0x17c43f2831f0d32 0x11fc240884d148e 0x18cc055c80f10aa 0x11ec01480750c5e) (w 0x18ac15842b38902 0x11fc267811f0ff6 0x7943d942b188fa 0x10ec4af84fb0ad2)) (q (w 0x110c222847b08fe 0xac4428884d08db 0x109c46d83d90f9a 0x13b6410847d08f6) (w 0x20fc42683dd08d9 0xc6c3e6446d89da 0x21441c887e50562 0x26ca158c82108da))) (q (q (w 0x11ec01486330636 0x168c42c446d8902 0x3dc519819a89db 0xcac1c687b314ee) (w 0xac42b2855d08da 0x10ec15986a11042 0x110c05680a3088a 0xa403a862f0c66)) (q (w 0x294a051c48108f6 0x8bc607885907e6 0x2b602a85c304de 0x248a158c6af0d89) (w 0x2a3c09b867d04ca 0x8d415880d501b2 0x10ac06a88a48567 0x9bc10980470562))))))) (q (q (q (q (q (q (w 0x15cc32782b304d6 0x11f423d85b91666 0x127c056883f09da 0x199417d847d0902) (w 0xc6c3e6869b10ba 0x1a84410838d080e 0x2e9436140ad8682 0x2b4c0e388b5164a)) (q (w 0x20fc02a89350272 0x2f4c07f84cd09b2 0x214461f885917d6 0x11f4238847f015a) (w 0x1a6c42e866505f6 0x101c319831b0f9a 0xa431786a11042 0xdd4426848108f6))) (q (q (w 0xe3453b87b31516 0x1e5c22184450876 0x18bc35088210146 0x120403a86330636) (w 0x20844d9802908f6 0xa403a862f0d42 0x18cc055848108f6 0x11ec01480750c5e)) (q (w 0x3fc26440298902 0x28e105825a80eb 0x162055c5770409 0x78c1e440ad8d7a) (w 0xba413542b186d2 0x3ec04181988567 0x101e03782808657 0x10ee00286f5043d)))) (q (q (q (w 0x22ca221c6b50e61 0x1b5c08a44458042 0x153c228855088db 0x11c6133813888a3) (w 0x1cc223dc3f10821 0xbe223ec3090e16 0x198c3db447f8542 0xdc0cd44818f4e)) (q (w 0x13b604482d11442 0x221a315c53f09a1 0xa405746c58052 0x1b960148910815f) (w 0x77237ac0291151 0xa448b41dd8052 0x1cce01487328e17 0x28c239dc0291331))) (q (q (w 0xa445c47798052 0x1eb601487ac8f2f 0xe0a00bc029002d 0xa418643838052) (w 0x1f360148972861b 0x523f2c0291071 0xa400640158052 0x189e0148626801b)) (q (w 0x2c1a3fdc02916a1 0xa4189480f8052 0x208601489248627 0x2e2241cc0291075) (w 0xa4511483b8052 0x21360148bd8907f 0x49a120c0290481 0xa449541278052))))) (q (q (q (q (w 0x21560148be090a3 0x290242cc02911b1 0xa45e5485d8052 0xa6014831090fb) (w 0xc462a984eb0a5d 0xe1a443c60f0b49 0x6a409c48a997ae 0x22e630980ae9167)) (q (w 0x2366020804509a5 0x4e2381c5c50e05 0x171431748db81fe 0x95c1ab49118c1e) (w 0xc76307831c922f 0x168a488c4951221 0x343af49258b8a 0x1532495c015002e))) (q (q (w 0x5c00c49358916 0x1d824b9c015001a 0x25ee0068015002e 0x6640d980c503e9) (w 0x5cc4b94999832a 0x275e2e388869367 0x21a2046c08d0f4d 0x902511c6530caa)) (q (w 0xf2a120c367143a 0x28ce34e8a31864a 0x29062e3860f0b4d 0x1a5a033c067015d) (w 0x1e5a529c5fb0a2a 0x343b94797943a 0xc840f086de9517 0x1e5e1b587968dbf)))) (q (q (q (w 0x1d6a440c3131101 0x340934ab9800a 0x2c1e4e98c10824f 0x1dca592c1e1015d) (w 0x171c5de4b33802a 0x7b40ed80ae96a3 0x118e231850e96bf 0x104a29dc53b0d31)) (q (w 0x1b7c37246cb8d96 0x2e260b580ae96c3 0x2e46285850d12f5 0x2cce00680171665) (w 0x10aa5c9c07f0335 0x25a25cfc02d0076 0x18ac0724bbd86c6 0x8ac3a9462b8246))) (q (q (w 0x14fc5fb4bcb8446 0x24325e9c12301ca 0x28743724bd9822e 0x12e422d868697b7) (w 0x1a9635286cc97c3 0x153a366c0ed159a 0xf7c2594bf7838a 0xf74503894e87bf)) (q (w 0x30fe1178ae2981f 0xefa621c3d709ad 0x311e2a48c4593da 0x1ab2624c0830ecd) (w 0x113c5b54c4d8426 0x1534336866f07ee 0x147447c8bf112be 0x2a8623a8aa096d7)))))) (q (q (q (q (w 0x193a627c51d170d 0x23e42ea83a11706 0x1c425c1c66d16ae 0x31462a7845109fa) (w 0x206262ac6650d11 0xd944a64c57871a 0xe4411587e898b3 0xe344f54c5b8ec2)) (q (w 0x8ac4844c5d9336 0xd9419f8bd90032 0xe3440a4c5f81ee 0x318e2828c0e98c3) (w 0x2c6a632c36506b1 0x1de416a4c678a3a 0xe14179825c98d3 0x1de416c4c6b86be))) (q (q (w 0xd7c105838498db 0x73436b8ab098df 0x259c58d854f0222 0x31c653383a10a3a) (w 0x3c0b789c5015d 0x19e01f8066938b 0x11442a88305155d 0x1b640884c73877e)) (q (w 0x7345c086c715d2 0xfcc22d4111838a 0xefc2288c7305fe 0x19bc301811108ea) (w 0x147447c863b0cda 0x31aa088c475093e 0x319c3f44c7398de 0x94c14e820c98eb)))) (q (q (q (w 0x31e60ea819298ef 0x153a63dc5930c9d 0x31fe4cd8c7d8776 0x27f2638c50518e1) (w 0x15345698c81817e 0x1792641c4b90a9e 0xbcc60345e5854e 0x32161c28357180f)) (q (w 0xcfa643c50518fd 0x3dc5178bd918b6 0x31fc4f587b70fd2 0x3164282838d0722) (w 0x2c5458d49eb86ca 0x27ae4f5851d06ca 0x316e4f58c5910bd 0x287439dc0f70e75))) (q (q (w 0x13ec3da87e71913 0xd944088c7f0722 0x27ac62d8aad0a3a 0x1ee45178c5e93d7) (w 0x27ac484838d102a 0x209428e8c8293d7 0x4ac332850518b2 0x208c4f58827103e)) (w 0x9eb93d6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222653386473476),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(20,9445602261633785372806),(23,13691822217),(51,905319193217540233),(54,756688309946753156),(55,900803498022609028),(56,900812294115631236),(57,900812294652502148),(58,680108421227929670),(70,12953501750),(71,720662262378037341),(77,1824000733125787664),(81,819750801170038951),(85,225203073663139875),(86,14647039066893768007684),(87,95668115996806),(128,8117405154332609019945),(132,215425142586392244015402713092),(136,1416237532560520225133355185105765710300381207),(142,999917878961758361),(147,631420150498008126055739801686),(148,963857191877664914),(164,7121271971546856669276),(165,106114213781525),(190,486445940065509396),(198,12349243429),(221,7969961822626277163157),(233,8707732492637753811089),(238,1013405584475758726),(254,172880558031892476178210154637321226666000),(288,869297544702009501),(301,819750800968704162),(302,1035923583082487970),(303,1035927981128999074),(304,126456052408487),(316,58337459990928342710452311),(325,70125113957525223174865041),(327,831925025987217026776547139600),(329,32438747471907),(330,8117346603139205333137),(343,128654404575399),(344,869295345208893593),(345,3837206520499544596516),(354,106114483298452),(356,292185285143130405016711774231),(376,77380624464303882124443856),(379,1076460377775333538),(390,58337570675921678262050950),(392,866596112242180292797012377630),(393,97318121750662),(398,140203236532439),(401,70125113998062017867710609),(403,3173164278886158188548),(405,990887036314665093),(410,4501537032622934810643),(411,58830851776553),(412,262470492037476323446537592862),(421,34088551759894),(425,257510268550921167363929022489),(430,828762947891486873),(446,89070979162196),(447,12885590075),(449,6899866003371560403078),(465,14610172621787475927056),(469,572022027821768727),(473,4686022498755333808183),(474,311984466277949306299178270736),(481,140203504943297),(482,8707655931444424056965),(490,887298196832829572),(491,109412279795844),(493,32039854985041848589107218),(495,414377900465790981),(501,13691846853),(502,13423386756),(503,13691822212),(506,179226167279687),(507,179227241021511),(508,179227241136199),(510,14362935495),(511,15436677319),(512,15436792007),(515,4056937535863762914958918949142660),(534,8560262138234951237764),(540,1824016129241759820),(541,1623493642814782324740),(542,923326993851793540),(545,179772432990212),(546,193140409339130255956431208457),(547,986377388634980484),(549,128657491853447),(552,53332622811168),(555,468421093242339333),(557,4095654622005155168302),(561,123160135155909),(565,59379332751380),(566,14647102133782165250066),(568,1807965588250882678806),(573,896273505350877192),(574,12064458881523320717328),(575,8781708621766947348646),(576,117659959263351),(581,1513254010118275088),(590,1008921229187940496),(596,14647120165776485146642),(598,4501537032622934736915),(604,572024230804963375),(608,292185285143130409415026720791),(618,8523395679932774949014),(630,61963942288379895728021637),(648,15034196124),(649,15772418269),(661,12913153249393756520478),(662,12913288357932669026334),(663,12913288357382577635358),(665,126454710050918),(669,140203706245335),(671,139653010940059),(672,1144037465621446814),(687,8781713156156256133296),(725,8781690628810659405990),(745,1071986469458272429),(749,53332488216599),(752,15906726075),(754,1071986469458370733),(770,1648378493627318318),(771,1648386740300103726),(778,1148547663124029610),(779,140754603040943),(780,140754603008175),(781,1144045712696983726),(787,9408852908467262062726),(788,828762938897801236),(789,76775054659769703767113875),(797,69826371108926),(799,205521622862499596563317391364),(800,101166076895385),(825,106115154444448),(826,184661330094096389),(838,468414498119122961),(839,531476438915391510),(850,152284642295812),(851,1751958535203831884),(852,216056316706820),(853,3320567072149536391172),(854,218255339962372),(855,220454363217924),(856,1806001730732277836),(857,1783468336479453200),(858,224852409729028),(859,1842015131635269648),(862,3252489),(863,3350793),(864,1751943139087859728),(865,1765453937969971216),(866,1013405584475791494),(867,1805986334616305680),(868,14646976032994008252434),(869,2109623164542644871220977918410760),(870,20273120517570417980819452971905597444),(871,3219733),(872,3252501),(875,3252503),(877,3350807),(878,3219739),(879,905318643394617489),(881,3350811),(882,842268248611356806),(886,3318049),(887,828743702545236036),(889,3252517),(890,1013416030708703366),(892,3252519),(894,3350823),(895,3219755),(897,140203236450505),(901,842268248611332230),(902,15052948535398095282194),(903,3219773),(904,1769972933713313868),(905,3252551),(909,3350845),(912,311984466314865314643757482000),(913,50583642480708),(914,89070240825423),(915,572013781484757033),(916,3252549),(918,3318097),(919,3285319),(921,106114751643782),(922,436896996973273119),(923,1783483732595425356),(924,982955825293259964260374749202),(925,8117409660680814141574),(926,1837526928123871308),(930,900808995714924616),(932,774708206148550700),(933,756693807639068712),(937,1144003375592931454),(940,89070912028804),(943,1035916984536039526),(944,963859390498111574),(945,864780198695960640),(947,89070240825428),(949,819744202422255670),(951,12483108922),(953,729666712316706840),(956,97318390186118),(957,140754603040990),(968,423386199433338905),(971,100616656593040),(982,9408708775135029731462),(985,128657491853468),(995,65893984305373307922112576),(998,869292046472691846),(1007,463041867043928677747883294852),(1010,981896881503576211),(1018,128657491853396),(1021,64986884076261718388637830),(1028,1053966022695403578),(1031,71335257415371104779002013),(1037,8043699253277296517204),(1040,8523265057397478129798),(1046,8080516166485946712196),(1047,121510733242538),(1048,549504031228649507),(1049,62870636635070970534658181),(1050,14698373277),(1051,71636086715060426458071173),(1052,869290396399935622),(1053,77378373727306169065906310),(1055,7932928714643535429766),(1062,828762948428259472),(1064,797232802361991302),(1066,7121271971552024567942),(1068,869292046204256390),(1070,7563944286425543966854),(1081,423386197889835030),(1082,633895425966095133300089233584),(1083,4353823461296977666073),(1084,391858252256043033),(1085,4058752127206357917737),(1086,56523702268096275570393232),(1087,900822186230169658),(1088,69822255308815611099938950),(1089,17181958319),(1090,12348334101),(1091,140203303690406),(1092,17114603742),(1093,23575861470594267242283024),(1094,9445602257235738886297),(1095,32039854985043495507607556),(1096,8523404677778193956936),(1097,680108419080183858),(1098,193135270371347694958948777988),(1099,94569275629715),(1100,486445940937695273),(1101,59380540481577),(1102,140750441808041),(1103,8707655931444088512657),(1104,71335257271255916770336908),(1105,515036254982392440542709620756),(1106,108307600261140),(1107,463904850171019305),(1108,117660294774935),(1109,140750441783456),(1110,130304678666381),(1111,14832058476),(1112,12550660253),(1113,283744370790965256),(1114,126457260343401),(1115,67627213717540),(1116,1148549307223376006),(1117,100065961246871),(1118,262472306053458114634320543774),(1119,576947766344208384896357548176),(1120,32039854985043496313012240),(1121,4686022498754260066359),(1122,1004422574141300882),(1123,101715093749800),(1124,8560158546095726968968),(1125,837758600931737658),(1126,95668115996756),(1127,8560302678878136615048),(1128,8560050449808729776264),(1129,97318120980524),(1130,869289847181066376),(1131,47834460618772),(1132,14497276039),(1133,83015275585544),(1134,8560158545546373832840),(1135,869295345141883030),(1136,6912770084),(1137,1044941228033253512),(1138,17181958375),(1139,1044936280230928520),(1140,923333042709495965),(1141,8560118008751278309512),(1142,8707705472689861066915),(1143,3286111874179291240596150509764612),(1144,8560118009301034098824),(1145,12550791341),(1146,12550791331),(1147,12550676639),(1148,572024229395619902),(1149,68009493651589786521206920),(1150,53332018757652),(1151,9371810715761507786807),(1152,140754602959063),(1153,499956736397221924),(1154,106115221495968),(1155,7416419876731041923208),(1156,123156845822017),(1157,554626153516774707917492453380),(1158,842259452048605331),(1159,1040453574143320214),(1160,9445881513402145972425),(1161,69822948237334),(1162,725165861937872960),(1163,127005942538403),(1164,69825297104947),(1165,61030076842052),(1166,35738288791561),(1167,140203706245307),(1168,25993897523213369436422148),(1169,7248601124),(1170,130857387499718),(1171,129208187412678),(1172,69825498619949),(1173,1053968771273293926),(1174,1153027618821578897),(1175,121506639339669),(1176,463901001410486308),(1177,968375087236694169),(1178,101553347939368097936900112),(1179,128655344099495),(1180,531457195314110505),(1181,8707786537483153735837),(1182,752166015937077318),(1183,101167352062115),(1184,9445795929614049476777),(1185,455615133428830169469295992983),(1186,8117490725474308169876),(1187,100616656593046),(1188,118209782292633),(1189,328785314934104084),(1190,118209849516185),(1191,50583239729172),(1192,47834460659732),(1193,468421095054409748),(1194,436884899660742676),(1195,4219177000815758872965461175509028),(1196,6912581668),(1197,3579096243393221804052),(1198,59380540809289),(1199,50583374045252),(1200,17047142519),(1201,127558851551271),(1202,463906499706937385),(1203,50583374045204),(1204,127005942538409),(1205,9445795942808457650352),(1206,1004422576154566802),(1207,531485236149411910),(1208,391843406298685460),(1209,1053965472738410592),(1210,531481386717618214),(1211,391847256133091353),(1212,752158315597078536),(1213,1053962173935091798),(1214,118210788769887),(1215,193135270555792614949463916548),(1216,67626139820052),(1217,1071984270166909129),(1218,53332018872340),(1219,31133492715770148257153028),(1220,999917328266346633),(1221,3837359656632314044433),(1222,106114214822036),(1223,129208187412646),(1224,247711724743057416),(1225,70125113957525223174881433),(1226,391843405828882440),(1227,8117346601489669456017),(1228,554663635604186041877978603668),(1229,69826907979838),(1230,7248511027),(1231,531478088451285062),(1232,140203236335782),(1233,15503581353),(1234,8302025727902194278547),(1235,842268249215500451),(1236,131403183644834),(1237,118761684983831),(1238,837765198806908986),(1239,531472590490353686),(1240,67626139820100),(1241,70730425507637967457575008),(1242,109962438172777),(1243,1153052360249286801),(1244,1053966022695256104),(1245,123156577460320),(1246,130857454854279),(1247,463904850170945558),(1248,8707655931444423991429),(1249,8560284664479895593158),(1250,463042169349179571497212215443),(1251,101167352111273),(1252,55617339931263982684496008),(1253,468421096061042709),(1254,7084369471806633083028),(1255,59380138156052),(1256,15772115117),(1257,14832853179),(1258,14905257468874591666192),(1259,140203236073638),(1260,1040453574210543817),(1261,1153052362061488304),(1262,140754602934447),(1263,9445881512850846253229),(1264,140750441807905),(1265,9445881510651823202480),(1266,1013420427010170904),(1267,69822948237350),(1268,106114214789273),(1269,76775054551665718510739574),(1270,4095654622005155168305),(1271,130307162087642),(1272,828721712044146773),(1273,1044962120431427623),(1274,102816082665626),(1275,140200686059696),(1276,127558851878951),(1277,29017097651082266016989200),(1278,23576414872910430543740944),(1279,29620711947609596695445539),(1280,292183169190877664491053064261),(1281,9408902454662783312048),(1282,140200685994144),(1283,3837337145231112699925),(1284,67076719550509),(1285,123708011552928),(1286,38387305910397901178519568),(1287,10256772556582583205911),(1288,6899802946929463296140),(1289,123708011552925),(1290,1153052361323290800),(1291,17114341551),(1292,17114710241),(1293,65289410679062857581273236),(1294,12349530247),(1295,1499271),(1296,995408229403304106),(1297,15436791927),(1298,1153027619761160345),(1299,101167351980185),(1300,8302034753246343725209),(1301,1004372544080232510),(1302,3837107434709732958216),(1303,12550774947),(1304,140750441873577),(1305,140200686059689),(1306,727947130590235460932083179554),(1307,12550643859),(1308,68009493773190824952250516),(1309,118209849516179),(1310,8523710556),(1311,59380607639588),(1312,1148544911861424294),(1313,486445940065509412),(1314,468421095860019270),(1315,67077457846357),(1316,17114710111),(1317,8818075149170713051174),(1318,1058442681066487971),(1319,828721712044187733),(1320,3837386668332527419400),(1321,140754602025055),(1322,35667149065321336745279526),(1323,1044941227764793508),(1324,17114652865),(1325,869295345208991904),(1326,633902075020948267349203140680),(1327,25993159635432724009992196),(1328,141300197458016),(1329,4353854987594686193689),(1330,328789164097347592),(1331,6510313551),(1332,531485236149411878),(1333,3837170490052855488520),(1334,414377899861377029),(1335,193135270371347692210505252868),(1336,9445881431478730416153),(1337,257510570782376071020819980296),(1338,140754602959067),(1339,1053962173263855674),(1340,314460346208932596312183013380),(1341,1053962173263740972),(1342,1076430138118160478),(1343,33549388792942766262992900),(1344,999917878961684551),(1345,382846105198862344),(1346,990879889488969861),(1347,33551602663459632055566352),(1348,4686022466316049661978),(1349,70730204146695338711990296),(1350,1053962173263904832),(1351,50583239335955),(1352,382836206641291283),(1353,3837107435809445978117),(1354,1582164136393311396620385390854148),(1355,436871705521192977),(1356,38387305919409498479771664),(1357,468421095389954068),(1358,382846103252664340),(1359,56629546901545),(1360,3763460089245669244944),(1361,15053020599040051159118),(1362,56630553681956),(1363,572010484828979259),(1364,1053962173263822902),(1365,1008892082800304153),(1367,32039854998555396720361488),(1368,14610393306415957008400),(1369,55312193386331940579385352),(1370,52292240511490192059736196),(1371,120960977158239),(1372,201762665545732),(1373,53332421550100),(1374,21103563432003405450352213268600471568),(1375,1053962173263708200),(1376,101166680801413),(1377,6051198665896525602885),(1378,572010484828954679),(1379,38387896044061079367925786),(1380,3652860693447008468996),(1381,572022030372134943),(1382,302093036734617024374298140693),(1383,69827176611919),(1384,3505034512886631948292),(1385,572024230804463647),(1386,1071983718397567139),(1387,572010485097603098),(1388,52232909922324),(1389,427877700808679444),(1390,292768063391211537),(1391,4686004451915929427988),(1392,14462679751585358856222),(1393,797194311400996900),(1394,105784551419031454325391380),(1395,89070979162191),(1396,46734747738132),(1397,490942942623146004),(1398,6510207008),(1399,20273120522523690143952381524675018756),(1400,184665178586120197),(1401,46734680629268),(1402,101553347930352102320373776),(1403,436899747496984607),(1404,4353900032386247475235),(1405,436900847009046560),(1406,3837251552646923583513),(1407,572010484829167641),(1408,257511175503540295367609491477),(1409,89070979162136),(1410,468400752277372933),(1411,122060489056413),(1412,292756517445337105),(1413,283744370790965268),(1414,837758601670074426),(1415,59380607557667),(1416,14462819353826146312208),(1417,533583854794051463074821556128477234724868),(1418,12349530135),(1419,6789226035034750001188),(1420,9445746397716005068960),(1421,51682885672982),(1422,4501537039771236974642),(1423,6494042138999314997388),(1424,8707921645472109142180),(1425,129758144053359),(1426,6420192104062886551686),(1427,12953510054),(1428,26297162067840549613895699),(1429,4353697344013394501654),(1430,71334740861516989100040349),(1431,59243748473242993550229637),(1432,468400752277127173),(1433,1053962173263577112),(1434,819744202623696950),(1435,486445940535369796),(1436,807172572763133262769930436646),(1437,140750441865376),(1438,2393517470617405200426043208499204),(1439,3837170491702391414819),(1440,2150158272886847717526312782544900),(1441,1346637318593495086),(1442,631417430340982836227918454809),(1443,486439342995742761),(1444,57181181681705),(1445,531457195313979417),(1446,3837283095438648746009),(1447,123156175167584),(1448,9445804952208480247977),(1449,436879402505281544),(1450,1153027619828375712),(1451,572024230268117079),(1452,572024229194113079),(1453,59380809400388),(1454,69825297129527),(1455,869290396399902854),(1456,7416433385879851180166),(1457,216057726263300),(1458,572022031244574771),(1459,8560302678878136598664),(1460,819743653069250706),(1461,2576118588751622079841602439282750),(1462,38387305919409498479984711),(1463,257522661147534504764931063812),(1464,2393537275542229060697059556999172),(1465,468421093242380293),(1466,12282306723),(1467,436884902143983641),(1468,1807965587151371051028),(1469,423386197889835033),(1470,4058752127208035762198),(1471,6789163018732611969033),(1472,38387933023129164310626320),(1473,378415095904105938629720321260302410907671),(1474,4686004471159463534630),(1475,531476438915391558),(1476,6899865996224600604806),(1477,140203236311206),(1478,108309143945314),(1479,7248568412),(1480,8634089657922625970262),(1481,8117490718327281189009),(1482,56221544649715656311455884),(1483,53332153114644),(1484,314468809833471633321965903888),(1485,59380607975492),(1486,32040113316027771239383056),(1487,8560226109437932511365),(1488,33551602663468981058895918),(1489,14499672296930857369604),(1490,1769961385082691605),(1491,14499523666597409636360),(1492,3800421139085892444185),(1493,269898132273188600697281724420),(1494,531472589483565078),(1495,193135270740314107678650736649),(1496,53332622876704),(1497,436900846606229529),(1498,4381532824272802590414346522083366),(1499,292170473846228521325665894420),(1500,129208120172745),(1501,311992929939422362203222278174),(1502,15503646889),(1503,4353895523839958990921),(1504,553990587083579417),(1505,53332622319625),(1506,140203706294494),(1507,4353900032388126613551),(1508,7969822189595405746312),(1509,1144009424182067326),(1510,572022030170857527),(1511,486445940065468436),(1512,59379802611732),(1513,76775054655256758290907283),(1514,1071983719471456422),(1515,117658147291287),(1516,6899906528621112754323),(1517,6899911046515733536912),(1518,4686022498754461417503),(1519,970583378695953346030840692752),(1520,314473646569893875051563532364),(1521,15906414724),(1522,1148539962314285218),(1523,1144007225158811774),(1524,9445777915215808602288),(1525,572024229798092847),(1526,101167351898259),(1527,69826908110942),(1528,572010484829044798),(1529,8117409651884117090444),(1530,436899746289295377),(1531,436900847075991583),(1532,1049460773398061206),(1533,46734747705364),(1534,36225682133948456856493475803564220549),(1535,1144042962843959422),(1536,9371846778646071795783),(1537,129205167038618),(1538,262472608211103519598444789776),(1539,126455314186407),(1540,8560302670631463493768),(1541,5152276789468475225108085965226110),(1542,628911625031406149845175746576),(1543,468424944486260772),(1544,999920078253678749),(1545,129208119943341),(1546,4685936917165052977193),(1547,106115154256022),(1548,328785314934104086),(1549,56631425867817),(1550,212949262803023434589264822288),(1551,10256777044239291965461),(1552,14832099436),(1553,69825498636350),(1554,8117436673481881297029),(1555,6899875013320668119180),(1556,6494033130149181718626),(1557,65289926931165901346029591),(1558,8707921645472109142156),(1559,54429986775078),(1560,633897239908253892453684551824),(1561,15772115119),(1562,1652863947285708816),(1563,6715358009894504202294),(1564,11275149396),(1565,184665178586136593),(1566,436871705521209361),(1567,797228950245154852),(1568,499953988624900143),(1569,8191322731717434949764),(1570,274854729019115365489751605280),(1571,18445188629502782784235234713533947966),(1572,6383303118964600709204),(1573,4353679326865300561939),(1574,1787951594537631748),(1575,4686004472810408943686),(1576,118780872923781789446160416),(1577,531454995149824019),(1578,69826908110910),(1579,139650460008513),(1580,14429905049),(1582,628941247698915801787825397822),(1584,123157785346113),(1585,468427693265330212),(1586,12282175638),(1587,572010484829167638),(1588,8707642418995536167046),(1589,8486344547653301584022),(1590,8707642415697001283718),(1591,102816619454614),(1592,314466089639728555114008854552),(1593,1035930730914709654),(1594,64683877601354501627150358),(1595,824254950687408291),(1596,5866771765253798789260),(1597,36876591429803774273183794),(1598,436900847075991615),(1599,4686004472810878763073),(1600,24483625827527406611841048),(1601,2576168112700238546999184349200408),(1602,1035930730981941416),(1603,4686004472810878705729),(1604,66497819989851120342376601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2285773,get4 s2285773 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2285773 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20643f78bd91795 0xd941c68391067e 0x127c4c280e70f7a 0x20ac4378c5910d6) (w 0x27ae4f5886513d6 0x2a624bec97d0a9d 0x2ab63448beb0bfa 0x28ae3228a2b09ad)) (q (w 0x2952592c1d51649 0x1d9a5e5c355045e 0x1d8a5ecc2210452 0x6262dc2210452) (w 0x321a62fc2210452 0xc640574c878a3a 0x129c06984c69917 0x323e28c8afa991b))) (q (q (w 0x204a648c4830aa5 0x3042a84c93872e 0x321c6498c5c992b 0x324e1c6881098bb) (w 0x321260dc5731835 0x5ac63c4c978b1e 0x2e0e5c18c5098f3 0xd62628cbc304dd)) (q (w 0x1d45e54c99822e 0x2f2e2b98b4880eb 0x1d62db83f300e9 0x2c6c26483f31081) (w 0x327620f83fe9937 0xf7464fc5050965 0xc145824ca18ffa 0x1b645b18ca38d8e)))) (q (q (q (w 0x180c29081130daa 0x21ec198891908f2 0x329611c88a7137e 0x4ac2dd8a2b1942) (w 0x14fc1c34ca193d6 0xe741cb87f109ae 0x100c1ff89eb1942 0xf745158c9e8a7f)) (q (w 0x1f043e7839d1457 0x100c1ff89eb0a7e 0x14543328c828a7f 0xe4c38d84d71546) (w 0x23842cd82190bfa 0x16ec4f383dd0ae6 0x1fcc3e288230472 0x27ac095853f103e))) (q (q (w 0x1fc229fc40307fe 0x1382551c39d072e 0x14fe0a384030a7e 0x1f241ce88b51949) (w 0xe746524c838fee 0x1ffc3e88c9f8b72 0x320e0958c8309ba 0x320c40e84dd1049)) (q (w 0x211a29fc9eb0a7e 0x13741ce83ff1456 0x20a443488631006 0x14fe4f581470a7e) (w 0x229c26281110ff9 0x23e45f889190c8a 0x165c31d41118a3a 0x2d64323834d189e))))) (q (q (q (q (w 0x2fc609581109457 0x1f043e7839d1455 0x31c43fe4a2b8a3a 0x27ac0958bf1073a) (w 0x2fc64f5853f1456 0x1a0e32786830b35 0x305434783450ae6 0x208c11c85b9093e)) (q (w 0x27ac5f887f30f8a 0x116a5f8c53f0a3a 0x140c31d834d046e 0x2dac323866d0cde) (w 0x218c401839d16b2 0x2fc442b87d51052 0x12f428e84e10806 0x1b0a29fc9eb0a7e))) (q (q (w 0x1c441df8903060a 0x15d428185470d12 0xf742c48c0f0c86 0x1a225f8c5210a32) (w 0x17a42f7840f188e 0xfc43328505147a 0x266c28a851909ae 0x13743fb83dd0b86)) (q (w 0x163c0a387ff0ffa 0x31c61ee87e0988f 0x2fc42c4864316b1 0x16fc3f187e118e2) (w 0xd3c06984b497e3 0x320e3548b630946 0x10442a48269077d 0x1f846388bf1081e)))) (q (q (q (w 0x135c1f883910b7e 0x118a5f8c99b0a2a 0x66c0c9803d09ea 0x9a460744638106) (w 0x10442a48545077e 0x1d12207c3dd081e 0xe34405890d145e 0x145426b83f1081e)) (q (w 0x16fc5f884631336 0x28bc2318c42881f 0x20443f38515121a 0x103c1c683911336) (w 0x5440a684dd0676 0x103e623814702a6 0x1af402c801d08ad 0x7140e682370d66))) (q (q (w 0x16fc1df826b04e2 0x13d61f28588838b 0x44c1a7864b16c6 0x1acc36180d10dae) (w 0x8ac11185210ec2 0xbfc18087e91336 0x213c10781c5060a 0xb6c12d45498b7e)) (q (w 0x14645ea8a2f08b6 0x17ec3f485e90bde 0x19941c88a471336 0x138442f8c5d18aa) (w 0x2a1a207c58f081e 0x2d6431d866d08f2 0x14fc4f5840e8d7b 0x303c0298c04881f)))))) (q (q (q (q (q (w 0xc0410c833714ca 0x299611584628603 0xc043ec8a2f0ed6 0x243426e87f70b86) (w 0x2a8c3ff87f90ffa 0x103c1ce83a1073e 0x51c0a98151029a 0x140c388430193d6)) (q (w 0x19b43378b6b0e56 0x313c47c847507ee 0x17ec2e285a6881f 0x130c31d822f07e2) (w 0x2d643238645069a 0x163c20787fd0a3a 0x43444a45038806 0x140a543c34d069e))) (q (q (w 0x12f4270853f13d6 0x1b6c5c145038602 0x2a843958731039a 0x127c3478c4f07ee) (w 0xe841cf87f90ffa 0x13842018503073a 0x4ac18084bd0a3a 0xc0629f858f13d6)) (q (w 0x1a2417586f90485 0x15d42bb8c2f0e6e 0x162422c84fd0c86 0x140e1ee858d181e) (w 0x8c25186d101d9 0x253c368c4b30e6e 0x291c2f485ef0a32 0xf744cd86650a0a)))) (q (q (q (w 0x1f3c1ce85bd0a06 0x14fc095858f0f96 0x13743e489eb0f82 0x1382281c3010fa2) (w 0x140c25e840f0806 0xc043e087cf073a 0xc0629f858f13d6 0x84c10d84a30d69)) (q (w 0x303c25985190e7a 0x291c4cd85e90bde 0x207c1ee86650a0a 0x318a281c5c31046) (w 0x29943fcc7dd0432 0x1fe25b5c5c31046 0x24345b58763145e 0x208c28183a7100e))) (q (q (w 0x53426e881d0b86 0x1fcc0a3815302a2 0x8dc302450393d6 0x246431d866d069a) (w 0x32523fcc51d11f2 0x16fc1374b6b817a 0xd245508bc316d6 0x1c4c3ab87f9075a)) (q (w 0x1a3c627810f07ee 0x138441284030a3a 0x1fcc3e288230a06 0x27ac29f858f0602) (w 0x1b6465186a88603 0x6ac30181130daa 0x26fc43d832f0662 0xe7411c88a7182a))))) (q (q (q (q (w 0x28bc53280188a07 0xe443f58c61121a 0x30bc260453f904e 0x8e42dc8c15137e) (w 0x168c10382f68983 0xf8c50642f78b52 0xc1417f86890ba2 0x9ac3238a3f0b12)) (q (w 0x24641ce834d185e 0x1632347c39d069a 0xf8c4af87f988b2 0x5440a6853e90f7) (w 0x51e180814702a6 0x320c36b80010225 0x2fd42ed86c30d66 0x446088840e8003))) (q (q (w 0x54635786d301d9 0x12cc109821b0946 0x54e1ee8c0f129e 0x54a180c44307ed) (w 0x1abe2e1853f8a0a 0x4ac35746d38fee 0x17bc28c87109707 0xc1417f8bdf0bd2)) (q (w 0x7143328a471336 0xcfc1078b83107a 0x4ac36980f70256 0x4644868c92838b) (w 0xcfc11582230ece 0x13840e283910fce 0x152419f41c581ee 0x3dc09581110ffe)))) (q (q (q (w 0x4460e284dd0806 0x217c2a4c51d16b9 0x71426e81110ffa 0x71608c890c8223) (w 0x4460a389eb0221 0x14141048c370ed5 0xcfc51b83850cca 0xe7455187fd01ee)) (q (w 0x4460a389eb0222 0x207426e8c231049 0x444411812b0d5e 0x153c640854c8d5f) (w 0x1d8c11587dc8da7 0x199452382090be2 0x3dc19f8a37070a 0x208c35783a7100e))) (q (q (w 0x51c4f581110fe6 0x1f44515840e8223 0xe743e7840309ba 0x8ac3a546af8f82) (w 0x1efc19f81c5145e 0xe341c880f70f86 0x4443e286af09c2 0x12ca088c14713d6)) (q (w 0x28ae4e586af8cfa 0x170c1ee8a43153a 0x2f5254ec861108a 0x1304347886d045e) (w 0x2a744dd84dd10ce 0x17ec07b833f041e 0x21840a386650d12 0x27ac40087d3073a))))))) (q (q (q (q (q (q (w 0x1f42088c111104e 0x1a220a3c7c10a92 0x170c0a945499362 0x137454ec7af0d1f) (w 0x1ed42828c870f6e 0x4443d181110256 0x4443dc81110f56 0x2f5611c89748223)) (q (w 0x1de20e2c0ef0389 0x8ac04182d9023a 0x714517876b023b 0x179c3f887d90a2a) (w 0x291c1c6839118fe 0x4443ff86650a0a 0x27ac3fe87a70eda 0x1ffe4f587fd190e))) (q (q (w 0x191c34485fb0b59 0x2fc61a5834f045e 0x30160df8305077d 0xd3c5b1864d07bd) (w 0x65fa80010d86 0xefc18282670d95 0x8cc00085470a8a 0x2fc2000c477046e)) (q (w 0xf7e1fd84d501fe 0xd2c26ac0ff09a1 0x14541ce84bd0002 0x2c1402c40018a42) (w 0x24411b86b904de 0x17a422d86a713da 0x199452385ef0d12 0x327c1ce85bf0002)))) (q (q (q (w 0x2f3428c8477097a 0x63ff81110256 0xf6a365cc9f10c5 0x28fc34485890ba2) (w 0x191c325832f0662 0xf6c26a834e87b7 0xf6e28c8515073a 0x13563388c2b1225)) (q (w 0x13440a2814308c5 0x28bc1078767067e 0x210440883db038a 0x14543f383df071a) (w 0x1b2c61c899b0722 0x44409580011096 0x12f407b87ff073a 0x50e10d84f48003))) (q (q (w 0x3fc26783f10b39 0x15cc2da8239137e 0x1d2c003811c828b 0x1f0c3df81c5145e) (w 0xe341c885e70a2a 0x1f3c3328a471336 0x1ffc1ce81110002 0xb6c12d85a48003)) (q (w 0x28bc421845b0b8a 0x1fa40a985ef0bd2 0x19942828a470bf6 0x21a462a83910b7e) (w 0x2f3428c851d193e 0x217a08ec39d18ba 0x27ac095811d1846 0x51c00087ff073a))))) (q (q (q (q (w 0x2a72000c9eb0002 0x327c28a87bb07be 0x1414611899b0f6e 0xe7400087a30f6a) (w 0x6088812b0ffe 0x222a08ec22311d9 0x14fc40e41478182 0x20940a2882907be)) (q (w 0x16fc4cd85150a3a 0x208c4f587f30256 0x7165648588828b 0x8e453443db8962) (w 0x13d44ec882889eb 0x1a144128153103a 0x141436985150a3a 0x5141d783ad0b7e))) (q (q (w 0x1fcc40f81110256 0x441189eb0f8a 0x5bc60180148003 0x14fe07c8ac0828b) (w 0x1f6a365c0610079 0x26ac4cd46d3871a 0x121c35b47ff869e 0x121e302845b0eba)) (q (w 0x18ec2a882eb0b2e 0x19bc1a687350986 0x2d6432386450cda 0x2952476c51d073a) (w 0x140a4d5c5bb07e6 0x13061ce85b90982 0x162420882650695 0x134432583f101fe)))) (q (q (q (w 0x21141ee87ff099a 0x214c260886d07be 0xe744cd85150256 0xb1c417850e84cb) (w 0x140e0c981950112 0x96c28482db08b5 0xf742d6895f1236 0x26ec436884507fa)) (q (w 0x27b212dc8670bf6 0x257c48d83bf0a12 0xf453283d9037e 0x3dc115808300c2) (w 0x20be51b80188fff 0x2184517825b0ffe 0x209c1c887eb1376 0x148c3dc8c6110ce))) (q (q (w 0x266c344826510ce 0x4ac26086651376 0x20041ce88530222 0x218441387d313d6) (w 0xc2c61340018002 0x16a4023847a8223 0x11dc31d425b850e 0x942a4426588f2)) (q (w 0x1b3c36380ed05d6 0x34c08986d50db2 0xbac363447b84ca 0x191450786890db2) (w 0x11ee132847b096a 0x18ec48c85970699 0xe7428e840f189e 0xefc0608552881f)))))) (q (q (q (q (q (w 0xbac35e4549839a 0x313c31d81cd07e6 0x1474476840f0e6a 0x51a0e6c39d04ca) (w 0x51e1df855305c6 0x542207c52117ed 0xcbc25a84b307ca 0x11ec1a741518c9a)) (q (w 0x7345c2447b869a 0x11ea0e6c39d0a3a 0xe740e68549081e 0x11ee2de8c0e839b) (w 0x1e9235ec5b112dd 0xcc40a846cf8722 0x4ac28281cd0fff 0x23b61128640839b))) (q (q (w 0x89419f496f86e2 0x89450487dc93b3 0x29561b880f7067e 0x1f62532c0e7067d) (w 0xcfc1128a698722 0x1fcc3d3837101ee 0x8943f441cd839a 0xdc407b833f0722)) (q (w 0x199452a87aa953b 0x73600089eb039a 0x1ed41c8896f0fcd 0x73600081cd1046) (w 0xdc407b89d91211 0x209c00089eb8f72 0x1cac1fb4001839a 0x29561f4803c839b)))) (q (q (q (w 0x26ba029c0531129 0x3e43a941cd839a 0x19e43274ac181e2 0x29525c2cb0f0aee) (w 0x2ffc033822b0106 0x5cc153829f0ea6 0xe1c1c28a3702d6 0x39252aca2f01ee)) (q (w 0x3440b781511126 0x54c52a884882a3 0x2064282812b0f7a 0xe443f785bf071a) (w 0x4437882b10ca 0x1ef447687ee82a7 0x1f5c449c3710722 0x6000882b02a6))) (q (q (w 0x1a2a0a9c3b9162d 0x2956337851918fa 0x1a2a3fcc4550ff1 0x1dca58bc66f0a32) (w 0x2dfc1df4bf18106 0x51c3444b7f8276 0x2fd624f864e828f 0x2fde3728321113d)) (q (w 0x1d1a60acbc30271 0x1034245805b0d7e 0x154c09d80bb15e6 0x1d1c49a405b8976) (w 0x1e7a206c6b71532 0xbd430d46bf955a 0x2ab62e08c0e926b 0x122a579c71b0e79))))) (q (q (q (q (w 0x3643274c2380aa 0x309e5b18b3c81b3 0x30ae09d80210975 0x28bc07980fb0e95) (w 0xe0261bc7a30f7e 0x10643194c43851a 0x2f4c31584e70836 0x1a24175890a8833)) (q (w 0xd3c1a58647065e 0x18ae07580e9025a 0x51a623c2f51141 0x240c2064147881e) (w 0x17442df847b0bde 0x291c3448549081e 0x1e543c386650a0a 0x179c6488634881f))) (q (q (w 0x154a627c505148e 0x17ec6274c5d88a6 0xbec0e586650d12 0x4351840f16ee) (w 0x9c405d840c881f 0x114c2df847b0bd2 0x291c1dd83b90aa6 0x1e543c386650a0a)) (q (w 0x122a627c39f0742 0x1b5c3a381151832 0xe841ce8ab10d6e 0x16fc1384c19873e) (w 0x154c2298c19009e 0xee45678aff151e 0x141433281cb148e 0x318e2f7867e95ff)))) (q (q (q (w 0x230463ec5e90cfd 0x19946478c6318ff 0x11b409c4c818a0a 0x17bc2f480bb0e6e) (w 0x2a3c64785531902 0x1414523846d990e 0xe7457f87cb0cca 0x1f2e0e5839f0742)) (q (w 0x2bfe02a85c304e1 0x420787cb189d 0x2d442f786be881f 0x266c34485490bf6) (w 0x19942828a470bce 0x11dc0a346bf8f12 0x199428281478d16 0xe4413186bf0396))) (q (q (w 0xcfc5178b028d7f 0x8941b187850f97 0x2d463c4878b0f1a 0xe745238acf08d9) (w 0x19940e5839f0742 0xe5c1ce8b510a0a 0x1a8c20786bf0722 0x48c268440f8002)) (q (w 0x1afe0758af088db 0x103e34083b7081d 0x1e32578ca650975 0x1e241c687850f96) (w 0xedc34080010722 0x25525a8c40f041e 0x1f62627c35901fe 0x2a8a640cb35145e)))))))) (q (q (q (q (q (q (q (w 0x313c6404c838c52 0x39c641838701c2 0x72c1ce8391067e 0x9a45bb4c4f841e) (w 0xcfc073813b028e 0x2d440e58c4f0722 0x1414332840f041e 0x1b4636884ba96a3)) (q (w 0x29542c185e90bde 0xedc0008795147a 0x2956282840f0d02 0x25545478acf1839) (w 0x14143328c87152e 0x313e1d0839f073a 0x32063e183631545 0x45436a82131749))) (q (q (w 0x154c2298c19187a 0x313c0748acf190e 0x72c2828665147a 0x103c52a83a1073a) (w 0x1d2c0038bf69833 0x28f451b8a2f0bce 0x313e1b187a30f7e 0xa9c0b988e91551)) (q (w 0x313c1ba87d90f4e 0x14141db8385070e 0xe4460c8c81073a 0xedc3408001072e) (w 0x103e5a8840f041e 0x174417f84531531 0x1a245bb85490aa6 0x19940e5868b147a)))) (q (q (q (w 0x103c1c881470a0a 0x14143328a550396 0x7fc3648ab0828f 0x9ac138864f009e) (w 0x28f425983b90afa 0x19941ce839710a6 0x98c4dd89cb01d2 0x1a0400081470f3a)) (q (w 0x14041ed440f876e 0x214c074840f0a12 0x1e7413189bb16e6 0xedc3408001028e) (w 0x30741dd813487b7 0x161a207c967151e 0x140446085750bd2 0x2c244a983e3081e))) (q (q (w 0x98c42989bb07b6 0x1e741d0839f073a 0xedc3408001028e 0x66c063803c87b7) (w 0x2a3c25b84fb07b2 0x1b0c4858ba50946 0x28dc37280190162 0x26ec3858b730426)) (q (w 0x214c3dc8a2f169e 0x83c131879d0efe 0x20541ed83a1073e 0x1a040008147072e) (w 0xf6e0a38909076e 0x392207c4710695 0x1a22238c16f1332 0x219a364c9e713f2))))) (q (q (q (q (w 0xbec1828419141a 0x5bc28181bf077e 0x83c11589030032 0x179c2f785d117ee) (w 0x28bc2fd877f0d02 0x25ca20cc2631376 0x32c16c89b70bea 0x66c0b5817303ea)) (q (w 0x6411580830656 0x140e51783b708e2 0xdd419f822b105d 0x140c27d8a3d0832) (w 0x1a8c1318a2f169e 0x31842fd8681076e 0x19943dc899b0d12 0x1a04000814707b6))) (q (q (w 0xe440a387eb076e 0x10660e386c287b7 0xd8c19f893f169d 0x140e112839d1002) (w 0x259c2f785d11179 0x62417cad9147a 0x13ec0cd84710106 0x7040e3862b105e)) (q (w 0x1a244cd8853037e 0xcfc1b188010cca 0x140c3dc8a2f169e 0x1fac11280010f3a) (w 0xf6c3e98681076e 0x24ec618462b828e 0xf2417c5e7113e 0x25cc02e88bd88ca)))) (q (q (q (w 0xb640b585e103ea 0x64041832b0336 0x28f427d8c1108e2 0x18ac1df82fb105e) (w 0x1ee41128a2f169e 0x17ec4cd85150d46 0x428186650d12 0xedc1ed87d30fd6)) (q (w 0x222a1edc1470d02 0xf6c630447185c6 0x5ea0a3c391028e 0xe1408d820b088e) (w 0x3e41ac8357070e 0x326450e833f01ee 0x8ac111874a87b7 0x8a43a445038f7e))) (q (q (w 0x140e28182250442 0x1786015803916cd 0x7f2315c49f177d 0x148c29485ef0d1a) (w 0x1edc1ee895d07e6 0x2384107864083fb 0x172c467482f87ba 0xe4447687e0919f)) (q (w 0x23b43f6490b8f5e 0x19a4ccc7bb0722 0x7740ac815f0236 0xfc426341dd89be) (w 0x2440e845ad8b5a 0x265e4cb8bda8123 0x57a032c06502bd 0x10024fcc1e501ee)))))) (q (q (q (q (q (w 0x1ac467815b023e 0x924141415b89be 0xc4c14580ae94ab 0x5a4072428b8b96) (w 0x93414141218242 0x2d462e583130516 0x5125b3c50d0335 0x9ba5edc50b0a1a)) (q (w 0x2f6c0ca4c1980aa 0x1b140cb4c3182de 0x13bc22d4c81853e 0x2fcc04481449907) (w 0x3246175845a990f 0x325610b82110d59 0x1c01d87791275 0x106264fc3ed03b2))) (q (q (w 0x1bdc12144198382 0x2d6c2bb8c2f0e22 0x258c26346f78b0a 0x258e24f810b0696) (w 0x318a635c8a918d5 0x83c0a94c638a12 0x1d2a0a9c36507b6 0x2de2650c19b0106)) (q (w 0x15d45ad85870962 0x318c33f850113da 0x2516286894496f3 0x1e241b182250f95) (w 0x326428147cb8f0a 0xdac652c3db1947 0x23b2653c2630f96 0x1e343d486d306c6)))) (q (q (q (w 0x1ac4fc48ed994e 0x1b4c4b787a8994f 0x140c5324ca9871a 0xe1c07f80e3026a) (w 0x2996131836306b2 0x32ae554808316cd 0x32b656d8ad91181 0x12c43888adb15c1)) (q (w 0x318c33f85850a02 0xa9c22586c4995f 0x32c6169893b053e 0x161465784b112e1) (w 0x19fc2fe85b10ae6 0x137c65349718cca 0x32be5b1834e994f 0x4960208125015d))) (q (q (w 0x28a659c9d10f65 0xdbc32040a385e6 0x244634d8910996b 0x18aa4bac65f12e9) (w 0xd9464c462b8cbe 0x32de34e83cc9933 0x13d25eac66317a9 0xd941ed44f58b6a)) (q (w 0x406131810087b7 0x326a2daca2f1815 0x28743fd4c0b8cbe 0x26ae32f89aa8ff7) (w 0xf7a243c479090d 0x27c5fe43df8cba 0x2a1e3318a8697fb 0x10322d6c6550b59))))) (q (q (q (q (w 0x198427a440d94ce 0x299e1c88ca889eb 0x10b264dc5bd1485 0x10fc5fe442d80d6) (w 0x2ff625084f0887f 0x69c0d28919069d 0xa5636282949953 0x4e402a804f1541)) (q (w 0x13641ff4cb9935e 0x19745b289769977 0x32f61b1835896cb 0x2f3c0be81c70889) (w 0x1daa0e3c135026e 0x65a222c19b0106 0x17bc2c24cbf82d6 0xe34642878c9983))) (q (q (w 0x1e32661c58f04c6 0x1e1c1c683910f96 0x28343db47cb9986 0x45c51c880a9987) (w 0x88c10788cb154a 0x3dc0f286410456 0xe341c887a90fb6 0x19441318147192e)) (q (w 0x172c2f0842c9473 0x140a0adc15b09be 0xe4419f87bf1862 0x10b63d180f703ca) (w 0x20bc3db81fd0c55 0x10040ad890b0b6e 0x2fac567842d18b2 0x199432881470b1e)))) (q (q (q (w 0x1f0a0adc7cb1472 0x28e453381fd871a 0x27120adc7cb02b6 0x1b94479877303d2) (w 0x2c0c19f822b1162 0xe343c645e1945e 0xe443c485e10f97 0x287432881470f0a)) (q (w 0x8ac618875e8bc3 0x190451780f703ca 0x269a417c7ed0f76 0x1e943ac82570446) (w 0x3e607b80f101f2 0x1ebc64d83dd0d5d 0xcfc10788f303ba 0x51c3d287b7093e))) (q (q (w 0x12ca0eec6510722 0x66c26f84fb18e2 0x794016803313f2 0x245c11646af867e) (w 0xcfc3f4849f0d5e 0x269e1ee895e8d5f 0x8ac27d87450ec2 0x28bc4cb8c3116c2)) (q (w 0x7740f2833f0d5e 0x3e450e8263028e 0x20bc4a686510722 0x3e632881470722) (w 0x1ea20eec38d102d 0xe3446546af871a 0x1904111822b1932 0x3e41c886d30d5e))))))) (q (q (q (q (q (q (w 0x26643ea40f98bc2 0x3dc5de87a28bc3 0x10b64b4842c905f 0x2cca417c82f067d) (w 0x14a4cbc9d1106a 0x14340064053809a 0xe7c55e49998a16 0x27e601d83d4938b)) (q (w 0xd2a51cca2f06f9 0x27ce0858b6513e6 0x299e24785f71659 0x25da252c4a50989) (w 0x19743644abd975a 0x2af60858abc8d93 0x1c360b286e30e19 0x17ce2f985ed0e79))) (q (q (w 0x1f0a5b0c51d16f5 0x28bc2224b7b977a 0x1e9c0f280f7134a 0x1e2c222caa30fb2) (w 0x17dc64f819a934b 0x265c581808914ce 0x1e343c48785145e 0x3e465287c2975b)) (q (w 0x2eb41b28c9f82b6 0x3222662c39d072e 0x20443f387b506ca 0xe5c4768cc50f32) (w 0xe741c889a50722 0x1c445708be0934b 0xfa43b94ae1959e 0x2245338b0317e6)))) (q (q (q (w 0x1e243c28997145e 0x32261cb878d0722 0x218a662c06b11cd 0x331e2d88c39177a) (w 0xe5c1b288ed193d 0xe7422248ed873a 0x1f9c39d87b4888b 0xd944768a1d1022)) (q (w 0x32241cb8391088a 0x56c07c4445934a 0x51c3cc40f986ca 0x194434083b70002) (w 0x14344cb87888e77 0xe5c3c687850722 0x1782476c73b088a 0xd9407c815b085a))) (q (q (w 0x10b639d88ed073a 0x3e40ad8b7b0bc1 0x10b41cb839d06ca 0x2744554442d91da) (w 0xe44285850d0fb2 0x2696551839d0f4e 0x10b639d8445085a 0x331c1c881531949)) (q (w 0xe5c40888ed06ca 0x54e1ce842d0ffa 0x2eb41f489e50879 0x2242868a6717e6) (w 0x28bc5818377132e 0x1dca1cbc7850f12 0xe5a216c00f000e 0xe5e3e5873b0722))))) (q (q (q (q (w 0xe442f08ca3105d 0xd9407c815b06ca 0x18da07cc3970682 0x28dc3b9415b8b96) (w 0x28bc581833f0456 0x1e243c2838d0f1a 0xedc13183750722 0x1e2411288e8872f)) (q (w 0x310437b44458722 0x257c33e895d0b0a 0x17861ee85bd0a46 0x19f416c815117e1) (w 0x1e145178b030bce 0x2b8404a845a82a3 0x19fc4ae8501105f 0xf7448d85e102a2))) (q (q (w 0x1a244cd87950b7a 0xc6c3328c630ca2 0x30420a8c787044a 0x17d433f8b3309f6) (w 0x12542e586330bce 0x17ec18d81510f26 0x1a243c687890a2a 0xe341c884451336)) (q (w 0x1e1433287870a86 0x1cec3c583970ca2 0x2aa42f385e482a3 0x13ec285850d0cfe) (w 0x30c43b580830336 0x17ec3f880f7145e 0x79434487d9071a 0x19443d386650722)))) (q (q (q (w 0x111632884c0872f 0x116c3758091077d 0x148c29486b113da 0x1404391409184ca) (w 0x1a24048882e8983 0xf7448d84c10ca2 0x19943448c631336 0x26640cd45e18ca2)) (q (w 0x30c460987450106 0x211c0f280f7145e 0x1bae3d7880b0fc2 0x143404885cf14f5) (w 0xf7c51487e90a16 0x150c3d287ed03ca 0x1792391c4df0a2a 0x143400685e58bea))) (q (q (w 0x30c4514875f0a16 0x7740f280f7145e 0x301436147958f76 0x193c27d8b631452) (w 0x15d4300867f0286 0x127c29480910bd2 0x1454332868918c6 0xe342f086eb1336)) (q (w 0x16fc13284450722 0x28a2048c5430ca2 0x204c0f28c131722 0x1e541ef80910f6e) (w 0x266c28a8c630e46 0x137c33286890bf6 0xe441c685e10dd6 0x19442df8265088a)))))) (q (q (q (q (q (w 0x54439d83970a86 0x130433e86d08123 0xe5e1ee895d154a 0x7942b485e51371) (w 0x1f0c3d184df092a 0x242a1efc7bf0f92 0x83c468444586e2 0xf642ce88e1045e)) (q (w 0x1ac4678c0907e2 0xf7c22284df0b96 0xe442b985fd072e 0x19943288c63071a) (w 0x239c3d243978bf6 0x1ac2e58371194e 0x178437583df088b 0x1a2428a85fb072e))) (q (q (w 0x19442a182651336 0x9961c683910cca 0x32821cbc3910889 0x79451789b91862) (w 0x1f0c3d18c13186e 0x1bac1cb87bf0faa 0xe3413285b10b7a 0x2440a8873b0722)) (q (w 0x18ca048c15301f2 0x331207cc4950b96 0xe120a8c3710b96 0x66c285850d1036) (w 0x28bc61887670106 0x1f9c1c6881101ee 0x1e643da81e50722 0xe12048c0910e76)))) (q (q (q (w 0xe443694153855a 0xe5e41a814484cb 0x1d44284896715c9 0x2c2456d86c7195a) (w 0x199456781470a86 0x7640c943df8ca2 0x2fac2fe83de888b 0x194433286891336)) (q (w 0x179628a8be08bc3 0x1c041822b18d9 0xa7c14a87de8da3 0x1b44369c385052b) (w 0x1622375c16f02d6 0x246c5648737189a 0xc1413847238982 0x240c3b08a0d009e))) (q (q (w 0x10a42f4858309b2 0x12c43a28a3d092a 0xfc39183d907ba 0x266c56781470dd6) (w 0x3ac07480e70d12 0x1b4463185bf07ae 0x19940b78a2f02d6 0x159431a473b8ca2)) (q (w 0xf743a284950852 0xbec2df8c630e46 0xfbc03683bf07ae 0x22403e81bf028a) (w 0x1cec0cc832b032a 0x98c51781470256 0x199434485fb159e 0x3ac07480e70ca2))))) (q (q (q (q (w 0x19444cd85151822 0x15a421280728e77 0x1f7c24d80cf0c66 0x1bac0bf818505aa) (w 0x266c28a82630ef2 0x194433286890bf6 0x1ce0b586d102de 0x26f453385c507d9)) (q (w 0x304c03986eb8896 0x5ac0b786d10ebe 0x17ec517814702e6 0x1ce32886650d12) (w 0x7a40ec87df18d1 0x1bac195870b032e 0xcac517875f1826 0x1bac0798c868dd7))) (q (q (w 0x1cec2f080731822 0x266c34485150bf6 0x199432881470256 0xf542e2842a80e7) (w 0xd7c24a8043180e 0xe241eb876b0e8a 0x1bae51b8a2f0656 0x259c084867d161d)) (q (w 0x2294214473b8b7e 0x1d8460e84d90946 0xf5c3a284950e76 0x28dc375816b0da2) (w 0x4ec4a580ff008e 0x28bc0a38b09026a 0x1afc3328acf04c6 0xb0c65846eb8ca2)))) (q (q (q (w 0xe240cc8195058e 0x5bc0b586d28f2b 0x1dac50f88350f2a 0x1e540b5816f0da2) (w 0xeec41a86eb01ce 0x1cc1ce83a1073e 0x1ce5178651028e 0x227c153844b0fbd)) (q (w 0x1d2c474831b05a6 0x5ac0b786d10a06 0xad4039838702e6 0x8d43af4073945e) (w 0x10ac10985c504d6 0x13c3a288ef092a 0x2694559804700aa 0xe841cf83b90776))) (q (q (w 0xf5c27d8a8f028e 0x1b4e32885bf16e6 0x15740c98ab50851 0x2c0417d86350ac2) (w 0x1d141ef849501ce 0x1c8c2c183dd1206 0x1b4c4cd86890bf6 0x16fc5b98c630bd2)) (q (w 0x28bc09583ef07ae 0x2a3c0a38bdb0a1a 0x2b3c27d8a3d04c6 0x1b42369c6510cca) (w 0x1b4c07d8083088a 0x255a222c651028e 0xb643ef820f0936 0x2744225877905aa))))))))) (q (q (q (q (q (q (q (q (w 0x2f6c286850b0772 0x236a369c651028e 0x1d8421484cf008e 0xef431a8a0d0aba) (w 0x125458082fb060a 0xf74481874507be 0x14542fd87230b06 0x17a4369899b0d12)) (q (w 0xf5c2df8b7318c6 0x6240b586d107de 0x28f456784450306 0x2f6c2868a2f0cca) (w 0x194427d8a8f028e 0xc6c6278374860b 0x6240c382d9067e 0x2f6c1828503070e))) (q (q (w 0xedc095807309f6 0x1ce15a8651028e 0xe2422582cb1901 0x17845bc4187906a) (w 0x61c0a342cb877e 0x179c51e84fb0ca2 0x2b840748b28830f 0x19242ba85731592)) (q (w 0x228a182cacf0c96 0x1f7c25886c50936 0xc146148585053e 0x150c1d083bb0e16) (w 0x5842f38651028e 0x112c3bc816f001a 0x5ac2fa85f702e6 0x15d42b98c44888b)))) (q (q (q (w 0xa540cd8c29037e 0x1d7c49287448da7 0x1b4c07385e102fa 0x111434485fb0e16) (w 0xf5c2df8b730ef2 0x5ac0b7800d0896 0x1404284818702e6 0x51c3328a3d09f6)) (q (w 0x17d42f38a2f0ca2 0x11ac3a244458bee 0x39c24d80cf00d2 0xa7c14a87df0d8a) (w 0x1de428188ad05a2 0x5bc006844b157e 0x13ec0c3817302d6 0x17d42fb8a3d088a))) (q (q (w 0x51c51780730bce 0x2b82039c2b50ca2 0x17a42508b990bc2 0x13ec33f8967096a) (w 0x39c01c8b0908de 0x4d439d8c1c830f 0xe741d0839f0776 0xa5658485bf16e6)) (q (w 0x2b242c48bab0b09 0x7fc35644458982 0x12bc027864f1562 0xee414a827104d6) (w 0x318c2df8b73088a 0x1d622c4c6510cca 0x5dc65946d3945e 0x1ec04388f3015e))))) (q (q (q (q (w 0xfa43d746eb800e 0x9bc0238055007a 0xcfc1ba835f045e 0x61c11582630256) (w 0x6dc0bb87b3091e 0xa9c17d8779033a 0x8ac37582d705b2 0x51c2a183b7000e)) (q (w 0x19443328c630f62 0x2ba0c3c3870b7e 0x3c3f2808111e6 0x33c64e84ce836f) (w 0x330c2b0855d0b8a 0x17ec4818a150c66 0x16244cd86890a2a 0x13ec33f85e90afa))) (q (q (w 0x2bc3d980b108de 0xb54107829f054e 0x1ebc24a81b705b2 0x11143bc83d907ba) (w 0x344071817502f2 0xe1c0c386d3001e 0x1ec40a385bf16e6 0x1944039866518c6)) (q (w 0x2bc0bb87b2830f 0x21e003807b010e 0x5e405780810f65 0x21c369800f02ea) (w 0xb4c14f82a7070e 0x1e8c112831b05b2 0x266a0c3c073030e 0xf6441b41b7956e)))) (q (q (q (w 0x2e645598b5b008e 0x16fc2f383b90776 0x1c8c0748bce8f2b 0xf402f87ae8e47) (w 0x1a2439183d907ba 0x4ac19f83750f2a 0x199463187b1076e 0x8ac2f38a3d0a02)) (q (w 0x19442df8b7304c6 0xc1406c47238162 0x51c2a183a1052a 0x16fc5b9866518c6) (w 0xb2c34443058ca2 0x12ac0df8135060a 0x39c0158bcf019e 0xa7c057849b0e46))) (q (q (w 0x51c2df86eb05a2 0x140433287b10ca2 0x8ac0b085e7147a 0x5e436980070ef2) (w 0x17dc3d9838702ee 0x243c3db42cb8bea 0x25c42e587bb12c6 0x20cc41b81bf07d6)) (q (w 0xa7c057849b00ba 0x2d6434488ad05a2 0xd8c3d388bb073a 0x19440a38543067e) (w 0x13dc2f386650f62 0x1b4c00387790456 0xe1c0bb812b02f2 0x1e8c2fa85f70f66)))))) (q (q (q (q (q (w 0x29943d343eb8596 0x11c2375c7a3073a 0x266c34483bf15b6 0x126c41981bf0dd6) (w 0xb4414f80af0162 0x1e8c1f580e70062 0x1c11587790596 0xe1c0bc81770da6)) (q (w 0x61c2fa85f70f66 0xad403987b10cca 0x2af2039c651028e 0x136421587e907e2) (w 0x16f433e817c830f 0xb2e63887e10976 0x1fa40c380471329 0x42c570418789b2))) (q (q (w 0x180c17586010696 0x54c3a443eb8d12 0x1e461980ae88e3 0xe4453d8471000e) (w 0x1d2447a887c88e3 0x604238807f010a 0xe440b7816b02e6 0x162453287be810b)) (q (w 0x1ab426085770b06 0xeec4d28ab11732 0xe446318acf028e 0x194427d867f151e) (w 0xbec58044718cca 0x17c48180cf195a 0x16fc2228c710b06 0x2c400d8c63159e)))) (q (q (q (w 0x194433286891336 0x1efc189883280bf 0x2a3c33f847100be 0x66c058849b09f6) (w 0xe1415586c5015e 0xe443328651028e 0x17e00d80070b9e 0x1d22155c4d10fd1)) (q (w 0x5bc0b5815300be 0x19fa02fc0850722 0x54e258864f0afa 0x51c00888f50d89) (w 0xfa43f044718ca2 0x2acc0238055007a 0x2c3c49189c48c03 0x9c4237804f0bce))) (q (q (w 0x1804107803b04d6 0x16fc1ce83b90fb2 0x11c56184448c03 0x3fc09a813901d2) (w 0x2de2369c01b06be 0x11bc2f386eb9246 0x1c8e2df820f0076 0xe141ba82af0da5)) (q (w 0x1a241df8723067e 0x4ac3df85bf0c02 0xe446318acf076e 0xaaa300c6510cca) (w 0x18d41ec856512be 0x25c42f3867d08de 0xe745ac86890a2a 0x1fb43ec88bb05ea))))) (q (q (q (q (w 0xcfc4d18363070a 0x4ac30082290626 0xe443328acf0a86 0x6fc3288147091e) (w 0x1d2400386c5000e 0x29ec286819b08e2 0x5cc0a3808500be 0xe44328816f02d6)) (q (w 0x2a3c280830480bf 0xeec14a81350946 0x2163288665159e 0x1fa41f58aa11579) (w 0x15a456a84d90fb2 0x2b6c56c85fb0fda 0x266c34485e10a2a 0x318c2a18b09010a))) (q (q (w 0xb2c24a84030cca 0x21632881470722 0x61a14ac36316a1 0x17ec2b480f917c6) (w 0xe745ac86890a2a 0xc4c2e582950fb2 0x4404287bf0a06 0x5fc1658749092a)) (q (w 0x17c07380fb125e 0x19440a386650722 0x17e0b7816b02c2 0x4d42b984a301b1) (w 0x19445d289c50d5a 0xe7c3618ab1073a 0x17c1c340858742 0x17e03986cf00e6)))) (q (q (q (w 0x1b142fa860d0ba5 0x20c19581931012 0x2c840574073800e 0x64c404807d0bea) (w 0x31fa06cc7790202 0x4e416d84b1009e 0x3640df86c5026a 0x204c58d85230a52)) (q (w 0x48407280ff0246 0x318c567833f06ea 0x4ac3e186510cca 0x11b43f840d9801e) (w 0x10a41f88401153e 0x18d42e2855d102e 0x1a2428a85fb0abe 0x1b42be85891336))) (q (q (w 0xb3c03e82cd0cfe 0x4ac080819309f6 0x202c24a83d904ca 0x2dcc068844507ba) (w 0x2b3c63187c30ede 0x19440a3838d0cca 0x13c0424187841e 0x162413582710aee)) (q (w 0x2dcc3328acf0772 0x11b420040858ca2 0x18d42e285650852 0xbe2155c4950c66) (w 0x158412f8199058e 0x18cc31a82ab0b8a 0x14542fd86eb0bce 0x2144cd8689077e))))))) (q (q (q (q (q (q (w 0x764362806d0ef2 0x83c0c381bf03d2 0xf74405849501b2 0x3c068844507b2) (w 0x1f0c5b980731196 0x9940a383b70256 0x1994631876f159e 0x17c1c68b0d0ca2)) (q (w 0xf142fa880880db 0x3e2039c31b0656 0x13ec404887f0bea 0x11fc53b40858636) (w 0x2140ca84f90d8a 0xd3c1a5864d045e 0x232c00780e501fe 0x1a2428a85fb00e6))) (q (q (w 0xd8c55187f11336 0x89418d88e9067e 0x19440a38b0d00da 0xe34332805f04ca) (w 0x160c61f820c80db 0x19fc1528a4d088a 0x318c27d8809151e 0x31dc362407396e6)) (q (w 0xcfc1ba8073032a 0x1f0c11180110256 0x1b143bc8b1e810b 0x4040ec818b01b3) (w 0x4ac3e1808500e6 0x6da039c2230022 0x194419f83631546 0xa0c2e5806e810b)))) (q (q (q (w 0x2c1b182490502 0x193433e84b481cb 0x1994567834f038e 0x3e6328899b15b6) (w 0x2bc14e824705f1 0xfac07c80ff037a 0x1a2428a8adb0bf6 0x39455187f11336)) (q (w 0x150c095819700fa 0xe34631876f028e 0x13a413180110cca 0x293400b808501ce) (w 0x99411188e90636 0x2c7c36240e58ca2 0x214072818b01f3 0x23a45268809002e))) (q (q (w 0x4411180730636 0x9940a383b700da 0x1dbc3288665159e 0xf7a036c05f071a) (w 0x266c3448b011206 0xb642c1858905f6 0x173c2fa84450afa 0x20240c48a8f0cfe)) (q (w 0x2b3c132814709f6 0x2dcc036866518c6 0x194402f838d0ede 0x1b4c0b8844680e7) (w 0x17d42fb82f314ee 0x29c18782d905a2 0x7a40ec8181135a 0xdd40398101037e))))) (q (q (q (q (w 0x51c1db812b067e 0x318c3b78acf04ca 0x1f0c03686510cca 0x21602f838d161a) (w 0x283420f84cf1025 0x240c05880cf0aba 0x26b42af86350a2a 0xa842f1899b0d12)) (q (w 0x17d42be82d50b12 0x20240c4867f0b9e 0x994095810109f6 0xf74405849500da) (w 0x318c3b78b73088a 0xe3402f8665159e 0x30b2072c651028e 0x1b145338a770bea))) (q (q (w 0xf6407281830302 0x5c40b48779088a 0x232c00780d101c6 0x51c042820f0456) (w 0x19946318acf04ca 0x1dbc3e18b7300da 0x216328805f071a 0x4040ec818101b1)) (q (w 0x214008822300e6 0x19440a3812b0f86 0x1b41c6805f04ca 0x29dc2fa8b2080e7) (w 0x3c0b88169015e 0x216041807d1196 0x161c32781fb0875 0x6c37b8ac90956)))) (q (q (q (w 0x5c40df88cb12e2 0x202453b85010336 0xb6c2f385f5147a 0x2a440428b9505b2) (w 0x2a8c3f8899b0d12 0x150c586833f06c6 0x1dbc56782b5028e 0x584332838d18c6)) (q (w 0x23a418d826300da 0x9943288073044a 0x91c106408580be 0x66c03e80af053a) (w 0x33a06cc011044a 0x202c24d80e580d2 0x179c14e817d135a 0x39c0c282d905a2))) (q (q (w 0x293400b816d01b2 0x36611288e90636 0x202406c818101f1 0xc6c0428011149a) (w 0x1dbc0368073044a 0x9943288147071a 0x17e02f86af00be 0x2e22036c665159d)) (q (w 0xe1c14f87a70eda 0x89419f82d306c6 0x227c1b187a680e7 0x89418d8073067e) (w 0x1eec18e87b680e7 0x1b92042c7bd0f72 0x3663d187bf0ed2 0x1fa407cc69b1201)))))) (q (q (q (q (q (w 0x1e420b4c7ef0fd6 0x14045fe416d8a2a 0x8041a841718cd2 0x178c15741878c7a) (w 0x14340448a848333 0x1e42aa819a836f 0x1e634c869301f6 0x66c07d80f90ec1)) (q (w 0x6f6093850d0112 0x20040938b351289 0x25ec07d8b66838f 0x1b9403e80f90ec2) (w 0xe1415381c7143e 0x28dc1c3816b145e 0x32444f41fb906a 0x66c11589ef08c6))) (q (q (w 0x7ec5a780190403 0x71c50f86e500fa 0x5ac0b48a2f054e 0xe141c38835146e) (w 0x66403c8748838f 0x287c1af8c6f015e 0x28dc1c287eb0fb2 0x1daa03cc38702d6)) (q (w 0x6664008b351956 0x7ee34c891f1189 0xd8c603860f1431 0x1f8212fc35906be) (w 0x2e9426c813b0096 0x1acc36185690d5a 0x143405780b10922 0x26a453d801103ee)))) (q (q (q (w 0x14d434c82f50bc6 0xdd2025c9090fd2 0x8ac231833f00ba 0x1dfc5a78019015e) (w 0x28bc153829f037a 0xe441db8a910096 0x4ac1a08161070a 0xe1c0b58a37106a)) (q (w 0x6f64d48bc48097 0x21f435680b10d65 0x3ac0de81f70552 0x1454548813501ce) (w 0x5841c289091636 0x193a152c10b070e 0x14b40c382ab8cd2 0x1b0c3a886ad16c6))) (q (q (w 0x112a0c3c6c70d66 0x61c05880af128a 0x2a4409a80e701d6 0x20d40b0805f1636) (w 0x42c24f838702d6 0xa9414f82a70cc6 0xeec1cc839b0096 0x20c10042cd870a)) (q (w 0x1dfc5a78019015e 0xa94517829f059a 0xe641c283bb0096 0x5ac51b88350736) (w 0x44362404b870e 0x14d434c82f51352 0x133a100c9090fd2 0x1d8429a89010aca))))) (q (q (q (q (w 0xa963628007008a 0x8ac06388bd113d 0x644b981f510a2 0xa7c15281f58efe) (w 0xedc1008a2f054e 0x5ac51b8835070a 0x8061c3818102fe 0x6f400882a9015d)) (q (w 0x24240f48b1b0a2a 0x22ec100816b070a 0x23a2152c391070e 0x61c02780d90a06) (w 0x2a4409a813901d6 0x7a43628b1b0896 0xe6c1cc81610776 0xa9c24f8a37106a))) (q (q (w 0x198c1528385053e 0xe4445d82010216 0x12c095805f0682 0xa9c14f81f5070e) (w 0x80408582a5145e 0x5ac025817f0302 0xe441db8835146e 0xe1c1a088bb070a)) (q (w 0xfa43d9404b8256 0x2bc01e87af02ee 0x2c4073804700a2 0x2a440c381350272) (w 0x6c11580871636 0xeec02f8759000e 0x28bc1cd839902c2 0x1edc085849f0902)))) (q (q (q (w 0xe14153829f01f2 0xd041c887a50f72 0x4e200dc04b070e 0x14b426081870042) (w 0x2c436387511636 0x3c0688175015e 0x120424f810b0036 0x1ee414f80f90f6e)) (q (w 0xe641cd804b0f4a 0xe441dd805f0682 0x1e200dc385070e 0x2f5c1af82f30d8a) (w 0x1f6450f8169097a 0x662025c385070e 0x71a03cc76d0d8a 0x131a06cca1f0d8a))) (q (q (w 0xf7409782130602 0x16fc35f8ab304d6 0x26e44af8967151e 0x301c0cd858f09f6) (w 0xd7c1b1833d045e 0x127c32a8bd706b2 0x1b1403e80d9097a 0xa7c03c8a1f0dca)) (q (w 0x4ac0258a2f054e 0xe141c3839100be 0x21120b4ca37106a 0x11c02a803d07d2) (w 0xd8c3e989bb1566 0x25cc03e822b067e 0xa7c0578b4f0032 0x1dfc4008a2f054e)))))))) (q (q (q (q (w 0x28dc0b581690fd6 0xe141c38391106a 0x3e45eb825e82d3 0x6c0b487a70f72) (w 0xe1c1dd83b90256 0x1b140db401b870a 0x20d451b875317fe 0x1ef451782a7053e)) (q (w 0x6c3c1886f0fde 0x6e1c8805f070a 0x5a634c85151765 0x1aa20bbc38505ea) (w 0x61e5d28a911856 0x7dc05780b10d86 0x2ec20ccc5050022 0x5dc0cc89a91492))) (q (q (w 0x6c1dd83990736 0xe1c0b58161070a 0xe144d481688333 0x4e4611855282d3) (w 0x1efc09a8ba50e82 0xd5c07f844d06c6 0x82c1568c6f002e 0x2bc058816903ee)) (q (w 0x6643ec8a1f02ee 0x6c28283910776 0xe1c0b58835070a 0x24ec22580ae8333) (w 0x1d7c27a8503113e 0x183c30e86250da2 0x20d434c86950bf6 0x28bc1c3816b146e)))) (q (q (q (w 0x14541c2829f054e 0xe441dd8bb1036f 0x1b420e3c1990036 0xcf431441f58bee) (w 0xcfa100c0e7166a 0x97e281874b06c6 0x1a6434a86210855 0x2ec402a85150e8a)) (q (w 0x33412f85bf1566 0x1f4287819b018e 0x287c372843d07aa 0x20d42a1876b07ae) (w 0x32063ca2f146e 0x20d410080c703ea 0x28bc1c3816b146e 0x6640e38385054e))) (q (q (w 0x6c1c883bb0772 0x187431282d8818f 0x2ec428a86990d2a 0xeec3ac822b010e) (w 0xa7c1538a2f070e 0x3361c283910f4a 0x122c237840307d9 0x120c34c86950c3a)) (q (w 0x1d1c5d885530a2a 0x113404080b10d6e 0x5d40bc87e5015e 0xeec0668009001e) (w 0x150c28883870a0a 0x31c3d2829f0036 0xe6c1cc83850722 0x13)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(2,222653386473476),(4,631405940453908733152385753113),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(13,56520824224694919793991705),(20,9445602261633785372806),(23,13691822217),(37,42373706370846579370592145608595128364),(41,193140711054053807001964789769),(45,240188176051341563911030865924),(47,69824693149721),(50,65288783422205408773832849),(51,905319193217540233),(54,8523792463),(55,900803498022609028),(56,900812294115631236),(57,8707705471040325058614),(58,55617339742085306919870537),(60,318541684397395808925664539325603192242230),(66,702630817948237910),(67,579412462087871098725476704389),(70,12953501750),(71,720662262378037341),(72,8523358232),(77,1824000733125787664),(81,100067035119783),(85,225203073663139875),(86,14647039066893768007684),(87,95668115996806),(99,631405943110271412110912643097),(108,347125402590002418022874335994572307873836),(114,62871559003804802212831372),(124,17114603735),(128,990894183341555753),(132,215425142586392244015402713092),(136,6899870508621260685452),(142,1062952328209211555),(144,824246153520513171),(146,968374536876777616),(147,631420150498008126055739801686),(148,963857191877664914),(161,468428243020881925),(162,8043699253277296402579),(163,1008876143438897217),(164,7121271971546856669276),(165,106114213781525),(168,110512529809561),(169,36876591312698638216871957),(173,9445804936813304217769),(180,631405943664020521940209377305),(182,1004350551364132889),(184,51683154108442),(187,77075920870899444068392985),(190,486445940065509396),(195,973048679308354241745704402969),(198,12349243429),(219,77075920861925230833492012),(221,7969961822626277163157),(222,9408852909565364494498),(226,257518731880334812791630348292),(230,118479084213250051027828758),(233,8707732492637753811089),(238,126456320278593),(250,923333041971241093),(253,9408911437117992951954),(254,102265856204840),(256,5977416196494345895961),(288,869297544702009501),(301,4706091011962160833500326635577412),(302,1035923583082487970),(304,126456052408487),(306,12483657793),(316,58337459990928342710452311),(325,60755311621173496046141574),(327,831925025987217026776547139600),(329,32438747471907),(330,7416415369282788245638),(341,531478638207057970),(343,128654404575399),(344,869295345208893593),(345,3837206520499544596516),(354,106114483298452),(356,292185285143130405016711774231),(357,900814489178701844),(376,77380624464303882124443856),(379,8560329690579020873893),(384,3763460089244863840260),(390,58337570675921678262050950),(392,866596112242180292797012377630),(393,97318121750662),(398,140203236532439),(401,70125113998062017867710609),(403,3173164278886158188548),(405,990887036314665093),(410,4501537032622934810643),(411,58830851776553),(412,262470492037476323446537592862),(421,34088551759894),(425,257510268550921167363929022489),(430,828762947891486873),(446,89070979162196),(447,12885590075),(449,6899866003371560403078),(459,918837139931898003),(465,14610172621787475927056),(469,572022027821768727),(473,4686022498755333808183),(474,311984466277949306299178270736),(481,140203504943297),(482,8707655931444424056965),(491,109412279795844),(493,102816619462809),(502,13423386756),(503,13691822212),(506,179226167279687),(507,179227241021511),(508,179227241136199),(510,14362935495),(511,15436677319),(512,15436792007),(515,4056937535863762914958918949142660),(518,2576128492271936313337056757792784),(519,18740379566573784135835670),(524,14462598670296438546457),(534,89070643503128),(540,1824016129241759820),(541,1623493642814782324740),(542,923326993851793540),(543,515045020690834944425465094277),(545,179772432990212),(546,257517220723060294505497509892),(547,986377388634980484),(549,128657491853447),(552,53332622811168),(555,468421093242339333),(557,4095654622005155168302),(561,554649429692801414305321910405),(565,59379332751380),(573,50583239729188),(574,12064458881523320717328),(579,274854729019146898384798203934),(581,1513254010118275088),(590,1008921229187940496),(594,531476439183843350),(596,14647120165776485146642),(598,4501537032622934736915),(604,572024230804963375),(608,6107603012),(618,65289926931163698564653111),(630,61963942288379895728021637),(634,60480052191273),(641,90719507546152),(648,15034196124),(649,15772418269),(661,12913153249393756520478),(662,12913288357932669026334),(663,12913288357382577635358),(665,126454710050918),(669,140203706245335),(671,101166680842373),(672,1144037465621446814),(676,436899745752399889),(725,8781690628810659405990),(726,8781690601864973402134),(730,628940037776913478527738871934),(749,53332488216599),(754,552159645417589404103428751436),(761,1837528577391312941),(770,1648378493627318318),(771,1648386740300103726),(778,1148547663124029610),(779,140754603040943),(780,140754603008175),(781,1144045712696983726),(787,9408852908467262062726),(789,463922444504834121),(797,69826371108926),(799,205521622862499596563317391364),(800,101166076895385),(825,106115154444448),(826,184661330094096389),(833,2576158204948905274243567503949862),(838,468414498119122961),(839,414377899861549080),(850,152284642295812),(851,1751958535203831884),(852,216056316706820),(853,3320567072149536391172),(854,218255339962372),(855,12483526721),(856,1806001730732277836),(857,1783468336479453200),(858,224852409729028),(859,1842015131635269648),(862,64878568857670),(863,382828510462550021),(864,1751943139087859728),(865,1765453937969971216),(866,1013405584475791494),(867,1805986334616305680),(868,70126220505434772992385079),(869,60755754297986471634763909),(870,20273120517570417980819452971905597444),(872,1062944630419726469),(875,3252503),(877,3350807),(878,3219739),(879,905318643394617489),(881,3350811),(882,842268248611356806),(886,3318049),(887,828743702545236036),(889,3252517),(890,1013416030708703366),(892,3252519),(894,3350823),(895,3219755),(897,140203236450505),(901,842268248611332230),(902,27204004159657834918928402),(903,3219773),(904,1769972933713313868),(905,3252551),(909,3350845),(912,311984466314865314643757482000),(914,89070240825423),(915,572013781484757033),(916,3252549),(918,3318097),(919,3285319),(921,106114751643782),(922,436896996973273119),(923,1783483732595425356),(924,982955825293259964260374749202),(925,14457078652109820798005445097274081284),(926,1837526928123871308),(930,900808995714924616),(932,774708206148550700),(933,756693807639068712),(937,1144003375592931454),(940,89070912028804),(943,1035916984536039526),(944,963859390498111574),(945,864780198695960640),(947,89070240825428),(949,819744202422255670),(951,12483108922),(953,729666712316706840),(956,97318390186118),(957,140754603040990),(968,423386199433338905),(971,100616656593040),(982,9408708775135029731462),(985,128657491853468),(995,65893984305373307922112576),(997,102264782463000),(998,869292046472691846),(1018,128657491853396),(1020,57180846399524),(1021,7932969247590541795488),(1023,414377898653671448),(1028,1053966022695403578),(1031,71335257415371104779002013),(1040,8523265057397478129798),(1046,8080516166485946712196),(1048,549504031228649507),(1049,62870636635070970534658181),(1050,14698373277),(1052,869290396399935622),(1053,77378373727306169065906310),(1055,7932928714643535429766),(1062,828762948428259472),(1066,7121271971552024567942),(1068,869292046204256390),(1070,7563944286425543966854),(1081,423386197889835030),(1082,633895425966095133300089233584),(1083,4353823461296977666073),(1084,391858252256043033),(1085,468422195707224100),(1086,56523702268096275570393232),(1087,900822186230169658),(1088,69822255308815611099938950),(1089,17181958319),(1090,12348334101),(1091,140203303690406),(1092,17114603742),(1093,23575861470594267242283024),(1094,9445602257235738886297),(1095,32039854985043495507607556),(1096,8523404677778193956936),(1097,1144007224353341505),(1098,193135270371347694958948777988),(1099,94569275629715),(1100,486445940937695273),(1101,59380540481577),(1102,140750441808041),(1103,8707655931444088512657),(1104,71335257271255916770336908),(1107,463904850171019305),(1108,117660294774935),(1109,140750441783456),(1111,14832058476),(1112,12550660253),(1113,283744370790965256),(1114,126457260343401),(1115,67627213717540),(1116,1148549307223376006),(1119,576947766344208384896357548176),(1120,32039854985043496313012240),(1121,4686022498754260066359),(1122,1004422574141300882),(1123,101715093749800),(1124,8560158546095726968968),(1125,837758600931737658),(1126,95668115996756),(1129,97318120980524),(1130,869289847181066376),(1131,47834460618772),(1132,14497276039),(1134,8560158545546373832840),(1135,869295345141883030),(1136,6912770084),(1137,1044941228033253512),(1138,17181958375),(1139,1044936280230928520),(1140,923333042709495965),(1141,8560118008751278309512),(1144,8560118009301034098824),(1145,12550791341),(1147,12550676639),(1148,572024229395619902),(1149,68009493651589786521206920),(1150,53332018757652),(1151,9371810715761507786807),(1152,140754602959063),(1153,499956736397221924),(1154,106115221495968),(1155,7416419876731041923208),(1156,123156845822017),(1158,842259452048605331),(1159,1040453574143320214),(1160,1148547662855545033),(1161,69822948237334),(1162,725165861937872960),(1163,127005942538403),(1164,69825297104947),(1165,61030076842052),(1166,35738288791561),(1167,140203706245307),(1168,25993897523213369436422148),(1169,7248601124),(1171,129208187412678),(1172,69825498619949),(1173,1053968771273293926),(1174,1153027618821578897),(1176,463901001410486308),(1177,968375087236694169),(1178,1144045712696983723),(1179,128655344099495),(1180,531457195314110505),(1181,8707786537483153735837),(1182,752166015937077318),(1183,101167352062115),(1184,9445795929614049476777),(1185,455615133428830169469295992983),(1187,100616656593046),(1188,118209782292633),(1189,328785314934104084),(1190,118209849516185),(1191,50583239729172),(1192,47834460659732),(1193,468421095054409748),(1194,436884899660742676),(1196,6912581668),(1197,3579096243393221804052),(1198,59380540809289),(1199,50583374045252),(1200,17047142519),(1201,574473998048322653684473716761),(1202,463906499706937385),(1203,50583374045204),(1204,127005942538409),(1205,9445795942808457650352),(1206,1004422576154566802),(1207,95119098486937),(1209,1053965472738410592),(1210,56630687899686),(1211,391847256133091353),(1212,752158315597078536),(1214,7932991746891208949792),(1215,193135270555792614949463916548),(1216,67626139820052),(1217,1071984270166909129),(1218,53332018872340),(1219,31133492715770148257153028),(1220,999917328266346633),(1221,3837359656632314044433),(1222,106114214822036),(1223,129208187412646),(1224,247711724743057416),(1225,70125113957525223174881433),(1226,391843405828882440),(1229,69826907979838),(1230,7248511027),(1231,531478088451285062),(1232,140203236335782),(1233,15503581353),(1235,50583374045257),(1236,131403183644834),(1237,3800452665382795550758),(1238,837765198806908986),(1239,531472590490353686),(1240,67626139820100),(1241,70730425507637967457575008),(1242,109962438172777),(1243,1153052360249286801),(1245,123156577460320),(1247,463904850170945558),(1248,8707655931444423991429),(1249,8560284664479895593158),(1251,101167352111273),(1252,55617339931263982684496008),(1253,468421096061042709),(1254,7084369471806633083028),(1255,59380138156052),(1256,15772115117),(1257,14832853179),(1258,14905257468874591666192),(1259,140203236073638),(1260,101166680973460),(1261,1153052362061488304),(1262,140754602934447),(1263,9445881512850846253229),(1264,140750441807905),(1265,9445881510651823202480),(1267,69822948237350),(1268,106114214789273),(1269,1008899235531980865),(1270,4095654622005155168305),(1272,828721712044146773),(1273,574474000999981850562608422937),(1274,102816082665626),(1275,140200686059696),(1276,887299847174111366),(1277,29017097651082266016989200),(1278,23576414872910430543740944),(1279,29620711947609596695445539),(1280,292183169190877664491053064261),(1281,9408902454662783312048),(1282,140200685994144),(1283,3837337145231112699925),(1284,67076719550509),(1285,123708011552928),(1286,38387305910397901178519568),(1287,10256772556582583205911),(1288,6899802946929463296140),(1289,123708011552925),(1290,1153052361323290800),(1291,17114341551),(1292,17114710241),(1293,65289410679062857581273236),(1295,1499271),(1296,995408229403304106),(1297,15436791927),(1298,1153027619761160345),(1299,101167351980185),(1301,4021858629163736662037),(1302,3837107434709732958216),(1303,12550774947),(1304,140750441873577),(1305,140200686059689),(1306,727947130590235460932083179554),(1307,12550643859),(1308,842268248611397716),(1309,118209849516179),(1310,8523710556),(1311,59380607639588),(1312,1148544911861424294),(1313,486445940065509412),(1314,468421095860019270),(1315,67077457846357),(1316,17114710111),(1317,8818075149170713051174),(1318,1058442681066487971),(1319,828721712044187733),(1320,3837386668332527419400),(1321,140754602025055),(1322,70124486763723117422739619),(1323,1044941227764793508),(1324,17114652865),(1325,869295345208991904),(1326,633902075020948267349203140680),(1327,25993159635432724009992196),(1328,141300197458016),(1329,4353854987594686193689),(1332,100067101384758),(1333,3837170490052855488520),(1334,414377899861377029),(1335,193135270371347692210505252868),(1336,9445881431478730416153),(1337,257510570782376071020819980296),(1338,140754602959067),(1339,1053962173263855674),(1340,314460346208932596312183013380),(1342,1076430138118160478),(1343,33549388792942766262992900),(1344,999917878961684551),(1345,382846105198862344),(1347,1764762772904203417283678754177028),(1348,4686022466316049661978),(1349,70730204146695338711990296),(1350,1053962173263904832),(1351,50583239335955),(1352,382836206641291283),(1353,3837107435809445978117),(1354,1582164136393311396620385390854148),(1355,436871705521192977),(1356,38387305919409498479771664),(1357,468421095389954068),(1358,7895967658206644846657),(1359,56629546901545),(1360,3763460089245669244944),(1362,56630553681956),(1363,572010484828979259),(1364,1053962173263822902),(1365,1008892082800304153),(1366,414377899861549092),(1367,32039854998555396720361488),(1372,201762665545732),(1373,53332421550100),(1375,1053962173263708200),(1376,1144003376062832766),(1378,572010484828954679),(1379,38387896044061079367925786),(1380,3652860693447008468996),(1381,572022030372134943),(1382,302093036734617024374298140693),(1384,3505034512886631948292),(1385,572024230804463647),(1387,572010485097603098),(1389,427877700808679444),(1390,292768063391211537),(1391,4686004451915929427988),(1392,21103969179243074555277377280701726750),(1393,797194311400996900),(1394,105784551419031454325391380),(1395,89070979162191),(1396,46734747738132),(1397,490942942623146004),(1398,6510207008),(1399,20273120522523690143952381524675018756),(1400,828752497564360772),(1401,1427699362033156172),(1402,101553347930352102320373776),(1403,436899747496984607),(1404,4353900032386247475235),(1405,436900847009046560),(1406,3837251552646923583513),(1407,328789163828871193),(1409,89070979162136),(1410,468400752277372933),(1411,122060489056413),(1413,283744370790965268),(1414,837758601670074426),(1415,59380607557667),(1416,14462819353826146312208),(1417,533583854794051463074821556128477234724868),(1418,12349530135),(1419,572022030372397118),(1420,9445746397716005068960),(1421,51682885672982),(1422,4501537039771236974642),(1423,6494042138999314997388),(1425,129758144053359),(1426,783714856385847430),(1427,12953510054),(1429,4353697344013394501654),(1430,71334740861516989100040349),(1431,59243748473242993550229637),(1432,468400752277127173),(1434,819744202623696950),(1435,486445940535369796),(1436,807172572763133262769930436646),(1437,140750441865376),(1438,2393517470617405200426043208499204),(1439,3837170491702391414819),(1440,2150158272886847717526312782544900),(1441,1346637318593495086),(1442,631417430340982836227918454809),(1443,486439342995742761),(1444,57181181681705),(1445,531457195313979417),(1446,3837283095438648746009),(1447,123156175167584),(1449,436879402505281544),(1450,1153027619828375712),(1451,572024230268117079),(1453,59380809400388),(1454,69825297129527),(1455,869290396399902854),(1456,4685909891718998056985),(1457,216057726263300),(1458,4685968438514153873433),(1460,819743653069250706),(1461,53332622581777),(1462,38387305919409498479984711),(1463,257522661147534504764931063812),(1464,2393537275542229060697059556999172),(1465,468421093242380293),(1466,12282306723),(1467,436884902143983641),(1470,4058752127208035762198),(1471,3732381840981658155370560411082772),(1472,38387933023129164310626320),(1473,689104075006484521),(1474,4353900020840033230883),(1475,531476438915391558),(1477,140203236311206),(1478,108309143945314),(1479,7248568412),(1481,8117490718327281189009),(1483,53332153114644),(1485,59380607975492),(1486,32040113316027771239383056),(1487,8560226109437932511365),(1488,33551602663468981058895918),(1489,14499672296930857369604),(1490,1769961385082691605),(1491,14499523666597409636360),(1492,3800421139085892444185),(1495,193135270740314107678650736649),(1496,53332622876704),(1497,436900846606229529),(1498,4381532824272802590414346522083366),(1499,292170473846228521325665894420),(1500,129208120172745),(1501,311992929939422362203222278174),(1502,15503646889),(1503,4353895523839958990921),(1504,553990587083579417),(1505,53332622319625),(1507,4353900032388126613551),(1508,7969822189595405746312),(1509,57181517226025),(1510,572022030170857527),(1511,486445940065468436),(1512,59379802611732),(1513,76775054655256758290907283),(1514,463918595274367017),(1515,117658147291287),(1516,92919806705748),(1518,4686022498754461417503),(1519,970583378695953346030840692752),(1520,314473646569893875051563532364),(1522,1148539962314285218),(1523,1144007225158811774),(1524,9445777915215808602288),(1526,101167351898259),(1527,69826908110942),(1530,4501537032623069241394),(1531,8707705471039989588102),(1532,1049460773398061206),(1533,46734747705364),(1535,1144042962843959422),(1536,9371846778646071795783),(1537,129205167038618),(1539,126455314186407),(1541,900776556631875606),(1542,628911625031406149845175746576),(1543,468424944486260772),(1545,129208119943341),(1546,3579091706258489786385),(1547,106115154256022),(1548,3837251556495415623705),(1549,6912581673),(1550,212949262803023434589264822288),(1551,10256777044239291965461),(1552,14832099436),(1554,8117436673481881297029),(1555,7971279151660718952827076011491332),(1556,6494033130149181718626),(1559,54429986775078),(1561,15772115119),(1562,1652863947285708816),(1563,842265499294597160),(1564,11275149396),(1565,184665178586136593),(1566,436871705521209361),(1569,6309335946452026146842),(1571,591806674035683027318484590732),(1572,6383303118964600709204),(1573,4353679326865300561939),(1576,31435650401695414199042065),(1577,531454995149824019),(1578,69826908110910),(1579,139650460008513),(1580,14429905049),(1581,864784048261840960),(1582,490945691871977504),(1583,1008899236337696864),(1584,123157785346113),(1585,8187977805),(1586,12282175638),(1587,572010484829167638),(1589,69521130676578472141537432),(1591,102816619454614),(1592,900814489178906668),(1593,1035930730914709654),(1594,64683877601354501627150358),(1596,6899798442230055862412),(1597,36876591429803774273183794),(1598,8188158044),(1601,33551602663468979917799451),(1602,1035930730981941416),(1603,66498963701488990584733843),(1605,6530931123547442233478),(1606,531472589483319315),(1607,572010485097603104),(1608,4095654622005155168295),(1609,12482936897),(1610,1787953793829478418),(1611,842274297670336615),(1612,12282175635),(1613,59379332751396),(1614,128108541304969),(1620,4686004453566807531547),(1622,17614197983535865760860709009420877840),(1623,14499672300780288917508),(1626,106113879220377),(1627,140200686059680),(1628,19608181959034339802322495421376831510),(1629,1035951623917723847),(1630,12282306710),(1631,8117409653534122811532),(1632,57181181943876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2285773 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e115808705b1 0x384071807318e5 0x187431280870eb2 0x145434c86950c1e) (w 0xa7c00487a71762 0x31c3d28a2f054e 0xe1c00d83910776 0x7d45ff4009870a)) (q (w 0x20d451b816b0ea6 0x1fbc3de8a2f054e 0x17c1c383850012 0x14345c940098722) (w 0xab400b86c5015e 0x13dc462401b8552 0x31e32a8b8680e7 0x11dc06380f9109d))) (q (q (w 0x33602f885b08ea 0x33442981cb15d9 0x48c65e40098012 0x39618980e4819b) (w 0x1e44091c5151111 0x3e400487f11026 0x2e943a64175871a 0xd2411e852f12aa)) (q (w 0x15cc53b859b09d2 0x182c40b88a10112 0x18942fd860f0c26 0x12f434a86990c3a) (w 0x99428a839b00be 0x10a440541798f52 0xf6420283f1008e 0x42c4af88790272)))) (q (q (q (w 0x4ac2718813093e 0x1dbc0bc81998906 0x72c28285531766 0x243f888150cae) (w 0x22e20bac38d02ea 0x1a6c34a86930a72 0xd041da80b102f3 0x20340ba805f143e)) (q (w 0x3e440941c78012 0x240d481ad1636 0x22842fb8a7684bf 0x29d403e83210c16) (w 0x1ea434d81790d26 0x97c0e382db04ca 0x5e60ba8a1f0012 0xed407f80bb0271))) (q (q (w 0x166c11782e906be 0x183c40b86530ae6 0x14540d686990bf6 0x14143b785531766) (w 0x20340bc88150396 0x5d41a0800900be 0x8945a7833e82eb 0x5d20bcc363127e)) (q (w 0x17c62b4175871a 0x2302004c00902ea 0x102c1fa4175909e 0x2c2a0e3c5a10b36) (w 0x10fc00c425f8342 0x21742fb8a371276 0x124c3bf8a2f0642 0x128425a407f80fe))))) (q (q (q (q (w 0x1fe03f8972854b 0xb3658c84e50ad5 0x1342167c0690855 0x2fe41ff43059976) (w 0xc1426b435f89ae 0x220c0574305863a 0xe7e1fb89ae863b 0x17602e82270079)) (q (w 0xf121d0cb8f0b0d 0x10f414f816b1916 0x28bc51b8385070e 0xee61c88748876b) (w 0xf1600780070022 0x1a621eac3910fd1 0x140a1efc38505ea 0x24221f4c2630722))) (q (q (w 0x8402d43eb930a 0x101628284bb0276 0xb7c183c707060d 0x102e32b834b195e) (w 0xe1c154816b0515 0xf141c882cb070a 0x14d418242cb81ce 0x3ec16583b8860b)) (q (w 0xf52165c3e9067a 0xee628a85350f22 0xe121eac1bd0709 0x20d400d441f97ca) (w 0xf5443e809f070a 0xee41ef86c50596 0xe2a00dc3c514d2 0x6c009816f037a)))) (q (q (q (w 0x107a00dca690772 0x28dc49f81290a6a 0x6c1b183591162 0xa2c3a2401b8256) (w 0x28bc21e812712a2 0x112a0dec2a7053e 0xa9c0de82cb91d2 0xe1c1c2883502d6)) (q (w 0x28dc07d80e7044a 0x2f0433f41bd867a 0x179c27d850d024e 0xc6403e889f0336) (w 0xb2c00480af0d8a 0x5ac14f82a700f2 0x150c1c38385106a 0x6f41128a37145e))) (q (q (w 0x142c22541278036 0x12f406c41bd8a1a 0x271c45880d98252 0x49c1a0836306b2) (w 0x4ac00d82b5146e 0x222200dc54300be 0x12a093ca690772 0x4ac09383410722)) (q (w 0x2862025c54300be 0x19f444785dd0bf6 0x191c325832f0a02 0x18fc59e84b515d2) (w 0x16fc5488b7315ba 0x240738c3715ce 0x49e32b8385051a 0x17a439e812302e1)))))) (q (q (q (q (q (w 0xcbc51f8c630d6a 0x2dcc56e8b3d0c8e 0x140c39285bf1522 0x49c4e6820f0456) (w 0xa7c15380790cae 0xe1c1c2883502c2 0x150c00483b70256 0x1e651b8a2f056a)) (q (w 0x4ac19e80d906b1 0x22c41a0854300be 0x48e4728c6a81b3 0x28bc09585350aaa) (w 0x1c2c06c819b1112 0x1e44798a1f0d8a 0x6c02582b5146e 0x12e0b489088037))) (q (q (w 0x1d0421d847b0915 0x10142a9818701d6 0x2a440e583910a0a 0x5c057844d0162) (w 0x12c0fb82ad0552 0x20d41c3816102d6 0x6c48483c5070a 0x101203cca6904c6)) (q (w 0xfac326834d04ce 0x82419f80e70276 0xefc32b83850096 0x12e48481cb0012) (w 0x12a06cc3dd051d 0x4ac534807906ea 0x2eca025c01b076e 0xed203cc2b5036e)))) (q (q (q (w 0x2bc041805d08ca 0x2d3c00c897300bb 0x20d451b8a2f0efe 0xa9c14f838702d6) (w 0x1745544127870a 0x28bc3b68b350ed6 0xe1c0b58835146e 0x1e41c282a7053e)) (q (w 0x72c202405d824e 0x1df2093c0e7169e 0x172094c04509ae 0x273202ec04b0036) (w 0x2d3c00c81718456 0x8040b8876a830f 0x28dc0c381cb00f2 0x17451783b70256))) (q (q (w 0xcfa025c01b0096 0xd8c1f4893f0402 0x122a02eca370682 0x11142a9874107ba) (w 0x11345b980e9174a 0x2c407f8017026a 0x16fc0fb8c6f055a 0x1f8c0b487bf015e)) (q (w 0xe141c881770a0a 0x72c02e81cb1162 0x72c02e40799212 0xcec642405d82f2) (w 0x1a5430e8bf70c1e 0x2ecc03f41698d32 0x145437289d11162 0x20d403c805d02d2))))) (q (q (q (q (w 0x6e00d804b143e 0x12e0048add1679 0x176197843b147d 0x1fc41c68b451111) (w 0x24f41424079871a 0xfec20d841d102e 0x134426b84e707e2 0x664075840b01fe)) (q (w 0x154c28a82fb080a 0x14145d983bf0a92 0x89403c88150396 0xad4004812b04c6) (w 0xe343f886570ede 0x278c4df881680f3 0xbfc34d849512fe 0x2b7440683bf05f6))) (q (q (w 0xd2c09684b480ff 0x704080889509f6 0x2b7431f812b037e 0x195c02583310012) (w 0x1fc147881482d3 0x11141ee880b02d2 0x191c198832f18c6 0x309c025863f0e82)) (q (w 0x1e43e18add16e6 0x1fc4406876f0cae 0x6c1328009071a 0x2c341248b7e80f3) (w 0x8941b1833f01ce 0x1cec09a407f8012 0xbfc35f8add101a 0x5a61c68009077e)))) (q (q (q (w 0x21ec34889871495 0x99c02a851507ee 0x2c6c4d7852504d2 0x42439586c30272) (w 0x5c632a86bf0d52 0x244431a8a4b102d 0x19f40ff887f092a 0x2c3c2bb8b850bce)) (q (w 0x19540b480e902e2 0x1a6c07c8813093e 0x1fc3e18add05fe 0x99400483bf05f6) (w 0xe343b7880d00f2 0x24fc586407f8036 0x5c61128363067e 0x14544b3812d1635))) (q (q (w 0x1a6c07c877b1026 0x6fc08084fb1012 0x5c43e1812b00fe 0xe3400d826500f2) (w 0x5a456d8c1c80ff 0x72c56e880d12aa 0xbfc2828a8f1766 0x3e61c6800916ee)) (q (w 0x1c420b4c5db1839 0x1b04587851b0bd2 0x1d0439f83e30d5a 0x272c14784b30e86) (w 0x2a3c5d9826900aa 0x3620bbc2ff0a0a 0x1b0424f895f0e7e 0x5dc09c85db02d2))))))) (q (q (q (q (q (q (w 0x1afc54782ff01f2 0x20540e5850516ee 0x5c43e1807f15ba 0x241c6880d0ede) (w 0x6c03c834104ca 0x12dc0108b628037 0xd340e3864d0e56 0x222c17182df185e)) (q (w 0x41c08587b1010a 0x17c09d8135123a 0x98c2a186570722 0x1eda03cc009077e) (w 0x1fe07f810b060a 0x32bc16f891d060d 0xefc03f834b0272 0x195c004807901d6))) (q (q (w 0x1e9a03cc39104c6 0x16bc02e407f80fe 0x12dc142867d0042 0x19341988047096a) (w 0xd2c1a78137045e 0x1e9c32b831b00fe 0x243d2822504c6 0x171c4b140478722)) (q (w 0x106411f87bb010a 0x3ac0968caf0696 0x2402f8079008e 0x150c3d386570f62) (w 0xbfc4bf840e808f 0xd4a02ecadd077e 0x1740e083bd112a 0x2dcc0258331065e)))) (q (q (q (w 0x243d18add0b7e 0x1e63d386570f62 0x1eec14285b11279 0x139c4c4890f17f2) (w 0x1edc26b84d107e2 0x3ac20580ff0216 0xbec20285490a2a 0x1ee41df85051766)) (q (w 0x98c11280471556 0x4ac3d3865700f2 0x11e1c887a50012 0x16c42b98a4b03f5) (w 0x1eec071822f0ca6 0xd8c5de835906ae 0x1a6c480812280f3 0xe1c03c812b145e))) (q (q (w 0x1d6203fc3910f4a 0x1874639808701c6 0x145434c86950c1e 0x1ee41df8bb305f6) (w 0x28bc03c807f1556 0x11c47989d1070e 0x6c00483910f4a 0x2ba00dc01b0d5e)) (q (w 0x2ffa023c8a100fa 0x16d40b9850d13a2 0x273408886c50326 0x1d4c115808301f6) (w 0x1e65178783146e 0x1d4c20b841d165d 0x134448684d709ce 0x102c07f810b10d6))))) (q (q (q (q (w 0x49c202822501d6 0x72c1df8a2f0fae 0x145400485050a92 0x1fbc03c886f1766) (w 0x201409583b70722 0x12a03fc05f0036 0x1fc35f805d065e 0x258403c886f0396)) (q (w 0x241db812b100a 0x17c1c887ef10b6 0x2e3401e404b8036 0xb442f380c9171e) (w 0x14345ff82a705ae 0x64c2da817309f6 0x1b943eb81e90b7e 0x20c07d833f06c6))) (q (q (w 0x1e0c51b87530456 0x3cc3a9403d945e 0xd8c4ec405d81f6 0x2e943a0828e80f3) (w 0x19fc5878b470c8a 0x1fe2df850517a2 0x2e740bb81690271 0x1fc2f485ef195a)) (q (w 0x2b745478bb305fe 0x1f5c2df8b7316ee 0x72c282805d00f2 0x12c1a0803d10de) (w 0x241c887ef145e 0x1ef402f801b10b6 0x6c62b801b00be 0x944520400980be)))) (q (q (q (w 0xf62fa800c8037 0x12e23c8c350c0d 0x167202fc1a11165 0x1fe32a83f30b6e) (w 0x2160f78b5f0001 0x201a043c20706ad 0x32613287dd071e 0x193a06cc2190f89)) (q (w 0x43c55040d581aa 0xc0207cc4c50986 0x127c58d84c3021a 0x4341fb84c68247) (w 0x148c39b888f0e26 0x20e2091c49f0246 0xc3416a412793ea 0x14e41e1412d854e))) (q (q (w 0x5c628e84c882d3 0x31f20bbc37d0f69 0x294c26441798cce 0x2eba0c3c10b16fa) (w 0x26fc27a835105da 0x6e41c341998472 0x20a20d0c31d0d2a 0x6de2fd860f09ea)) (q (w 0x706414822f110d 0x29b20e3c5bb1831 0x2e9c39541ef81d6 0x6b455083f7009e) (w 0x25dc1198239046e 0x127c263879106a2 0x2c8c2cd41fb8216 0x4e20ffc22f180e)))))) (q (q (q (q (q (w 0x193a028c0510392 0x142425942018cd6 0x99e33883b284cb 0x4f609e80df16d1) (w 0xd441a681a90225 0x1aa40268412850b 0x262c46086c3090a 0x46608c84d2851f)) (q (w 0xd601a846707dd 0x134a154c4f712d9 0x209209fc14d027e 0x194c32a88290e06) (w 0x1ac2e48286829b 0xbb4086828e850f 0x15ec2bc8c2f06a2 0x267c2cf851f0c96))) (q (q (w 0x8e41f989ab00fe 0x111203fc5c30caa 0x9c2147cc6307ba 0x72402785530182) (w 0x2a640e18bb08597 0xaca16bc505081a 0xb5c481868905c2 0xa3c22285830596)) (q (w 0x16fc5b98c6302f2 0x1994000878f151e 0x150c40f882b0ca2 0x2bd2159c8230a0a) (w 0x1ab455d87430266 0x9ac1388231111e 0x2eea118c2cb151e 0x154c0998abb12ce)))) (q (q (q (w 0xccc1c942d78a9a 0x1d04356870f040a 0x9b416b848b0e86 0x25411882dd05be) (w 0x25628282cb151e 0x1b0439681c315e9 0xb5a118c7050e12 0x2bda16bc5530386)) (q (w 0x1cfc55d86c10266 0x9c416b848b155e 0xb2c04a82310612 0x2a3c222857d0b06) (w 0x1e3c118c5050b7e 0x1a0415a8823103e 0x75423142d78566 0x3dc030822b0da2))) (q (q (w 0x9ac49881c085bb 0x13a419c85528383 0x29343198a8d0906 0xc0640f82fb1276) (w 0x15fc2c183350889 0xa7402343058cd6 0xc041698a4d033a 0x6dc18281c105f6)) (q (w 0xd940a687f31272 0x28bc11188070c82 0x179c2828771103e 0x11e41185bf0566) (w 0x73c13680ad0dd1 0x154c0d180bd112a 0x6dc31984830a9a 0x20920a6c2fb103e))))) (q (q (q (q (w 0x223c1f883fb133e 0x8bc11988290b4e 0x6dc0a6826b1262 0x160c64c87f30cae) (w 0x11c3b180d1088a 0x4ac1598505103e 0x16fc2a185e705ba 0x1d5a023c823103a)) (q (w 0x9b430380b9015a 0x2b611c89311206 0x84c2c18b6f0965 0x2b627a8239015a) (w 0x326432080870ec5 0x2b4414414d86ca 0x5343f980470b8a 0xb5c09585bf05ba))) (q (q (w 0x179c41185050a86 0x11e40e82b30d02 0x254a056c0eb12a5 0x14141f2821b140e) (w 0x11a0a6c5bf1046 0x11e2f4814d0bde 0x2dcc33c8a8f051d 0x11c2e18b830f1e)) (q (w 0x11e4118505103e 0x53615d82bd15fd 0x11e02385f10fb9 0x2d241f18af30725) (w 0x191433386690966 0x291c0dbc5bf171e 0x1414023881f06ee 0x19ac52341c19046)))) (q (q (q (w 0x11c41181c1100e 0x16dc1f98186808f 0x2e7426241878ca6 0x49c0cb41098212) (w 0xace1b3893e8383 0x8cc16bcb43052d 0x1a242ec82d685bb 0x19944f382330702)) (q (w 0xb5e1d3865d065a 0xc0611582230ebd 0x1fb2183c2290ebd 0xcce19f83010722) (w 0xcca19cc0f11391 0xd9464c87bb01ee 0x20a443180090f3e 0xd4e1c787ec8667))) (q (q (w 0x14cc1998361067d 0xccc1b0893f0717 0x79c3fd83528767 0xe1409288170f76) (w 0xecc603838b04a6 0xccc1b08359164e 0xed61c788168767 0x1d7c3f68229190a)) (q (w 0x28ec1d980870602 0x4221d9c33306c2 0xf942be82cb012a 0x1e7c3e6827902f2) (w 0x291c60784b31062 0x127c64c81210a0a 0x218c43685bf18c6 0x8940798a130faa)))))))) (q (q (q (q (q (q (q (w 0xe3c3f687bb0602 0xd841db88570f02 0xecc51188690666 0xf3204ac20f0cd6) (w 0x1e0459382530dea 0xccc350833306c2 0x218c0738b968213 0x21a41998361067e)) (q (w 0x4241c541218766 0x25604a812110da 0x205c19983611909 0x2c9c1994109812a) (w 0x45c18383da8243 0x484124835917ae 0xecc1b083870212 0x2561998095102e))) (q (q (w 0x42639981d70f75 0x1fb2090c3e50d59 0x21c2124c31f1412 0x19ac33288170f5a) (w 0x9263dd87810492 0x218c12486a110d9 0xf2a124c3cd0792 0x78c3dd4301862a)) (q (w 0xcce41c87ba860f 0x9243c081090795 0x1a7449488708213 0x1eea084c8630212) (w 0x424436838b83d6 0xb2c53c41098492 0x291c63183050462 0x205c547866b051e)))) (q (q (q (w 0x23cc436850502f2 0x2dcc3dd883903d6 0x215c3c086570b7e 0x9241db80951006) (w 0x4243f687d510c6 0x21c40bc8a988463 0xc1c3cf43058d3a 0xed2118c2490462)) (q (w 0x1fb43af87bb146e 0x8c411282290442 0x62c58f85328453 0xcfc08487ed0f76) (w 0x1e0419982490452 0x42611883250492 0x8a634481791921 0x4d412f81a310e5))) (q (q (w 0x14dc39941a3820e 0x125435083cf0ade 0x86457f423189b2 0x8c43f682fb108e) (w 0x1e7c3c08a0b079e 0xdb435087d506de 0x179c51e42318212 0xe2c118424989f6)) (q (w 0x14340b4892a8463 0xf3c31387330a16 0x1eec350878103d6 0x22c4399416990e2) (w 0x1e040f583cf060f 0x42c48988170d42 0xdbc3cf823110d2 0x4240b480951006))))) (q (q (q (q (w 0x141443141698f76 0xcce03b82be8463 0x21b21c5ca4710c5 0x218a1d9c1690462) (w 0xdb43ea83b7036e 0x4241d9867f0cd6 0x2aba0dbc8570bce 0x17b40a682bd0596)) (q (w 0xb5449a86348767 0xecc3f68089063e 0x15141788a3d0b5e 0x113422088570906) (w 0x23021d9c8710a32 0x17b415e826b046e 0x72445587ed0576 0x215c51e8553037e))) (q (q (w 0x5a4436836d0faa 0x200c084836f0f3e 0xaee118844d012a 0xaf60b4886d0b5e) (w 0xbc424688b50575 0x148428c83b3057a 0x5a4436836d0faa 0x6dc084836f0f3e)) (q (w 0xaee43887bb0882 0x11841e08cbf0e65 0x1104178863108ba 0x18b44f08550857b) (w 0xc1c31a42f18906 0x17ec40b82bd05e2 0xaec4cd8bef074e 0x195c0b4886d0f02)))) (q (q (q (w 0x6dc04a88030212 0xc7215dc8710f76 0xaf63d681d703ce 0x18d4178c51505e1) (w 0xb5417a869713b6 0x1fb4044831f1142 0xaec15e8817071e 0x21b43c084410f76)) (q (w 0x1a5a15dc1b702d2 0xaf6318863505e2 0xbc61e788390c26 0xbc417ac31f06a5) (w 0x21b440b81b70f02 0x79c45f431d82d2 0xbd41e786310c6a 0x3fc43485150bf6))) (q (q (w 0x244c553899b0d12 0x21b418e8871074e 0xaec0db865702d2 0x205c33580951006) (w 0x6dc3c08306836f 0x30cc41c83ce85eb 0xbd617a81b70f02 0x6dc17a88351255)) (q (w 0xe820dbc7bb0576 0x16fc15dc5f10432 0x2bc61284fb05eb 0x14cc51b816b0ebe) (w 0xa9c15687ed0f76 0x1e041c38c33070a 0xab6084836d0faa 0x141c2a981c90d6d)))))) (q (q (q (q (q (w 0x1464290848708b6 0x266c183c6050eba 0x205c49c83a70d12 0x1f5442b8665055a) (w 0x254401865706da 0xdbc3cf816910da 0x230a156c5cf0212 0xb4067431d8ce2)) (q (w 0xab434e887086a7 0x13fc33f42ad836e 0x29cc34443b38cd2 0xc14243804f0182) (w 0x114c28c85210bd2 0xdb43ea85530a9e 0x6dc34e88710cca 0xdbc3cf816910da))) (q (q (w 0x25440181090cae 0x17b40a6840c860b 0x1c3c4958393089a 0x70c3dd86c3106a) (w 0xedc42b83050392 0xddc156836d0faa 0x21b40db869d10e2 0x4241b7879f02d2)) (q (w 0x223c0988c5c829b 0x40c1978b0504de 0xd3428c85d105c6 0x8dc25c86890696) (w 0x1f5442b814d075a 0x1a74438866506da 0x1e7c0b4886d036e 0x200c084865706de)))) (q (q (q (w 0xdb43ea85bf012a 0x5a443682310212 0x19940b4886d0716 0x5360db869d10e2) (w 0x291c327870d0701 0xc1c2e885d50bb2 0xc7434481030a32 0x24e41d38913154e)) (q (w 0x53440b832d1696 0x6dc34e88710cca 0x1f5432b816910da 0x4241b7836d0f3e) (w 0x25604a880310ae 0x42604a81dd1051 0xa9c0b581f51255 0xe141c388350ebe))) (q (q (w 0xe443f68a2f146e 0x42404a88290f76 0x4262f88c9a812b 0x53634e831f05e1) (w 0x49c14f818105a9 0x24b43cb41699072 0xc0441c41b78d3a 0x5fc09341dd879a)) (q (w 0x1ac26e815e82ff 0x305a118c1e306e6 0xc941e742ad81fe 0x4c039838685e3) (w 0x1cc4d4838480e7 0x2c62039c6930d2a 0x287c3b643018d42 0x1d9c2828018860b))))) (q (q (q (q (w 0xe2e008800f000e 0xf6421483dd0ee9 0x120c267877d12be 0xe2c2a785530a2a) (w 0x11401f8041037e 0x3c00387670032 0x4fc3be438b8022 0x443b3804512ce)) (q (w 0xe2c0ab80e702ba 0x1c007803f0082 0x3c00c87670a0a 0x256a09fc011000e) (w 0x1d4a0abc7910216 0x3c3c8851d0d3a 0x1dc41828011000e 0x1c541c9438b8012))) (q (q (w 0x1ab435a85f3076b 0x191c197832d0cfe 0x29c21dcc3050eee 0x1e4428e87530716) (w 0x44003800f060a 0x10b4003800f0032 0x2944668011027e 0x154a09fc09d014e)) (q (w 0x23643be438b8392 0x9c2c2413f827e 0x72460a43bd9246 0x1a5431186988787) (w 0x4fc25e84e287ab 0x2b5c2f9839287b7 0x72c3908163147a 0x1b1c38b86e10d6e)))) (q (q (q (w 0x70c3bb81c905d2 0x19d20b1c505151e 0x1da41198895174a 0x58c1c7874911aa) (w 0x1c0078505151e 0xc14021803f0022 0xba436181cb0ee2 0x1d9c0e487770386)) (q (w 0x1c0078019085a 0x195c1a783510022 0xc944834163860a 0xba6021803f06da) (w 0x1ddc1368b7314dd 0xb8413743df860a 0x84c44a8b3d12fe 0x1da42df83df16e6))) (q (q (w 0x195c3bb876705d2 0x72c3b881c30392 0x40c003800f0032 0x10b40b18131060a) (w 0x58e09f84e70022 0x25f2170c05514a1 0x1df428280450082 0x643b3816307b6)) (q (w 0x58e0088007001e 0x145428284f10771 0x191c022804109ae 0xcc4075864d0012) (w 0x1d9c1c38161060a 0xf6c3be842d0032 0x26b40088007001e 0x29c1828163065a))))))) (q (q (q (q (q (q (w 0x2332174c0a5013a 0x58c32682e9130a 0x6405380a5013a 0x58e0088007001e) (w 0x2e613580b904d9 0x10407b836f02a9 0x1e02174c1e3007e 0x191c52343b99716)) (q (w 0x1cd44af8a870b06 0x1a3c3ba84dd0efa 0xcfc1b887690436 0x4ac09f8777041e) (w 0x58c07b85050a92 0xc143b380190ec6 0x1c00780110eb2 0xf7e3ff830487b7))) (q (q (w 0x22543b4896f0789 0xc143bb80d307d3 0x1c00780110eb2 0x261425183e887d7) (w 0x1d64182877707d6 0xfa6003800f0022 0x1da21f5c3e50975 0x13744b78775155a)) (q (w 0x4fc4af877d078a 0x1d8c282875902c6 0x1c00780190ece 0xfaa1edc3db0022) (w 0x176c1f483eb804a 0xf7c1a7834d07b6 0x14140b1812b0a92 0x3c00c87630ece)))) (q (q (q (w 0xc1432b8011000e 0x1df41dd897c87b7 0x114020895f07d3 0x3c00c87670a0a) (w 0xfaa1f7c011000e 0x3c00c87670a0a 0xfa21f5c011000e 0x1414022804112ce)) (q (w 0x1c00780190ece 0x13d41fb43e98022 0x323438987550c0e 0x145c44787370e22) (w 0x2e143ba84dd0efa 0x113c0bc85bf0d1e 0x25bc2a9854f0ed2 0x1ddc1e283bb07be))) (q (q (w 0x14143ac812b027e 0x12bc1f58399028e 0xf6c1f7801907d2 0x1d8c18281630cae) (w 0x4400780070ece 0x441748758827f 0x4fc0b18007001e 0x51e18089b4827f)) (q (w 0x10c01f836d1191 0x18242d341638b5e 0x16e40de83018f02 0x16bc0b18769028e) (w 0x4fc0f580450086 0xba421687910a2a 0x44003800f0eb2 0x12542154147860a))))) (q (q (q (q (w 0xc020b1c045007e 0x10c0b187751752 0xed20b1c305008a 0xe665a483018d5a) (w 0x7ec325832f065a 0x172c3b443b5860a 0x58c1ee8775076a 0x257c4b380eb07b2)) (q (w 0x51c27d81bd151e 0x3c3ac82e9085a 0x4fc1db8011000e 0x4fa0a3c3050cae) (w 0x1e4428a84bd059a 0x1a841828011085a 0x1d64174814703d6 0x4fc003800f0022))) (q (q (w 0x10458188fa828f 0x1d643b2803f0022 0x240088007001e 0x10c5ea83b882c7) (w 0x1da40b18775008a 0x4fc0f2815506e2 0x1d64581803f0082 0x1d8c0048765060a)) (q (w 0x1c0078753028e 0x2404840438022 0x51c3b1804302c7 0x10e008800f000e) (w 0x136c0f8836f02b9 0x1d2201fc03f0082 0x11ac2f883cf063e 0x23642ab84d90eea)))) (q (q (q (w 0x10c3be80410252 0x443ac813f03d6 0x51e3b88007001e 0x3c3a985350251) (w 0x1df400880070082 0xdb41478768837b 0x19943ba83cd0b7a 0x4a446c84d90aae)) (q (w 0x51c07480eb037a 0xfc216875903d6 0x1c020800f0ee2 0x1df409f87770022) (w 0x2f343c140078086 0x136c26785150a6a 0x1df400380090eca 0x195c02280410086))) (q (q (w 0x294466813f060a 0xa92003c09d014e 0x163c1ff400f8a02 0xfe2c7861a8023) (w 0x252020c58f0801 0x168c04a40438c1e 0x2762d48094808b 0x252052c5a50129)) (q (w 0x163c12e40a78b4e 0x4fe2c782608253 0x17320a3c5c50129 0x172404a41bd8b1e) (w 0x9862e3809484bb 0x252128c2510129 0x184404a42a58c12 0xba61fd8094859b)))))) (q (q (q (q (q (w 0x25212bc2570129 0x93c04a424b8496 0x96612c8094849f 0x25212ac2550129) (w 0x278c04a43059342 0xee64d18094876b 0x2521e2c6150129 0x224404a43db9406)) (q (w 0xfa6410809487bf 0x2521f5c8e50129 0x2ee404a43ef931e 0xffe4c1809487f7) (w 0x252200ca590129 0x16ac04a44058c32 0x103e48780948817 0x252209cc130129))) (q (q (w 0x220404a44178e06 0x106e48b80948833 0x25220ecbbd0129 0x163c64e42f785ee) (w 0x96e12d8094883f 0x252216c9690129 0x27cc04a444b8b5a 0x119e493809488c7)) (q (w 0x252236c6c90129 0x163c1af401b8036 0x11c64eb809486bf 0x7fa04ac2870129) (w 0x126416741ff8b1e 0x243b342878b96 0x1484569854e859f 0x23604687f288ff)))) (q (q (q (w 0xb6414f843f015d 0x5ac0c187cd09da 0x1c22e84690106 0x3c547888e887f) (w 0xfd457c448196e6 0x132610c8c9a8923 0x1b92057c007015d 0x1c39944cf800e)) (q (w 0x138e003877889a3 0xe0a278c0070f59 0x1c21e4383800e 0xc36003830c887b) (w 0x1f32223c007088d 0x1c416451b800e 0xc4e00383128a4b 0x20e21f4c00707d1))) (q (q (w 0x1c41d4533800e 0x1556003883e8a6f 0x21622abc00710a9 0x1c014455d800e) (w 0x157e003885c8053 0x2d7a20cc0070831 0x1c1454561800e 0xa5600382948517)) (q (w 0x27e2072c00701c9 0x1c5924579800e 0x49e00381268b13 0x4b20d0c0070341) (w 0x1c042412d800e 0x70600381c0810b 0x5a20a6c0070299 0x1c0ee4169800e))))) (q (q (q (q (w 0x1e003817e83bb 0x5fe05788f70791 0xae613682b904dd 0xbbc0d980cb015d) (w 0x42c48940cb879a 0x163e08d80ae85df 0xdcc2cfc35d0ab9 0x16bc2d883da8b43)) (q (w 0x5762b0815c8b47 0x1a422d2c261014d 0xba408c45a78086 0x76e0ed84d08233) (w 0x5ac0e045a98796 0x706186851b0586 0x25ca161c3731325 0x16ae30b861313b6))) (q (q (w 0x10b22d6c2ed0c0d 0x14cc27845b786ce 0x106403583fc8b8b 0xac200dc36b0036) (w 0xe3c40a42b189a2 0x319408d82b08833 0x242441342b18f72 0xf9409142b18562)) (q (w 0x2e1419b858d1836 0x17c451f8c630992 0x1ee465a820f1376 0x214c4338861093e) (w 0x443786650fd6 0xac440087d30cae 0xf7c0a382f68247 0x17c42648923108a)))) (q (q (q (w 0x1fac65a820f10c2 0x20043e986570002 0x1ee409184bd0562 0xe3c51b88148247) (w 0x48c3dc8cb518be 0x200432b87eb0002 0x245427840018562 0x242440a87b9104e)) (q (w 0x600087eb071e 0x802032c1ed00c9 0x3f44c64123865a 0x11c2005c00b0026) (w 0x98452b40138496 0x1f4a0f6c2210496 0x13240fd42b19136 0x1ca17bc657147e))) (q (q (w 0x1ce34e8a170b8a 0x1ce4137804f0d65 0xdb40c6892288e3 0x1fac2f8889b0fa6) (w 0x5bc0478a3c8b8b 0x10043dc886f0a66 0x1fac2f8838f102a 0x263462f85c50772)) (q (w 0x97c1d688c0811f 0x12c434480b90a02 0x8bc3328a3d07c6 0x21bc19b858d0bf6) (w 0x51c20b83ff013a 0xbdc422886707be 0x1f4c4dd82190992 0x214c32b85c5011e))))))))) (q (q (q (q (q (q (q (q (w 0x17c4000879d10c2 0x309405745c58fd6 0x22c420d801905e6 0x1ee444b838506ae) (w 0xe3c27d833f102a 0xd843f585f1147a 0x1714400840110de 0xbce2e288010b6e)) (q (w 0x17c4179808f0561 0x306c3e9408f8fd6 0x8bc52b42b18fd6 0x17161c787ea85e7) (w 0x295c10582470705 0x211410785cb0646 0x5f42c387b9169e 0x17c42d88573102a))) (q (q (w 0x1fac158836d0b8a 0x91e04780e710c2 0x91c04781ed169d 0xf7c0a3809c8563) (w 0x86426482f7108a 0x21843f589bb0be2 0x1f4c12380010f3a 0xbde15883571002)) (q (w 0xac41efc0a30709 0x95c5a742b185ee 0x91c04782f70562 0x23c19e87eb0832) (w 0x91e0048860811f 0x43ce808f104e 0x91c4f5879c8003 0x14cc0c58b1e811f)))) (q (q (q (w 0xdb45a783c9048f 0x209c18b8225058a 0x26ca047c001011e 0x5a409385f70bea) (w 0xc5c44e42b18002 0x23e04787b885ef 0x1584126894311bd 0xc6418580ae8833)) (q (w 0xc7c1b789f68617 0x8d43958b388633 0xf7424087110993 0x192400784bb02f2) (w 0x285459645c5896a 0x139c21184210bee 0x134c30b85ab12e6 0xd4443380ff0a76))) (q (q (w 0x205428a832d0f22 0xac41f885fb13ba 0x22ac2ce859b0a66 0x418f87b90472) (w 0x23c3e985b90ca6 0x1e7400488270d3a 0xd84413442190c2 0x15cc21044238012)) (q (w 0x1a741e584231002 0x40048827063e 0x62210c8610f3a 0x24ec0c9822b02de) (w 0x451785f70112 0x20c1cb80188847 0x143a1cbc001145e 0xe5c0c9819b02e6))))) (q (q (q (q (w 0x28bc1588b4f0846 0x4413831f0f72 0x209c18f86728563 0x21843ce80090002) (w 0x30a449b8356872f 0x40c785130847 0x108c000418f86c2 0x15042658bd28847)) (q (w 0x88c1ac84f90032 0x62c0c08973067e 0x75c21180830112 0x108e00083610f72) (w 0xa8430681ff05f1 0x15cc0c784230bea 0x16e43298001063e 0x209c3dc83970a66))) (q (q (w 0xac440a87271002 0x21bc430879d0012 0x63e04787d30842 0x21843ce80090561) (w 0x8a427782d683ff 0x266c4f389390bde 0x200427d83a7147a 0xad432883970202)) (q (w 0x63c04787d30002 0x8a60ff88150cd6 0xc7c1148a0510dd 0x43ce8009104e) (w 0x1a74202422990c2 0xa3a150c009104e 0xa3e35f894b01d2 0x181432783790d11)))) (q (q (q (w 0x12bc51e81790afa 0x2e9422287550962 0x318c2df80e9159a 0xd52158c6510cd6) (w 0x29e4400825906c2 0x4ec09a804f01fe 0xac404787d310a6 0xb6c150886f0d7e)) (q (w 0x214c11481bf0a66 0x209c3dc808f0fa6 0x63c430879d0012 0x25ca047c1ff102a) (w 0x274400c816b03ea 0x28bc51b8387106a 0xdbc1e440198002 0x63a0ffc1e3031f))) (q (q (w 0x1ee40f18001063e 0x643dc4001811e 0x6000882718c2 0xc3200cc5370799) (w 0xdbc29f408f8582 0x1a1c1d68a0c831f 0x97c5ee42298d12 0xa861d3846c84bf)) (q (w 0xac623a84790b31 0x2d32161c3250585 0x16f452242d78b86 0x276174809c861b) (w 0x13c41cbca170a65 0x7ae0f58000880b 0x2210c69f0001 0x7a400044238d42)))))) (q (q (q (q (q (w 0x7960f2800083d3 0x2236c69b0001 0x123c00044798a1a 0x132e29a8000891f) (w 0x2278c5310001 0x1254000450d8a72 0x125e24b8000892b 0x2289c5630001)) (q (w 0x126c00045318ab6 0x137e26f80008937 0x226cc4d90001 0x159400044db89b6) (w 0x14de2ac80008a6b 0x20f8c1f10001 0x77c000450b8a16 0x7660ec800083bf))) (q (q (w 0x20f9c1f30001 0x159c00045398ae2 0x15062b580008a77 0x22acc56d0001) (w 0x15bc000455b8ad2 0x14462a185108003 0x143a24ec5430939 0x150c273450f8a86)) (q (w 0x13862a184e089cf 0x2122a1c5430d45 0x1a744ee40858142 0xc7632e831c8143) (w 0x462133c65d04cd 0xdcc032411989ba 0xb0e2e582c280cb 0x5c204fc09f01c9)))) (q (q (q (w 0xda42d440e58cb6 0xda61b9842c82e3 0x32a220cc3730831 0x16ec17045638cba) (w 0x3e633180f885c3 0x135203ac65900e9 0x197411444d58cba 0x66633081988453)) (q (w 0x2bc26882cd0c6d 0x11dc23a80c68acb 0x28e05180a688ef 0x212a2b3c4950c71) (w 0x194c158447788ee 0x1b2158c5b10ae6 0x1342036c85b0ca2 0x105c0ba45698a1a))) (q (q (w 0x25c219843508ee 0x1b421b80930132 0xba426c842680db 0x1b4186883c8127) (w 0xac4425847508e6 0x25e1178b2680db 0x1f7204cc36d1465 0x1f2a0bac7890012)) (q (w 0x3ec0798773145e 0x3dc0ba800901ee 0x1be451a87108563 0xbac572874f0e9a) (w 0x279c4bb8267063a 0xe9c51e85091696 0xc360368651065a 0x2f3c19a80270875))))) (q (q (q (q (w 0x16c42b986531246 0x98c0fb80130867 0x4e51788070cd6 0xc32219c1f70865) (w 0x10cc20e87f3148e 0x2a3427480131056 0x7dc4698a4d11d2 0x201c33582630446)) (q (w 0x16541a84013945e 0x127c085864f098e 0x39c009430d8cae 0x5d407980fb0ec6) (w 0x4e07b82b10f1e 0x127c25b857d0401 0x1fcc100c32d0caa 0x201c073882516ea))) (q (q (w 0x3cc07d8763145e 0x4c15880f702ea 0x13e429e80ae8867 0x61403e8191053a) (w 0x293440782d905a6 0x3ec3b1822311a6 0x4c21985e701e6 0x4e15880f702ea)) (q (w 0xb420c2c4e305b1 0x310c106443389c6 0x40c11783490d56 0x2f4027813704de) (w 0x24e40078a9513f6 0xcb432b8b731696 0x1b42df866b03ee 0x2f44bc835a841b)))) (q (q (q (w 0x13c09b813b01fe 0x2bc03e843286b7 0xcd435486c3033a 0x82c12b82530ae6) (w 0x28bc403866b03ee 0x1b43c785bf16e6 0x8343f9835b06ae 0x1e3c2df8a2f100e)) (q (w 0x2dbc5a0420b81ce 0x2f1c2cd81c70bfe 0x8bc12b8573066a 0x19ac0fb820b06ae) (w 0x28bc403820d0fe6 0x1e3c00785bf16e6 0x106a105c06d01ce 0x8343f9820b0ca6))) (q (q (w 0x39c3c78a2f100e 0x4c3e2833d008e 0x5d415887630446 0x4e07980fb01ee) (w 0x1202105c3c7048d 0x14144c0817918c6 0x4da106c06d0b7e 0x1b408581a30332)) (q (w 0x128c22c84448347 0x1b42df84b7179e 0x192c1a3859c848f 0x5c60b88a24867b) (w 0x297a094c2070251 0x279c4898ac50466 0xf1e036897e86b7 0x1cda219c06d0d65))))))) (q (q (q (q (q (q (w 0x1b4360443580da 0x26e036809a886f 0x1b1a21dc06d0d85 0x1b435b445980da) (w 0x11d6036873c88e7 0x1ac223bc06d0e21 0x1b4353448180da 0x10e6036843889f3)) (q (w 0x2bba29ec06d1181 0x1b4588456b80da 0x15be0368b3c8adb 0x27ea2b8c06d1625) (w 0x1b41d1459580da 0x16ae03687208747 0x2f7a2ddc06d1129 0x1b45d745c780da))) (q (q (w 0x173603689fc8b93 0x2b222e7c06d150d 0x1b45c045d380da 0x14e03680528bc3) (w 0x223a0e2c06d0389 0x1b422245ed80da 0x17ce0368aae888b 0x1fa0ccc06d0331)) (q (w 0x1b4183407f80da 0x11c60368470860f 0xa3a2e2c06d0b89 0x2dc2ca406d80da) (w 0x17fe3948434851f 0xca41e7460187ce 0x77c2b2460983e6 0xba2b2c42303e6)))) (q (q (q (w 0x24c29c842f1386 0x51c26c82e90aca 0x7ac59d460d892a 0x184616686328c1f) (w 0x312230ac7570c09 0x28bc0ca819b02de 0x7d401e86d08c2f 0x321c3b3832b0362)) (q (w 0x28bc1be88350c2e 0xe343da8811007b 0x132c34a432b9046 0x159e2e5856686fb) (w 0x277c31a85f70fe9 0x184c05084f10a62 0xc7c21181df015e 0x17dc2fa87f48a63))) (q (q (w 0x18660f583ce8c2f 0x85c17e8303078d 0x15417081c714d6 0x5343da461b8472) (w 0x189624a842e8c47 0x11a43b3822b05b1 0x612313c03d146e 0xa7c05780810c2e)) (q (w 0x6e41c282a70fea 0x1ed20c2c38709ee 0x28bc0c282c10c4e 0x6e414f80af0102) (w 0x13dc1c282a70fea 0x5bc3da4185870e 0x7cc05742c18ece 0x138c31a41f383be))))) (q (q (q (q (w 0x6160c2869489ef 0x1b4404188f71421 0x19fc51b85e70ece 0x28bc01e8a3909f6) (w 0x61443286650f6a 0x13ec44e832a830b 0x614408866b0cfe 0xe5c080432b8636)) (q (w 0xc643da867f09f6 0x20441c688230cd6 0x36c3554397830a 0x193c2c38ac7004e) (w 0xcb42ba85d91236 0x83c65a81008c4f 0x116c28387f903d6 0x19fc1d584fb0c4e))) (q (q (w 0x8cc3da891304ce 0x219439389e7046e 0x16fc1c68823072e 0x19ac19587cf0cae) (w 0x185c27481851022 0x661b080188657 0x61440887b506fe 0xcae19587fd072f)) (q (w 0x30e4420831b12d5 0xc7c1bf46178b7a 0x18b662382d48c53 0x18a4318863908c2) (w 0x110419581851022 0x18b404487b48c7f 0x190622081850656 0x16341d983e10ba5)))) (q (q (q (w 0x88c3b380d10b0e 0x210416c820f0456 0x18d42468461091e 0x18fc2d786290c82) (w 0x113419581851022 0xf4c1b78100889b 0x3140c5808a88c3 0xb1416c8b550062)) (q (w 0x22e18f822506da 0x116c1198c390c4d 0x1c9c489826713ce 0x2192062c7cf0cae) (w 0xecc28380c5029a 0x1e6432b8b4b0cfe 0x7ac0f187fd05b6 0x19ac3da80190a66))) (q (q (w 0x113404581851022 0x22bc23040198656 0x614408866b0032 0x113404587cf063e) (w 0x182429840198656 0xdfa062c31f079e 0x660c288110032 0x16bc30b808b1871)) (q (w 0x2192045c0190bce 0x18c41ed85fb0d12 0x9c406084148317 0x26c002821b07c2) (w 0xfe41f08442800b 0x120c4bb82d7082a 0x10c18c86350f32 0x1d6c302868910ca)))))) (q (q (q (q (q (w 0x69406b8053000a 0x51c42085e9069e 0x9843e782331272 0x179c335831f0316) (w 0xe34411808b069a 0x204419686570032 0xf144324005830a 0x13a430287f50d12)) (q (w 0x1bfc04484390eaa 0xa3414b82d50e02 0x24e411980050702 0x17bc2f482610f9e) (w 0x179c15a831f0316 0xe34411834d0cd6 0x1ed419686570032 0x312002c1851022))) (q (q (w 0x219418f8043057a 0xe344118005074e 0x642f381851022 0x22e31180c4800b) (w 0x1f3c045872710c9 0x179c0c2881105ee 0x20441bf80050032 0x2502002c7fd030a)) (q (w 0xc6c14140198636 0x8941b1825104c2 0x161cb80048117 0xf2c1e681df0ab9) (w 0xe4441140c586da 0x6161c7881081af 0x135a03ac51d00e9 0xcfc0dd813d0a6e)))) (q (q (q (w 0x306c3f3413d87a6 0xa43da418b800a 0x143f380d706da 0x83c17940298f9e) (w 0x15cc32989230b36 0x62c01441a58b62 0x62e0ee87b48053 0x1cc0c241bb86de)) (q (w 0x65a039c0050fce 0xe0c0b5828d0666 0x1ed440883c109f6 0x8641c7818b0cfe) (w 0xc9418a83290f9e 0x19942f882fb09a2 0x266c11b8ba0830b 0x1994328834d0d12))) (q (q (w 0x30f40698738857b 0x14f421a8a970606 0xeb430c83b305e7 0x192c3fc82bd075e) (w 0x8645a483370cfe 0xdb43fe87cf1872 0x17c40c587b506c2 0x61433281bb0f32)) (q (w 0x1f9c014807310ca 0x143f380d7000a 0xa60f480ae800b 0x2584128893310d5) (w 0x1ce1b886530caa 0x163206bc96f0f79 0x1fbc2f8817d0296 0x21942de83dd01ae))))) (q (q (q (q (w 0x52e449882a81af 0x17c43f740d781ae 0x62e3de818592de 0x1ef407b83710ddd) (w 0x257c435418b8316 0x6ee26f84dd0a0a 0x2f2215ec24f11d5 0xa245f3831301e2)) (q (w 0x16bc0358371012a 0x21405740958b62 0x92c5608bc902be 0x16c415e8073012a) (w 0x6ec1b8806b0b5e 0x35c42488650316 0x52c2c489e880e7 0x16bc2d882bd0f7a))) (q (q (w 0x35c424806b06e2 0x291c0c688b6810b 0x21941b880f7030a 0x137c042c0850f7a) (w 0x10c204ac0d71092 0x25404285cb092a 0x2124035807307b2 0x246c025407381ae)) (q (w 0x166434681ab05d6 0xf7431589af12ea 0x2d52042c3f30ae6 0x1fbc0f580958846) (w 0x5f425d85f10a0a 0x4243f740d78b7a 0x39c19f82c5041e 0x24415836d01ae)))) (q (q (q (w 0x35e3de80730f42 0x14140f5842314b9 0x52e25d88d709f6 0x162c32482650ba5) (w 0xb1410787ef0be2 0x39c07580e9067e 0x20ac1b684c10296 0x1ef403987a10012)) (q (w 0x4fc12540d781ae 0xb142e58a5700ba 0x1fbc469822505a6 0x52e41585e70be2) (w 0xb1402e820b0791 0x1ef41b68225062e 0x1cc3d080091056 0x2f44282842282fb))) (q (q (w 0x20ac1b6833f01ce 0x61603987a10012 0x20640c28a3717cd 0x52c0be87ef071e) (w 0xf7442480090f7a 0x5f603987a101ae 0x17ec31b89cf0929 0x244158325034a)) (q (w 0x1ef20c2c0730f42 0x22140c2414b8296 0xdb42e5814b1246 0x1cc3d080091056) (w 0x35c1ee884902fa 0xf4c1dc853281af 0x20ac3de832506da 0x35c03987a10012)))))))) (q (q (q (q (q (q (w 0x1fba06bc86502fa 0x90440c8225071e 0x52e41580d70f7a 0x52c19f893f00b9) (w 0x35e06b83630f7a 0x35c0a5c00910c9 0x64a039c0730f42 0x4b202eca2f00ba)) (q (w 0x137c29c40d78bea 0x2a4a096c49503ca 0x28dc3a9417d8436 0x61651782d90106) (w 0x28bc0b7843f0ea5 0x23c0b4805c8317 0x5cc0c58bfe80bb 0xe24163805c811f))) (q (q (w 0xc7c0c2405d811e 0x13cc583405d80ba 0x17602e846917fe 0x5cc14f855f17fd) (w 0x49c0d885330302 0x2ba047c05d0b6a 0xb6414f845f019e 0x1d4c01b84ed0056)) (q (w 0x2240cb816f02d6 0x20d45ff4127945e 0x7040478007024e 0x20c06b400780ba) (w 0x110422481450ea6 0x17b2003ca2f000e 0x190c2c2814307c6 0x1760bc8b0f0cfe)))) (q (q (q (w 0x174c109832f13fd 0xb941a6408f8d5a 0x23c10182330532 0x10e421a85ed0e02) (w 0x23e0bc805d0bde 0xd3408182330d51 0x124206bcb63195e 0x41c21983c70e26)) (q (w 0xa3c09b41278216 0x234c13c4145826a 0xedc52385050be2 0x108c1e541698cca) (w 0x2daa0c2c367064a 0x7c41e8418b8a3a 0x15841e4418d8846 0xc9413080a7049e))) (q (q (w 0x31420d2c5fb06e6 0xc220d5c51d0316 0x1024137826d192a 0x10dc21985510e0a) (w 0x1e8c2e181ab0b9a 0x13140868349034a 0x4ac1db8bbf0986 0x12e420184bd07fa)) (q (w 0xebc5ab86510a3a 0xae418441a591f2 0x8441c941b184de 0x6c402686ad040a) (w 0x69430286490bb2 0x1c143ad85e116ae 0x26c21984510e2e 0x6ac2e68459086e))))) (q (q (q (q (w 0x4341a283490f0a 0x170c562851d0216 0x1eac1d683af00fe 0xc24598404d873a) (w 0x1c143ad8605066e 0x14c21b809b0b76 0x9c40138398834b 0x694244818b082a)) (q (w 0xd445ab823300a6 0x19343228649094e 0xebc1d6804d098a 0x2b1428e8657073a) (w 0x116a013c07f0b86 0x1534026c41508aa 0xd341758053090e 0x19bc336810f021a))) (q (q (w 0x23e4439863b1232 0x195c2e1807f004e 0x1c4c30a40278a3a 0x191433684c307ee) (w 0x69628e88f90c76 0x154205fc0bf0a99 0x132059c0b3016a 0x29c2d781a51786)) (q (w 0x153411785fb07e2 0x19142618597090e 0x43c48c834d05d6 0x19bc31d866d10e6) (w 0x13628e865711f2 0x14c02b80030485 0x1ae437d8455082a 0x10dc04d80f90bc2)))) (q (q (q (w 0x121c2d7854d009a 0xbac1f88597014e 0x17ec1a684c3045e 0x434322866f0cda) (w 0x23e431d8919021e 0x2d8428e865710e6 0x190c2c98b568007 0x14e1648682809b)) (q (w 0x1474324804d0985 0x14e029835080af 0x29e32683450989 0x8e42dc805700a6) (w 0x85c53586a8816b 0x1812087c2690612 0x2fc2a741a58ba2 0x1e3c1b68786817f))) (q (q (w 0x280407c41ab918e 0x3e605f849f0966 0xc28e86570169 0x2fc2f7840c816b) (w 0x14f20ddc179147a 0x1734242810b094a 0x153c05f854d0ba2 0xe7428e8657147a)) (q (w 0x70600183ad075e 0x80e28e865717dd 0xe744118505134d 0x942dd42058006) (w 0xd442a584a7082a 0x4dc09c83c3098a 0x7042e180550216 0x29c1d787cf0f32)))))) (q (q (q (q (w 0x4de32b851d0006 0x3e2013c0270f45 0xdb409b862b0a0a 0xeb428e865706de) (w 0x3e610282030006 0xf422d83370fcd 0x1f3c40885c3016a 0x13ec28284ff0a0e)) (q (w 0xc1d383ad0382 0x302c1dc40b58406 0x9e428287990216 0x241419281e30a66) (w 0x814201851d016a 0x5a43da40b581f2 0x81407c80b5004e 0x16442cb8052804f))) (q (q (w 0xeb41d78aa100ae 0x1aa2029c51d014e 0xafc0fc8243042e 0x1bf42ec85d10726) (w 0x1cac398870f08ee 0xd44253859707ee 0x1c4c21a4057898a 0x193c02685d507ee)) (q (w 0x141c27f8057097e 0x14c05f80b30316 0x9c1d683a7073a 0x2fbc00180a70cca) (w 0x1eaa013c6570a3a 0x5ac2684047808e 0x204441181ff070e 0x9c072404d8f6a)))) (q (q (w 0xe7402687990216 0x31a001c003074e 0xe28e8003004e 0x9e253810d0989) (w 0x22aa026c4950c5d 0x54c22240538846 0x15e2df866518c6 0x1eaa059c66d1639)) (w 0x2d61db8423079a 0x396001836f03e2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9445732883617782431840),(1,69825498636343),(2,2097236),(3,9371815286988483043454),(4,5704785945),(5,7121204410959806038168),(6,128657491853445),(7,6107602964),(8,13423403111),(9,864777450117832748),(10,128657491853459),(11,128657491853475),(12,9445795929614049452201),(13,77076917031147808721412198),(19,531476438915145747),(20,783714856452989024),(23,13691822217),(26,1613965),(30,990894733969825876),(31,1144045712696524903),(32,14362927207),(33,17114718310),(34,130857454583910),(35,105559626350633),(37,4649079464410648657936),(38,9445804952208547586144),(40,436889297707253777),(41,106114483224672),(43,2576158199205732651627658201939972),(45,240188176051341563911030865924),(46,32644834466742968749727762),(47,34636696854536),(50,7969862727489610219665),(51,905319193217540233),(54,36876074803859624667906073),(55,900803498022609028),(56,900812294115631236),(57,17047036030),(58,55617339782617703767531593),(60,100616925159572),(63,3800466176181677776937),(66,38085517217893206391955529),(67,101167352029347),(69,100616925159526),(70,12214337590),(71,160630559016832697095899348497798984253444),(72,8523358232),(73,70125630574459423805980768),(74,869295894763405408),(75,12953509927),(76,17114341545),(77,222654191878160),(78,1044953324540182630),(79,7674750851107746095244),(80,140202632290479),(81,71939646448133430381445222),(82,130857454321766),(83,4353854987593411125299),(85,225203073663139875),(86,3837305610685724696581),(87,11678236816),(89,4686004480508332490802),(90,869295893890957408),(92,468396903785332753),(95,53332622934033),(98,140750441750624),(99,51682885673030),(100,12886425772),(101,9445602261634322325655),(102,118209782292627),(106,4501537032622733172755),(107,118781315487992128087465988),(108,864783491727204389),(114,7121145858114919784503),(128,990894183341555753),(132,46734143496228),(135,534974393573084163096935488125231522005008),(136,6899870508621260685452),(140,968384431072108646),(142,1062952328209211555),(144,1787975785941057554),(145,531478637602889783),(146,968374536876777616),(147,160630559239894627827267003932194306654212),(148,783718705347731559),(150,9445723868168767873120),(158,42539657073464686059091540331057053792),(159,100067035111527),(161,468428243020881925),(162,29016581061174612226916372),(163,15638012006),(164,7121271971546856669276),(165,139646432976921),(166,9408902433218413961313),(168,110512529809561),(171,29319882611912367979831316),(173,9445804936813304217769),(174,65289115531160426537730184),(177,8523522113),(182,1004350551364132889),(184,140750441865369),(186,864785696656367660),(187,10872856660),(188,876636),(190,468396903785242629),(191,7121285486749087547536),(194,106115154387040),(195,77380660758732454326886425),(198,869295894964674656),(199,106114483167365),(204,31131869181588888373870601),(208,140754602647696),(209,3800421122591070298132),(210,1648378493828644910),(213,101709120864280),(216,752698978318211617057430175752),(219,1148524020133863577),(221,38386973864503723289853982),(222,128106527785063),(226,31435392066224583753220100),(227,3800358068347996520473),(230,118479084213250051027828758),(233,8707732492637753811089),(236,88521357631584),(237,106114751668377),(238,140750441873565),(239,106113677910112),(242,88521223381088),(244,88521223315552),(245,106113677893728),(246,106114214813798),(247,414377899861417989),(248,106113677860960),(249,106114550341728),(250,923333041971241093),(253,292180146544197145004463169561),(254,102265856204840),(255,106114684526745),(256,4021782067969467539476),(262,3579051178810249781268),(276,314473646274745961624665251856),(280,64987179264691596732604564),(291,3431477241064450064388),(292,15906611327),(293,92919941062758),(295,96218610196582),(296,100616656707686),(298,96218475946086),(299,100616522457190),(300,100617059360870),(301,4705974641064885494694999717650500),(302,128106594902118),(303,38387896309796545851760660),(304,15637749862),(307,69826370822199),(316,58337459990928342710452311),(322,688330328327437770552456183826),(323,905332389907341457),(325,7416419875631530279070),(329,32438747471907),(330,905324141758152862),(336,8559861274430962884663),(338,16040943718),(340,122608030015634),(341,531478638207057970),(342,106115154255895),(343,128654404575399),(344,7084256871365286043692),(345,106115154387107),(349,57180779028521),(352,842262201163087956),(353,905329639316308121),(354,106114483298452),(357,31435650392684366317953041),(358,16040452198),(359,729663412841750553),(363,360328107062009881),(366,2251609940123301666887350513639463),(368,3800358072196287201305),(372,118210990497894),(375,572004985391734809),(376,140750441750688),(377,144297005506039696147721904331605575712793),(378,6174384169),(384,2361444474404747755524),(386,140201222783078),(387,314470321581150059905082048537),(389,97318390276254),(390,36876037919385274512982041),(392,866596112242180292797012377630),(393,11879653534),(396,140200685969561),(398,69825297080375),(401,70125113998062017867710609),(403,3173164278886158188548),(410,4501537032622934810643),(411,58830851776553),(412,6789226065828122878088),(414,35667149065308140458106903),(421,34088551759894),(425,62870636617056572025176197),(429,2576106197865068673442598728384516),(430,828762947891486873),(431,1049460773397643367),(436,869295344739098726),(446,140754602877024),(453,436899746758729745),(463,98531808189608669645176854),(464,59380607975460),(465,1783460091014864912),(469,572022027821768727),(473,7248552027),(474,9445881498006969516134),(476,11745435750),(478,486445941273673733),(483,16624427273292065200537604),(490,17114579153),(491,109412279795844),(493,9408902454660233035878),(495,102816552386727),(500,869295343665283174),(501,17181958246),(502,13423386756),(503,129208186880102),(506,179226167279687),(507,179227241021511),(508,179227241136199),(509,129207046316134),(510,14362935495),(511,1071984269093052518),(512,17114341478),(514,140200686084253),(515,4056937535863762914958918949142660),(517,8781618563517892575334),(518,2576128492271936313337056757792784),(519,999917328266346598),(521,129205167038566),(523,140202162593894),(524,58337423097463289532391577),(525,101167352012902),(526,12282306662),(527,128106460422247),(528,141304358510688),(529,17248559200),(534,101167352062054),(537,217706389553168),(538,217710416576588),(539,213858098855952),(540,222658218901580),(541,215507366297616),(542,112710814679172),(543,547231461933678811951114969221),(546,31435207598783846993248260),(547,120407396073604),(549,8781397832704822231062),(552,53332622811168),(555,468421093242339333),(556,220455168622608),(557,4095654622005155168302),(561,574464024742419781414476505113),(563,129208187142246),(565,59379332751380),(566,17249067104),(568,17281079596588255268336518619606491154),(569,224853215133712),(570,224307486343244),(571,216061149134924),(572,121509793472608),(573,50583239729188),(574,12064458881523320717328),(575,4686022498754461663263),(576,220459195646028),(581,1513254010118275088),(583,14027432032),(586,14027399264),(587,114912455172192),(589,14026940512),(590,941364485729419361),(596,14647120165776485146642),(598,4501537032622934736915),(604,572024230804963375),(608,6107603012),(612,7950996749916597936591788721905699),(613,140202699579488),(615,102815948316816),(616,12953460894),(618,7969961783585560551479),(620,119311441666144),(621,119311441272928),(623,119310501748832),(624,119311374549089),(625,11879686302),(627,119310434631777),(632,140202699612256),(634,60480052191273),(635,9445804952206936744094),(636,213862125879372),(641,90719507546152),(645,121510732996704),(646,140202699120736),(647,121510666272865),(648,14832336993),(649,141301808504928),(653,106114751766686),(658,986391133604241540),(661,12913153249393756520478),(662,12913288357932669026334),(663,12913288357382577635358),(665,106114550341789),(666,141301808111712),(668,9445723876418527690848),(669,9445732885817342951520),(670,3911115109377417396240),(671,101166680842373),(672,9445732885817342558304),(673,141304291393633),(676,436899745752399889),(682,968375087236759696),(683,869295894964846749),(684,9445732885816805687392),(685,8191345279406278180960),(686,106114751733918),(688,106114550341785),(689,571991241227755547),(690,8560226105037402456160),(691,9445795925764081000544),(692,1148540513479434336),(693,2474746157534630144524336545021956),(694,1765480877145907216),(695,292172589650920822259486687236),(696,65134747899657533583067453200170876932),(700,108312969625746),(711,824254399589310608),(714,3542063117819367899152),(719,58337460022481032725184665),(720,7121267468501817540761),(721,1148547660305006697),(722,1071965574308085862),(723,140754602934374),(724,1153027619828277401),(725,38083524784860919274651664),(726,1648386740300103743),(730,628940037776913478527738871934),(731,106115154387046),(738,19608222563469745458917546184069554196),(739,118479416344720865891827728),(740,16624611794784794387357705),(742,2361390425161636970512),(743,215420307215227245216076529668),(745,445905846233350148),(749,53332488216599),(754,552159645417589404103428751436),(758,3911115109376611991556),(761,3911115112128210075664),(767,178677753790540),(768,32039855012065095822385156),(770,1648378493627318318),(771,1648386740300103726),(772,140750441554016),(774,9445701350173046521952),(775,1153027619761135712),(776,8707908152265480200294),(780,1153027619291373664),(781,257522660704686531363129729047),(786,8560262138234951237728),(789,463922444504834121),(790,72242025639121463295713420),(850,152284642295812),(852,216056316706820),(854,218255339962372),(855,12483526721),(858,224852409729028),(862,64878568857670),(863,382828510462550021),(869,60755754297986471634763909),(870,20273120517570417980819452971905597444),(875,3252503),(877,3350807),(878,3219739),(879,905318643394617489),(881,3350811),(886,3318049),(889,3252517),(903,3219773),(905,3252551),(909,3350845),(915,572013781484757033),(919,3285319),(922,436896996973273119),(924,982955825293259964260374749202),(930,900808995714924616),(932,774708206148550700),(933,756693807639068712),(937,1144003375592931454),(940,89070912028804),(944,963859390498111574),(945,864780198695960640),(947,89070240825428),(953,729666712316706840),(968,423386199433338905),(985,128657491853468),(995,65893984305373307922112576),(997,102264782463000),(1020,57180846399524),(1048,549504031228649507),(1049,62870636635070970534658181),(1050,14698373277),(1062,828762948428259472),(1082,633895425966095133300089233584),(1083,4353823461296977666073),(1085,468422195707224100),(1090,12348334101),(1094,9445602257235738886297),(1099,94569275629715),(1100,486445940937695273),(1101,59380540481577),(1107,463904850171019305),(1108,117660294774935),(1109,140750441783456),(1123,101715093749800),(1125,837758600931737658),(1129,97318120980524),(1131,47834460618772),(1134,8560158545546373832840),(1135,869295345141883030),(1136,6912770084),(1137,1044941228033253512),(1139,1044936280230928520),(1144,8560118009301034098824),(1145,12550791341),(1147,12550676639),(1150,53332018757652),(1151,9371810715761507786807),(1153,499956736397221924),(1161,69822948237334),(1164,69825297104947),(1165,61030076842052),(1166,35738288791561),(1167,140203706245307),(1168,25993897523213369436422148),(1169,7248601124),(1172,69825498619949),(1174,1153027618821578897),(1176,463901001410486308),(1177,968375087236694169),(1180,531457195314110505),(1183,101167352062115),(1187,100616656593046),(1188,118209782292633),(1189,328785314934104084),(1190,118209849516185),(1191,50583239729172),(1192,47834460659732),(1193,468421095054409748),(1196,6912581668),(1198,59380540809289),(1199,50583374045252),(1200,17047142519),(1202,463906499706937385),(1203,50583374045204),(1207,95119098486937),(1211,391847256133091353),(1216,67626139820052),(1218,53332018872340),(1220,999917328266346633),(1222,106114214822036),(1224,247711724743057416),(1226,391843405828882440),(1229,69826907979838),(1230,7248511027),(1235,50583374045257),(1239,531472590490353686),(1240,67626139820100),(1243,1153052360249286801),(1247,463904850170945558),(1248,8707655931444423991429),(1251,101167352111273),(1253,468421096061042709),(1255,59380138156052),(1256,15772115117),(1257,14832853179),(1258,14905257468874591666192),(1261,1153052362061488304),(1267,69822948237350),(1268,106114214789273),(1270,4095654622005155168305),(1272,828721712044146773),(1275,140200686059696),(1283,3837337145231112699925),(1286,38387305910397901178519568),(1287,10256772556582583205911),(1293,65289410679062857581273236),(1296,995408229403304106),(1299,101167351980185),(1301,4021858629163736662037),(1302,3837107434709732958216),(1303,12550774947),(1304,140750441873577),(1307,12550643859),(1309,118209849516179),(1310,8523710556),(1311,59380607639588),(1313,486445940065509412),(1315,67077457846357),(1316,17114710111),(1319,828721712044187733),(1322,70124486763723117422739619),(1323,1044941227764793508),(1325,869295345208991904),(1326,633902075020948267349203140680),(1328,141300197458016),(1329,4353854987594686193689),(1333,3837170490052855488520),(1337,257510570782376071020819980296),(1342,1076430138118160478),(1343,33549388792942766262992900),(1344,999917878961684551),(1345,382846105198862344),(1348,4686022466316049661978),(1349,70730204146695338711990296),(1350,1053962173263904832),(1351,50583239335955),(1352,382836206641291283),(1355,436871705521192977),(1356,38387305919409498479771664),(1357,468421095389954068),(1358,7895967658206644846657),(1359,56629546901545),(1362,56630553681956),(1364,1053962173263822902),(1366,414377899861549092),(1372,201762665545732),(1373,53332421550100),(1375,1053962173263708200),(1379,38387896044061079367925786),(1381,572022030372134943),(1382,302093036734617024374298140693),(1384,3505034512886631948292),(1391,4686004451915929427988),(1392,21103969179243074555277377280701726750),(1393,797194311400996900),(1397,490942942623146004),(1400,828752497564360772),(1405,436900847009046560),(1406,3837251552646923583513),(1407,328789163828871193),(1410,468400752277372933),(1415,59380607557667),(1418,12349530135),(1419,572022030372397118),(1421,51682885672982),(1422,4501537039771236974642),(1427,12953510054),(1429,4353697344013394501654),(1435,486445940535369796),(1436,807172572763133262769930436646),(1437,140750441865376),(1439,3837170491702391414819),(1444,57181181681705),(1445,531457195313979417),(1449,436879402505281544),(1453,59380809400388),(1454,69825297129527),(1457,216057726263300),(1458,4685968438514153873433),(1461,53332622581777),(1462,38387305919409498479984711),(1464,2393537275542229060697059556999172),(1465,468421093242380293),(1475,531476438915391558),(1485,59380607975492),(1486,32040113316027771239383056),(1487,8560226109437932511365),(1489,14499672296930857369604),(1490,1769961385082691605),(1498,4381532824272802590414346522083366),(1499,292170473846228521325665894420),(1509,57181517226025),(1512,59379802611732),(1516,92919806705748),(1520,314473646569893875051563532364),(1524,9445777915215808602288),(1526,101167351898259),(1530,4501537032623069241394),(1533,46734747705364),(1535,1144042962843959422),(1536,9371846778646071795783),(1537,129205167038618),(1542,628911625031406149845175746576),(1549,6912581673),(1551,10256777044239291965461),(1552,14832099436),(1559,54429986775078),(1563,842265499294597160),(1564,11275149396),(1565,184665178586136593),(1566,436871705521209361),(1573,4353679326865300561939),(1577,531454995149824019),(1578,69826908110910),(1580,14429905049),(1581,864784048261840960),(1585,8187977805),(1586,12282175638),(1587,572010484829167638),(1592,900814489178906668),(1594,64683877601354501627150358),(1596,6899798442230055862412),(1597,36876591429803774273183794),(1601,33551602663468979917799451),(1607,572010485097603104),(1609,12482936897),(1611,842274297670336615),(1612,12282175635),(1613,59379332751396),(1626,106113879220377),(1627,140200686059680),(1628,19608181959034339802322495421376831510),(1632,57181181943876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2285773 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3943d5812b0121 0x3e626f8a1a81cb 0x17a431a85fb0451 0x1543d784950bde) (w 0x1e8c0df8139009e 0x108c18f80c5079e 0x42c3d586650bce 0x120429184c4818b)) (q (w 0x161c3fc86490aea 0x4de1818594821b 0x7ec1d68aff1972 0xc32b8977061a) (w 0x1e143c885290216 0x240c5b2415381ca 0x4dc1384169875a 0x54c0b485c90272))) (q (q (w 0x14a4332810b0006 0x4de07287850f22 0xf2a0a9c5650ab1 0x1eac1b6831714c2) (w 0x4d40df80b482d3 0x162a05ac7ab0216 0x3a44c685d3041e 0x2d407384b101d6)) (q (w 0x5a43d285f1147a 0x1994631800306da 0x1e4429180090f56 0x2d607287850f6a) (w 0x1ed40048219026d 0x1e8c2df80e50f0a 0x3a45db4135816a 0x1c5c356810d0662)))) (q (q (q (w 0x28f458783930e2a 0x2dcc09a87a5018a 0x2405a87a30b7e 0x244c00186570f6a) (w 0x2d607287850216 0x2ae2062c42305e1 0xbec3028b05167e 0x18642e180b30f12)) (q (w 0x6ac05383491156 0x1a2c3438b1b0c56 0x14543c884b9004e 0x7741b784e50a82) (w 0x7ac1db84bd0cae 0x108c002849f0cca 0x14542a040278006 0xdbc1e640b38f22))) (q (q (w 0x13940598792821b 0x9c0868841097a 0x9e001842303d6 0x193c2c981470089) (w 0x1a2c34380a70bf6 0x199432b80c707e2 0x156428a8005093e 0x108c0f58027092a)) (q (w 0x125427240278006 0x272053c5590a82 0x10641e440b38496 0x562063c36b0b42) (w 0x15841b580650b1e 0x46c2ae83c880cb 0x9342b0836b128e 0xd52063c0c7026b))))) (q (q (q (q (w 0x4de063836b04ea 0xdac46f856102a9 0x57646f815c82ab 0x6320b4c1b70ea5) (w 0x217c0db886500ea 0x9f41b4836b1266 0x1d642080c704ee 0x1d20aec36b02b9)) (q (w 0x167c47840758b96 0x62e063836b040e 0x24b4289828709c1 0x157405780411066) (w 0x554032811b023e 0xda401d80370066 0x1d446e8561018e 0x55407787b48067))) (q (q (w 0x62c0198767022e 0x13840c2403380ea 0x632032c1350586 0x4d41b5835d0aba) (w 0x3be55287ae80eb 0x210a0aac2f90ac1 0x319c60041859536 0x57c0738185135e)) (q (w 0x6dc0b8862102aa 0x16bc1b48653041e 0xdac1ae855d0512 0x1940ae80ff026a) (w 0x31c104803300ea 0xd742ae82890b96 0x3ba0aac13506d6 0xda4063820f0586)))) (q (q (q (w 0x57c0f18033026a 0x5a2077c06506d6 0x3bc01b876118ce 0x3fc08b807502aa) (w 0xcc063806502ba 0xce1b581351266 0xdac09b81410791 0xce063803304f6)) (q (w 0x1edc0198a9d1049 0x16cc04240339292 0x1ac26f8624806f 0x1ae1b28a2680cb) (w 0x15d435c814300b1 0x1d628f8b9d086e 0x192063c499173d 0x126404f40658b96))) (q (q (w 0x36c08584a8813f 0x2fc23f85cc81b7 0x14643378c8f0972 0xcc25e801a81df) (w 0x289c0198655006e 0x58c0ba83650fde 0x1e9200dc7e10fba 0x39c4a840378026)) (q (w 0x11b41f54135867e 0x2443f78aa5026f 0x4d410787e10012 0x1f841b28c590fd2) (w 0x83c2828aac826b 0x39c63888fc8283 0x1efc09a8141067e 0xd943ee87e10036)))))) (q (q (q (q (q (w 0xdc19f401b82ea 0x140a01bc17506ca 0x4d60ba80371932 0xfc41ea84df0851) (w 0x131c17f851500ea 0x9ac136802d1636 0x195424f887b0172 0x8bc116857901fe)) (q (w 0xd5c04383590fd2 0x2442df87ef18b2 0x83c09a8263112e 0xd943ee8009006e) (w 0x1f9c00d840302ea 0xb612e80b28037 0xde12b81470139 0x1e9203ac46d0769))) (q (q (w 0x108c2b340b3880a 0x259c63185c4826b 0x1f6c080866b09f6 0x194c2dc8c970a66) (w 0x24fc12b82530f7e 0x3dc07d87890e92 0xcfc07383570f4a 0x31d20a0c7e70036)) (q (w 0x47e3f380ff023e 0x2ba0aac1df09a1 0x32c1e5415d8366 0x5045f6833e8197) (w 0xf340aa83ca8283 0x5a600d81558846 0x9cc12685570f49 0x50400d87bf06ae)))) (q (q (q (w 0x167423e83f482e3 0x9ac05c82db0ae6 0x16e41ab822f0252 0x6c1db817104c6) (w 0x12f42018141041e 0x51c06341298ca6 0xd5c1ac8259024a 0x21c3a4812905d2)) (q (w 0x32a043c1411476 0x14743f780c78d3a 0x5a43f3801b1636 0x2c9c07f80870fd2) (w 0x2bf2043c3590036 0x2a9412840cb8b86 0x83c3f380cb0f7e 0x8bc0a080870fc2))) (q (q (w 0x47c3c4408786ae 0xd62043c359010e 0x1fbc063cb27018e 0x21e0b4801b010e) (w 0x6e04383610035 0x259a043c50915d5 0x1f841fa849502ae 0x87a065c01b0fb2)) (q (w 0xf745528415003e 0x166c2cc823d0196 0x18c431c85fb0906 0x1efc19286f30e26) (w 0x1f6432b812b02ea 0x4f200fc5730036 0x23f43f4820f06da 0x31c40088187154a))))) (q (q (q (q (w 0x1a7400f85cb0fc2 0x5d43df83250b46 0x7e00d87d90256 0xc9400f826107b5) (w 0x10d409581750bce 0x7e3f787bf010e 0x2ce09580b302e9 0x13d454b84cb0b4d)) (q (w 0x804303853d0fd2 0x2cc3ed8b4b1272 0x1fbc34e84390eb6 0x7c043812b02ea) (w 0x7e00d87d90cae 0x12ec2e2860d18e1 0x16fc00d87d90cae 0x4ac0ba84230fd2))) (q (q (w 0x125426c85388167 0x1e940f5824718e2 0x5d421180b309f6 0x1fa42df84570256) (w 0xcbc2b6856e8167 0x115c32b820d152e 0x68c1cf40cb8b7e 0x32c05989510216)) (q (w 0x10d438984770cae 0x6c3ec801f010e 0x171c11d89e68197 0x16c2f681c90726) (w 0x261428283e50946 0x1c6423b800911fa 0x1f6400f86650872 0x7e04380cb0036)))) (q (q (q (w 0xdb43d281eb07a5 0x1efc469801f0846 0x4ac0ba80090196 0x12da00fc5e9001e) (w 0x193419783310242 0x14b458d87e880b7 0x195c1a7839b06fa 0x32e3f7801b0fb2)) (q (w 0xfac3f4857317e9 0x6c3ec865706fa 0x21c21a805b08da 0x6c3ec87ef001e) (w 0x47c33b8980823f 0x1efc021840a823f 0x1f641178233047a 0x1f8435682850036))) (q (q (w 0x193425187e90dae 0x259c21a83dd07ca 0x3c04388fd130a 0x7c00d87d90cae) (w 0x47e08f85050fde 0x234c63888fd0319 0x2443ee878906e6 0xa12090c11f003e)) (q (w 0xc4c2822f0946 0x234c09081350586 0x16c36b87890bce 0x21c04887dd086a) (w 0x6c3ec8657001e 0x23a02dc11f003e 0x261423f84a306b6 0x115c00786650a0a))))))) (q (q (q (q (q (q (w 0x6c3ec86570b7e 0x259c1fa8a9e8243 0x14e428a84fb17c2 0x100c24a84df0002) (w 0x49621a87130cae 0x31c45fd84a30889 0x108c0f881250fc2 0x1efc2df84570242)) (q (w 0x21c04887dd00b6 0x1f6408f8665001e 0x7e00f87890036 0x7a02dc3310959) (w 0x9c059401f8bd2 0x7ac08084050fde 0x142427d878902ea 0x1efc5e887a50a0a))) (q (q (w 0x9e00f801b0fb2 0x21e0f284230219 0x2ce096846b0fc1 0x4ac04380910fb9) (w 0x2f4428287a5004e 0x11b4059410d803e 0x1e94013810d0fde 0x7c5e884fb0a0a)) (q (w 0x7cc1b68cb6804f 0x2ce26580270142 0x13ec2a081e50f49 0x2cc0ba84db17a2) (w 0x2ce236801f0996 0x235c3d2812d18e1 0x7c0ba8bd109f6 0x43605987e908da)))) (q (q (q (w 0x434192846d1119 0x5b4053411f804e 0x47c3c4896709f6 0x1fa4236801b0fb2) (w 0x1454531411f8166 0x7cc0f880a10f12 0x1fa424f810d023e 0x6c3ec86570166)) (q (w 0x3140f587a48167 0x58c3ee4027804e 0x273c05987ef004e 0xcbc180401f803e) (w 0x9e00d87d9065a 0xc7411e85190bd9 0x28dc3ed89e70542 0x3ac51e85ef0bd2))) (q (q (w 0x1f842e582310f12 0x199400187e908f6 0x108c34e85050fde 0x7c073801b0fb2) (w 0x140c0ee80d10f4a 0x39c3d2833f041e 0x2ce1b68263003e 0xcfc2818a370191)) (q (w 0xdc413180e70f4a 0x2ce00f80b302ea 0x193c076832f0d49 0x942be867900b6) (w 0x8e418240c5895e 0x17b40698351045e 0x19fc58786470cd2 0x941f18c71018a))))) (q (q (q (q (w 0x195c0bc85bf003e 0x2443f7801b0fb2 0x43605987bf0012 0x19242518143011d) (w 0xe3408684c10966 0x1efc32b87dd0b7e 0x43600d87d90166 0xcc4069846d0195)) (q (w 0x6c3ec87ef003e 0x8c23b85ed0e9a 0x19f42c68b5b161e 0x1414284801f0962) (w 0x1112065c5bf0a02 0x16140a1867700b6 0x24406540d38ae6 0x1efc3ee8009021a))) (q (q (w 0x142406940cb8166 0x1efc2dc801f0962 0x6c3ec86570166 0x4361988c4a81a7) (w 0x7600e802304d9 0x6a4176866b0761 0x267445383510c9e 0xedc2578583147a)) (q (w 0x13d42b980d30196 0x7410986ad0e3e 0x1efc11c85b9021a 0x1f6432b801f0166) (w 0x330422240d38036 0x11dc5b182aa823f 0x240c2f483090e0e 0x34c49889230172)))) (q (q (q (w 0x13d408f84af07c6 0x16e4086801d0ae6 0x1efc00f86570472 0xedc00d87d90166) (w 0x9c02b40d38196 0x9ac17d83db0fde 0x272c06583b7021a 0x16fc00d87d90cae)) (q (w 0x7c01280b30f7e 0x34c63881470bce 0x1fbc20b87e880af 0xd0c1a38689135e) (w 0x19a40d283f70c9e 0x1ad42f687570e62 0x8cc06986570d5a 0x1efc00d87d9046e))) (q (q (w 0x32dc3f740d38166 0x1e94332836f03c6 0x34c074805b0f12 0x32c2f4857d00ae) (w 0x6c3ec86571396 0x9405987bf0b7e 0x31c41ee83e3003e 0x16fc00f84b10742)) (q (w 0x71202bc0b30f7e 0x21c3c480eb01d2 0x12cc28485050f4a 0x7c4e580570982) (w 0x2cc3df85bf0196 0x1924251811e80af 0x3a465a878881a7 0x142422280eb8f4a)))))) (q (q (q (q (q (w 0x16fc06580d30966 0x8c10780b30f7e 0x10d2090c01f00ae 0x193a092c6670cd2) (w 0x3ac3568125004e 0x48425783e30b02 0x15c10780230426 0x2cc3df801f0cae)) (q (w 0x32c1db801b0fb2 0x19fc2f784748037 0x8409d401f82f2 0x6ba013c3e7004a) (w 0x15e08385630a42 0x1f9a059c5d71639 0x172c318401b8036 0x2e409340cb91a6))) (q (q (w 0x2d8c176821306a2 0xfd439580d70d52 0x8e427a8a9f18a6 0x15a06bc5bf0cae) (w 0xa202bc1c3075e 0x12842f6402983b2 0x12ca075c4b30946 0x13ac2a8412189fa)) (q (w 0x2cc23b41258aa6 0x1be212806e8253 0xf64049c1470125 0x4b624a858d1246) (w 0x17ca049c4950125 0xecc02e41358596 0x103202ec505151e 0x6a09ec0bf0972)))) (q (q (q (w 0x14242e94141863e 0x34c259415781d2 0x5a62e083dd16e6 0x15ec11a872f1671) (w 0x45608a89210db2 0x7c28c84b90375 0x10ea0b8c6510a0a 0x3b20bac4b9017e)) (q (w 0x3b64b3895f004a 0x6160f8842107a1 0x61e21e84470a1d 0x217a0c5c6611769) (w 0x15820d1c79b0012 0x6961b783c911e6 0x6ae0858ba50399 0x318a0d7c6530d79))) (q (q (w 0x3120d9c3e31362 0x51c1ff40c58cae 0x11b42658696836f 0x7064db801a8377) (w 0x1020e2c3f3035d 0x15920e6c43109b2 0x1e3a0eec495028e 0x2c1419341df8122)) (q (w 0x14940bd4201838e 0x11cc00e8a9682f7 0x80e39587310d52 0x2b8a102c09b13a9) (w 0x81e65a81ff041e 0x552104c3110aa1 0x25400d420b86de 0x7c60f8836f012b))))) (q (q (q (q (w 0x1ef2106c39511fd 0x8a61068207840e 0x229c11c89e70b72 0x31ec5c3422d865a) (w 0x1a5c4128515093e 0x6ee2fd846d0376 0xcb44b2866b045a 0x612118c65709ea)) (q (w 0x10841b786970ad2 0x13d42fd822d0462 0x1e1408587b6830b 0x143428d8619045b) (w 0x8c621086970996 0x6ee2fd86570376 0x8343de81eb00a5 0xcb41c7801b0376))) (q (q (w 0x259427a81850cd6 0x229c11c835113ce 0x6a029c657065a 0x17ec4118231071e) (w 0x8e4196835112ca 0x8e44f384f510ca 0x8a20c2c0530cae 0x108400241bb93ce)) (q (w 0x14c0c281bb1046 0x8e445389650b72 0x2dac5394053865a 0x1a740234185809e) (w 0x6c20ddc05312ca 0x1c2439f848b00aa 0x11440c2809b086e 0x6c611c83a50aa2)))) (q (q (q (w 0x9bc1368709021d 0x724098809b0876 0x1a5c28a81b10137 0x13d42fd8c530376) (w 0xe941a8893912ca 0x8e4029832d114e 0x9ba087c6570b72 0x2de2e680b7017a)) (q (w 0x1a7434b851516d5 0x283c059804a817b 0x2f41d186d70f32 0x279c27a85fb04de) (w 0x43c3c7805306a2 0x24e419688a7074a 0x16e411c89650cae 0x174405d804a8167))) (q (q (w 0x1e642828a470aa6 0x195c4f389390cd6 0x13d408780b70166 0x229c1d2893912ca) (w 0x16e411c8053065a 0x16e404d40b38cae 0x36c094409b8472 0x1d3c3a685070a0a)) (q (w 0x42c1048553024a 0x13c0608a72816f 0x151433f85d10096 0x19ac04d81b1016e) (w 0x13d405987a118a6 0xd444f3893912ca 0x14c19688a7074a 0x12e32b85b90472)))))))) (q (q (q (q (q (q (q (w 0x16e411c89e7040d 0xcb4453820d0096 0x1d3c29780be8137 0x283c36c86d708b2) (w 0x2ce4b38abb096a 0x14e0298965008d 0xe3c05bc3190035 0x12e025809b00a6)) (q (w 0x14e3f980330f89 0x6a04dc2d10035 0x47400d40bb853e 0x265402486a8817b) (w 0xcc41fb81ab0e56 0x42c0fd89af065e 0x36e07489908183 0xbf4356805f0865))) (q (q (w 0x29ac10b89bf0606 0x154170861b038e 0x6b41d8405f8472 0x16741fa87910d0a) (w 0x1cac004864b065a 0x11c2087c2ed0e3a 0xd4408383c70606 0x85c35482ed021e)) (q (w 0x41e108823918a6 0xd2c2ce810b07e9 0x1aa43958107185e 0x8e462982170422) (w 0xd445b1810e820f 0x240c0248127137e 0x17c083826d0172 0x8e42dc8c5309ea)))) (q (q (q (w 0x240c184405f8cae 0x8d42cd80b904d6 0x16e423b85ed0e0e 0x281c47e41078ca6) (w 0x221447e410f8a0a 0xe3c14d411d821e 0x3fc540833c824b 0x6a094c8a7137e)) (q (w 0xc6c00d4131844a 0x6ee115801a8363 0x6a0fdc2230035 0x17dc00d4207844e) (w 0x8362fa801a8413 0x6a108c2d90035 0x20400d421785a6 0x226044801a8103))) (q (q (w 0x6a111c2d50035 0xa8c00d4225862e 0x20e041801a844f 0x6a114c2b50bf1) (w 0xc3c00d422b854e 0x906190801a8477 0x6a121c29d0035 0x1f400d407b80f6)) (q (w 0x91e473801a80fb 0x6a125c4cf0035 0x23cc00d424d91c6 0x95e4e8801a84a7) (w 0x6a12ec4e30035 0x1f1c00d42659442 0x74e0e9801a84e7 0xaba13ac8ab0035))))) (q (q (q (q (w 0x28bc00d4277856a 0x9f62da801a84f7 0x6a144c9c10035 0x1b7c00d428f858a) (w 0x5460a8801a8533 0x6a0fac1f50035 0x300c00d429d92de 0x446088801a853f)) (q (w 0x32203cc0790035 0x53400d40c9856a 0xa8e21f801a829b 0x6a153c4130035) (w 0x63c00d42ab8616 0xabe29f801a831f 0x6a045c08b0035 0x6400d42b58c5a))) (q (q (w 0xae627b801a8033 0x6a01ec03d0035 0x69400d4007800e 0x6e118801a834b) (w 0x1eaa118c38d0f55 0xad405140138026 0xb3c3b940a38446 0xaf600a800d056b)) (q (w 0x1e2a056c3e50159 0xb0e3f987fd0012 0xb1604782390219 0xb1e19685db1655) (w 0xb262df83dd0889 0xaf2167c5b10115 0x1cc3eb42bd802e 0x1e4c004884085a3)))) (q (q (q (w 0x8f411a87c085a7 0xb562d483cc847b 0x9d2082c105073d 0xb66004882b00be) (w 0x11e428583fb17fd 0x21240608a5d10d6 0x20ac21181eb05b2 0xfe454140c18012)) (q (w 0x1f5c02a86a90e56 0x29ac13a42e180e6 0x4e406d810b05c2 0xb6406085c300aa) (w 0x183c0f58961100a 0x20ac21186bf0f7a 0x1cc3eb88650012 0x17602e886485b3))) (q (q (w 0xb6403987d70b7e 0x8e40be42e18be2 0x28a06bc5bf01ae 0x1ef40a080070112) (w 0x21945ff80091056 0x35c0a382e907f6 0xb8403987d71092 0x2192051c86b0682)) (q (w 0x145c2df80a300da 0x13fc1d9854f0bce 0xb6403987d70cd2 0x28ec3a940a389d2) (w 0xd8419f81fb0376 0x24007882b01ce 0x153c28b886b10ca 0xb64051880509fe)))))) (q (q (q (q (q (w 0x84c09a40a385c2 0x4d628285bf02d2 0x14142a98a8f0bda 0x1f5c05188650d7e) (w 0x5e2051c2d900e6 0x5f643282d90a0a 0x19fc32284b310c9 0x141c2a98453089e)) (q (w 0x28e0be80a305b2 0x14245b980db0889 0x3041ee816900aa 0x183c4b0880510ca) (w 0x52c41584230b7e 0x3063de80730fae 0x7c35a82931819 0x2dcc5478c6302f2))) (q (q (w 0x206433588650a0a 0x17206dc82b000e 0x1762df80db0be2 0x2e9413882df0875) (w 0x4cc566858304da 0x2064432800f0982 0x19a41d985f1000e 0x20ac3de85bf00ba)) (q (w 0x28c0e181c90396 0x5041e440078182 0x25845a4836100bb 0x6fc2df80070c7a) (w 0x28c06081cb1056 0x2e8c383400785a2 0x9ac0248309024e 0x195c481826d0172)))) (q (q (q (w 0x662024c5b90472 0x42c26289bf035a 0x193462982690402 0x8e4325859d065e) (w 0xfd40858c3c8147 0x9bc1718203040a 0xcbc2ce80a316a6 0x28e11c8c530c96)) (q (w 0x16ac0df85150309 0x6a417683cf0d2e 0xedc05188a706a2 0x1c34e85fb0472) (w 0x12c2dc84f50282 0x2c424e40a38cae 0xb8c102863713b6 0x1540e381bd16a6))) (q (q (w 0x17ec11c82630806 0x154051804880ab 0x1c34e83b709ea 0x12600384010282) (w 0x17b202ac0890335 0x94c05740a381de 0x26460d87a28183 0x6c58d87b68133)) (q (w 0x28430985150996 0xf3c1b081f30f4e 0x26405b814102aa 0x17c024401b8842) (w 0x1e8c3d387850093 0x6c1b6836106de 0x12400d40998f7a 0x1bc26940498f7a))))) (q (q (q (q (w 0xa0c06f841f0186 0xa2409f87590502 0x1edc2f382170422 0x2c073896717a2) (w 0x14141128131051e 0x6c1a0812b0132 0x2e02487a30f7a 0x17c4024c5b113e1)) (q (w 0x1ef400d85050016 0x31c3d3400b8132 0x2e3de800b0132 0x1ef465b81db13ed) (w 0x2e00587850132 0x1e9c39381a50f51 0x1e8c0fd87591932 0x63c005828f067e))) (q (q (w 0xcd41f280a28037 0x158404a8505023a 0x2f410b87a90486 0x3c43ac81f703f6) (w 0x17bc0c781410036 0x16c42b985f10bd2 0x19941db86530256 0x2b1a00dc5e70016)) (q (w 0x11fc3d4832d02ca 0x5541c387a70a0a 0x34406f80e106b2 0x844146803101fa) (w 0x3c0a08665042e 0x344083406f81ce 0x6ec05687a301fa 0x1b84037820f0262)))) (q (q (q (w 0xedc073800f0902 0x194c00585b10ae6 0x6fc647406f8f0a 0x34408381550792) (w 0x6ec0fd8b730eb2 0xa3c19f87a3041e 0x17a42f7814100de 0xedc2d885730be2)) (q (w 0x6c3c285e70016 0x199452381548037 0x11d200dc01b0016 0x1404037c3930e36) (w 0x35a04aca3d0a12 0x1c6c00f84c107ba 0x2d4332867d0726 0x1c9c27a85fd012a))) (q (q (w 0x1e141b687a300be 0x6c1b087a706de 0x2f2005c3b70016 0xabc07887590362) (w 0x6e0988371067e 0x9ec1578a2702f5 0x17e1b283871932 0x6a04ac1510f45)) (q (w 0x314007401b8bce 0x50c02d808f023e 0x19f433c86530ae6 0x17c3d3408f8b72) (w 0x6c3d18231011e 0x243c283910d5e 0x1ef200dc00b0f56 0x194c094839d0d32))))))) (q (q (q (q (q (q (w 0x23e27a85fb0b72 0x14542658b5d0f79 0x26404780948133 0x136c62c87a70722) (w 0x2c3d580090f0a 0x23c4ae87ae811f 0x17c357408f8036 0x1eac00487850722)) (q (w 0x9ec3ac40958016 0x248c107833f01e2 0x6c1c687a9055e 0x1eac1c880090f0a) (w 0x53c21440998016 0x13ec23684950a72 0x1e1426f801b0cfe 0x28600587ab0012))) (q (q (w 0x19ec4c0810d0bd9 0xf8c05086690cce 0xef458787af07b2 0x194c2b9895d0b0a) (w 0x1e8c11c85b90036 0x1ef4020809906e2 0x1edc04a87a701ca 0x1eac0048785011e)) (q (w 0xb143d140418016 0x942d889f106e2 0x19143348bd10966 0x1abc02f87a7148e) (w 0x10428283910462 0x1eac00487850ca6 0xce2005c01b0016 0x6c42b3401b86ca)))) (q (q (q (w 0x10628b8afa804b 0x74402c807f0225 0x241df891d033e 0x1b5435d8331137e) (w 0x9bc4538b630dce 0x16611c85b9160a 0x68427881c10f65 0xa9c021846d0b4e)) (q (w 0x1abc021891e80bf 0x1eac00581630f7a 0x51c01d83ec80ff 0x204319846f0422) (w 0xee10482410926 0xe140dc80bb015d 0x1ecc01d8699070e 0xa9c02f851100fe))) (q (q (w 0x1ef402183910d5e 0xee00587ab02c6 0x17e3c281690f5d 0x1e1203fc00b0801) (w 0xf740b4811d06de 0x112040c5050b7e 0x1edc2b082e9059a 0x14141b782790792)) (q (w 0x23e0a0800b028e 0x1ad42a98c8f0269 0x4045b98a8f037e 0x6cc28885bf0f0a) (w 0xddc047850502f2 0x11fc0b8871b0726 0x1fc3de86650ca2 0x2043d78505076e))))) (q (q (q (q (w 0x16fc28282bb0076 0x199409b87bc80ff 0x77402f40818016 0x5040aa83cf06de) (w 0x108c2df800b0576 0x1e1202fc03b00fe 0xf3c1b781bf00da 0x108c2df808102aa)) (q (w 0x20610c810880db 0x1b43d781dd079d 0x372036c4230016 0x174c0b3860d045a) (w 0x1ebc258836f0f4e 0x55459d80210dc2 0x9c42408c9b0b1a 0x6741c7864b0c92))) (q (q (w 0x86419b85f103e6 0x50418a84d11692 0x16fc005806d05f6 0x17c28085090846) (w 0x16da010c03b00fe 0x17e01087a30016 0x1e8c036c36d02a9 0x30c0bf407f8042)) (q (w 0x4c412383b90422 0xc9400582610be2 0x843d1836d0bce 0xbac2e88306811f) (w 0x1ea44f38267063a 0x2c03f8a47011e 0x1fe02f87a70cca 0x291c04782a10f51)))) (q (q (q (w 0x199401087a304c2 0x634005805f0f4e 0xc9403f878506e6 0x1ef2010c0210f46) (w 0xec00580210802 0x179c10b400b8f6a 0xee1db88c68043 0x26a02fc0070f41)) (q (w 0x31e412e80af0176 0x28dc3a980830376 0x2c158829904f6 0x1e841c68819076e) (w 0x2ffa03fc8650012 0x9f423c850b04ae 0x1e841db82b103ca 0x1fa047c00b0012))) (q (q (w 0x7fc3d0407f8722 0x25600580070282 0x20aa04cc1eb0015 0x21c02f4095812a) (w 0x2264321882b148e 0x1f5c04a85bf0be2 0x2c03f886500e6 0xdbc08e81f080bf)) (q (w 0xf7404080070f42 0x17c42485bf10ca 0x34a003c0730fae 0x141408784b30436) (w 0x20641c8808e80ff 0x1fc003882b071a 0x16fc02f884907ba 0x1e43280730fae)))))) (q (q (q (q (q (w 0x1c0202fc1e50015 0x125403a40738872 0x20607b800a80eb 0x1e1c043c0090f9d) (w 0xe3c20287c2811f 0xa8c02a40958016 0x14cc61b8abf0e96 0x8ac1c38835146e)) (q (w 0x2c1c280bb044e 0x26e2f3814c80ab 0x19ac04d8a470f9d 0x1f0c04787c50016) (w 0x23c3e2809500aa 0x21e04387c480ab 0x1b8c00f408f86c2 0xe9c5638b1702ca))) (q (q (w 0x1f0a04ac665065a 0x85c14680950496 0x179c2f881d30282 0x1f3c2828a47151e) (w 0x15c33286510016 0xcec04787c106ea 0x1563c38055000e 0x11dc0b285d9158d)) (q (w 0xcb4295874d0dba 0x2561038110811f 0x2a023c0470f89 0xf5c03240298052) (w 0x3400a82bd157e 0x17ac2c3400d802e 0xf942b540158aea 0x9640ae401787c6)))) (q (q (q (w 0x2a032c35706b2 0x7a4005409b83b2 0x226c4ae87c88143 0x2b61d384d48147) (w 0x2ba05ac1e30015 0x27205bc25d0c22 0x142c005409d87be 0x2a062c5590187)) (q (w 0xd840aa40c7906a 0x34e1b782d481a3 0x182206dc19b0015 0x15b434440e58846) (w 0x3be23b830313da 0x1a078c4cb000d 0x125403a863314fa 0x3de236800680eb))) (q (q (w 0x142c23c82570579 0x244095800b007a 0x324c002846d000e 0xedc34080050a86) (w 0x5ac0fa40918722 0x274c1c387670a1e 0x204413d803d146e 0x1c236800b071a)) (q (w 0x2a01ec0050122 0xe4401e4091853a 0x10e0218006807b 0x2a07dc0fb0015) (w 0x123c5f440fd946e 0x240c1d48688820f 0x1a087c6710ca2 0x2924003411189e2))))) (q (q (q (q (w 0x49e1738a7e8227 0xf2099c03d1045 0x1284090403d82c6 0x4d628481b28243) (w 0xef209bc42302a5 0x197c042414b8ae6 0x4960928296810b 0x1d2094c6610251)) (q (w 0x198c0d54075828e 0x53e23f8174829b 0x1a0a9c69d000d 0x184c00341558c16) (w 0x58e210800682bb 0x1a0b8c50d000d 0x1a4c00341758d2e 0x5f634a800682f7))) (q (q (w 0xfa003c699000d 0x1a042a1403f8d02 0x5be0b7800a830b 0x2a0c0c1810015) (w 0x624005416b82d6 0x60e0c1800a8313 0x2a0b9c1730015 0x3cc00540898112)) (q (w 0x6360f0800a81e7 0x2a0c7c1e70015 0x20c00540f581ea 0x6460c8800a8107) (w 0x2a03ec07d0015 0x754005419983ae 0x67623c800a8337 0x2a0cac1950015)))) (q (q (q (w 0x64c0054197832e 0x64e0ae80ae8017 0x67e2fd81c50085 0xae20d0c15d02f5) (w 0xc4c0ad41a5841a 0x172c083828682b7 0x41c0e641a98626 0x2bc18981a900d2)) (q (w 0x312034c5cb092a 0x26c05740c58142 0xba443b8824820f 0x4bc20841a987e2) (w 0x3ec0798762825f 0x28424b80ce8357 0x18c0418095015e 0x5bc155827b0ec6))) (q (q (w 0x33a04ac38702d6 0x3d40af41ad80fa 0x5bc14f406180c2 0x6ce0b7876281eb) (w 0x2da026c1470099 0x36a05bc09b0142 0x103a0dcc1ab00fa 0x20920e0c51501fe)) (q (w 0x174c096872b020a 0x326c280881d08ee 0x17c451e8c1b026a 0x8645b980151692) (w 0x65a082c6510b7e 0x10c2d2412d80fa 0xe04568868a832f 0x246c22d41c38ce2))))))))) (q (q (q (q (q (q (q (q (w 0xbc21741c585d6 0x63c057402f884e 0x5ea0e6c1b50397 0x2a320e8c04302a6) (w 0x3dc0ba41d3857a 0x75e040833e83ab 0x10a0ecca3d0085 0xf43c381db89ea)) (q (w 0x74a0eec5fb0012 0x7862ef84690186 0x1451e80490085 0x12630e85e709f6) (w 0x7662f384fb03b1 0x30c55484f5157d 0x177c2fd846903b2 0x7841b8836503b3))) (q (q (w 0xd840ec41e18092 0x12602481e106da 0x5ea0ecc0f102e9 0xe443e241e181ee) (w 0x5d60b8817483c7 0x126124804903c1 0x8420f2c22114a9 0x1ec234845d06a6)) (q (w 0x79e2f3821080f7 0x4f20f4c0f102f9 0x1b6c142413d88fe 0x7ae395873116c6) (w 0x1674325857b16e1 0x43400e81eb07ea 0xe1a00ec5b90472 0x23dc0e541eb82d6)))) (q (q (q (w 0x5ac05741f184a6 0x51c04e416b870e 0xf3c18a816a813b 0x76a072c09901ca) (w 0x5ee0bd81db8bf6 0x4f20f9c099079d 0x7d633284ff0a32 0xbf411b8c530e71)) (q (w 0x7de32b843505e6 0x9d2069c15301a5 0xaa42ad41ff8132 0x89452d40e381c6) (w 0x1ec11381868403 0x5cc0b7850f04ca 0x2e03e80db0016 0x1ee0c6819b0181))) (q (q (w 0xf8c334866b00dd 0x1be5cd867f02f2 0xcfc08b81fb0ec5 0x3061b28c65055e) (w 0x19242518143023d 0x257c33e8c9a830f 0x316419f8825041e 0x3dc0bd87f306ca)) (q (w 0x2043e2881d07ba 0x5c40ed82b88337 0x14e400087f30092 0x66c26f84950182) (w 0x17c040813301ee 0x226c02640c18f8a 0x6740248a8d02aa 0x137c24a85390186))))) (q (q (q (q (w 0x17c07b8109103a 0x30406c81330be2 0x94c0b540c18f8a 0x5ae02181e08213) (w 0x5aa0cdc38d1015 0x90431c41e19246 0x5ac08481bd0936 0x28ac4a941bd81ee)) (q (w 0x6f40cd85bf07ba 0x5ea101c1e10bce 0x25740b5417b81ee 0xb220b5c17b0fee) (w 0x17a4075867700b6 0x5ee0cd86570bde 0x6f40bd838d0fe1 0x5ac2f385830afe))) (q (q (w 0x86c109833f06ca 0x5ae0408203041e 0x57403381ad015d 0x1240b8825d0572) (w 0x137c24a85390002 0x30402f80f702d6 0x13e4378821e82d7 0x16145ad80230aee)) (q (w 0xf742de846b0b1a 0x179c0de81fc8047 0xf7409a84c10046 0x5ee0b580c10f92) (w 0x12400681550571 0x14e40b88111033a 0x137c07b84950002 0x30402f816b02f6)))) (q (q (q (w 0x3606083910266 0x9ec060c1b90211 0x2ba0bdc10102d7 0x5d415c419b8342) (w 0x257c1ee881d092a 0x74c0aa81d9104a 0x13ec061819d0092 0x2840cd417581ee)) (q (w 0x3dc0ba817b0136 0x7520bac00d0266 0xb4c24a81a502e2 0x7640d1895f07ba) (w 0x30c0ce82bd02aa 0xad20bdc0f709f6 0x33c06d80e10056 0x97403e849b025a))) (q (q (w 0x40413d81eb0212 0x2bc12987ca819f 0x5ec067809b0142 0x340ba81330012) (w 0x17c410c81e0819f 0x1e1a067c0cf01c3 0x3600680cf010e 0x3e2052c1470149)) (q (w 0x98c02f8081118e 0x3140838558819f 0x8240ae8a8d0222 0x231c19f40c5841a) (w 0x142401141078102 0xf742de8b370982 0x257c0f488248047 0xf7413180230cfa)))))) (q (q (q (q (q (w 0x12406241118266 0x172c24a80250c6e 0x344698111103a 0xf74578402581ee) (w 0x195432b8052818b 0x96c117810c80a7 0x161428482610ba6 0x2cdc23584c112ba)) (q (w 0x326c107821d06e2 0x98c02985bd07ba 0x33c40e40538be2 0x4cc006802500a6) (w 0x9442d240538fe6 0xff42de8085033e 0x33c042c4bd103a 0x4cc00680530066))) (q (q (w 0x161410e81568067 0x130464d846b166e 0x14e1ee85bd0be2 0x26c061831310e9) (w 0x172c24a80010a76 0x18ba000c0f109b2 0x6740248a8d02aa 0x64c0ad40cf8186)) (q (w 0x33c053809b0142 0x20942e5849502da 0x4cc029881d0002 0x94019878f0fe6) (w 0x19a42f64001801a 0x5e433f83e5042a 0x17c45478b370742 0x3dc000410d826a)))) (q (q (q (w 0x26c0b880a68003 0x10c0348228814f 0x56c2b3815502ba 0x125406780a70626) (w 0x3441280850b96 0x4cc0008033004a 0x1a602981328003 0x125426c80cf0a75)) (q (w 0x3c4034881d0b96 0x1e3c012800d0002 0x22a41ac40018066 0x3dc000402586c6) (w 0xb4c2f380228003 0x28403e809f0422 0xe340d8878d0212 0x4cc004813104c6))) (q (q (w 0x3600680010122 0x3e2000c3910001 0x32019c05f0102 0x58c07240018002) (w 0x2640b18274801b 0x58c0f940698002 0x27e0708068810b 0x4006838f0f85)) (q (w 0x212006c069013e 0x60068001064a 0x3cc07d80810ee5 0x42413d82410016) (w 0xcc435280ec8017 0x3639a85cf065e 0xe441c6800b0f85 0x216023800080d3))))) (q (q (q (q (w 0x7417f85db0165 0x204c0db8059137e 0x76c32b8549001a 0x44c2a7400d9016) (w 0xf941ee800d0776 0x76c1c6800b00fe 0x361c885050b7e 0xe441c6800b0fe1)) (q (w 0x1a40998001001a 0x232a006c0850002 0x20419f81fb1932 0xe441b2800b055e) (w 0x2c3c64059871a 0x41c8838d00b2 0x1a006c00d010a 0x63408487f103b6))) (q (q (w 0x153c28a838d0722 0x51a02cc1bf0a0a 0x18cc0208abb003a 0xf742f385f305a6) (w 0x1fc4f880b10482 0xdd40ee81090cae 0x120c02c878d0586 0x4d41c681790aa6)) (q (w 0x428283910b7e 0x21400681bf0266 0x2bc0ae8006803b 0x153c28a806b031a) (w 0x2a2a020c1bf0a0a 0x60c0b7817308de 0x1f41ec817d0c3a 0x1fc0038257070e)))) (q (q (q (w 0x1043c6810904f6 0x154c2a784830a2a 0x14141c885bf071a 0x3400081bf0266) (w 0x1f0a003c01d010a 0x1f141c8838d00f6 0x1e00680070f0e 0x141c2ba85ff004d)) (q (w 0xecc1d0858d0b0e 0x760048132801b 0x6da003c007010a 0x31440e40278086) (w 0x2443c7404182a2 0x62c1fc812e80b3 0x20940fc872b06a2 0x257c075857f08ee))) (q (q (w 0x253c0f784e70982 0x4ac20183dd08f6 0x4cc2828179026a 0x16b41c040698cae) (w 0x1b8c1fa8165035e 0x11dc23a872b0eaa 0x9c2b981230942 0xcb43358657104a)) (q (w 0x145c00b4027903a 0x9c24f879112be 0x19ac19682c700d2 0xa3432b8109100e) (w 0x84410b87f300fa 0x4c0bc85e700f2 0x14140378135151e 0x5e09988d30262))))))) (q (q (q (q (q (q (w 0x207432b81a90089 0x16c42de87f30086 0x4cc00b85af059e 0x101a00bc001000e) (w 0x85c03e8083027e 0x31c0e940278422 0x1c00b80588087 0x14141b889f0802f)) (q (w 0x293c09940458266 0x6fc2f9855280b3 0x42400580698162 0xe341d981790f1a) (w 0x98c02281350046 0x1a2022c1330a0a 0x199c084800b026a 0xe34523878d0cd2))) (q (q (w 0x1142de85050122 0x1f4084400b8266 0xe34048878d0422 0x2c2f381310362) (w 0x7400b80070002 0x3f462d400b802e 0x231c04080c9067e 0x5e003800b04c6)) (q (w 0x65c23382770709 0x4342e585b10352 0x141432b8053103a 0x316c0d5833e803b) (w 0xd8c01280cd127e 0x1e3c064801d0fe6 0x2c00080170266 0x1e0058391000e)))) (q (q (q (w 0xedc083400b81a6 0xf3c0e6817c802f 0x28c200ec1530342 0x1414086402586da) (w 0x16c401287870f9e 0x2c003800102a6 0x6640e540019836 0x40e880068017)) (q (w 0x962e985868003 0xe2200ec1410039 0x7400340458302 0xf7403f40018002) (w 0x761b68054800f 0x15c202ac5fd0bb9 0x40c0b3823f00a2 0x18042f686e118a6))) (q (q (w 0xadc02a848108ee 0x25640a58585042a 0xe3c3328a470ae6 0x28f428384ff0ca2) (w 0x2a028c5f10002 0xfe416b400b938e 0x151c2a28713001a 0xcdc5f084350a3a)) (q (w 0x99c58b845a801b 0x272034c3a71272 0x59c548406b8682 0x1be24085ed0dc2) (w 0x1e618e81c11225 0x83c10c801d067d 0x1e1c0f6877280f7 0x2764948000810b))))) (q (q (q (q (w 0x2043cc409f8266 0x1e6405a89e88143 0xafc11b829a814f 0x3bc03b870104d6) (w 0x5458780db0872 0x28f427d84ff0a0e 0x17c4328838f1246 0x5610c80010cca)) (q (w 0xf2203bcbcb0f9d 0x23403b83e90652 0x1f3c1b780b5002a 0x2841db8c390f32) (w 0x5604e809f014e 0xacc046805700a1 0x3ec3b381ed0b62 0xedc04e800101e6))) (q (q (w 0x652028c09f002a 0x13ec0b7817f031e 0xee41c78a3d1022 0x2634192836d17b2) (w 0x4028807b12b2 0x4ac04f809d0be2 0xd8420d4051802a 0x97c19b81f7011a)) (q (w 0x86427f850712b2 0x30e43e78767147a 0x194407380f301f6 0xedc00086650be2) (w 0x13fc283800c80ef 0x194461c87cf147a 0x256400086650be2 0x4ac028807700f6)))) (q (q (q (w 0x3604e809f002a 0x207200ac3710066 0x4cc000803d12ba 0x248a019c5f1002a) (w 0x17c4019839101b2 0x163410781068067 0xf440e85bd07ba 0x5409980010be2)) (q (w 0x17942ad401584c6 0x1404284805f066e 0x17c40068a3d09f6 0x16fc00086510cca) (w 0xb3412a844a80a3 0x45c033849f0ec6 0x57c41280ff0236 0x17c030894d18ca))) (q (q (w 0x1f12030c4df0102 0xcc000803d00a2 0x3424a84df002a 0x1462df81e28067) (w 0x4ca019c0330265 0x364019881d1486 0x77c00a80510722 0x1b400ac5f10002)) (q (w 0x82c00a4033801a 0x306c3c34051801a 0x2f82033c03300a2 0x142409b8515066e) (w 0x199417a84fb0a02 0x1e1c2df80010ca2 0x51c24a803300a2 0x14006801500ce)))))) (q (q (q (q (q (w 0x19e00680150846 0x19c3c98a430009 0x1443c382190b7e 0x5421185f10066) (w 0x24fc0d54015801a 0x16c3f98363067e 0x140428480550bda 0xadc1078215043a)) (q (w 0x17c42b98923147a 0x41404386510cca 0x54000800d0012 0x26c166815a8067) (w 0x2a32028c4950052 0x674061804d054a 0x54004800d0092 0x10743f940498066))) (q (q (w 0x136428a88250f22 0x14402485390ab2 0x240828087092a 0xcc00a8001001a) (w 0x1454014855a8093 0x9fc3198075059a 0xbc213842f08ca 0x28f416184fb0352)) (q (w 0x1254328812b06c6 0xbe2e580090002 0xb401a81ab01b5 0xb0c3c888250126) (w 0x10b4016c0090256 0xbc24a855b0a2a 0x2408280870066 0x17c40008665002a)))) (q (q (q (w 0xee4014402f801a 0x2408280870066 0xbc0068001002a 0xbe00085f11842) (w 0x5342ba82910bb9 0x1a14395814508ee 0x131c23183f7075a 0x148c29485090352)) (q (w 0xb0c0168a3d0216 0x100c328812b0cca 0x21c0198c210b96 0x14d400085f1020a) (w 0x1364412849f0092 0x54004800d005e 0x240828087083a 0xcc00a8001001a))) (q (q (w 0x14c40e402d8266 0x4cc01680150012 0x226c19b8ae08013 0x266c3e883af0b7e) (w 0x156426c85150f22 0x4d427d85010a72 0x1b40468005147a 0x19942f880d10132)) (q (w 0x2421183b7002a 0x4328800d092a 0xbe02987c8805b 0x2f8454881a700dd) (w 0x2c3c5b98337004a 0x142401782190b7e 0x194433280a30a02 0xedc068808d071e))))) (q (q (q (q (w 0x2403685f1147a 0x540168001001a 0x340048423000a 0x26240da83c8800b) (w 0x120c00c40098516 0x1451e85530bce 0x102006c5050002 0x141400283710262)) (q (w 0x15b42fd8c54802b 0x7240fa84770196 0x3409a85e70bd2 0x43288005147a) (w 0x178c01f400d8a0a 0x2a42f380cb042e 0xd8c167829500b2 0x207400687f30116))) (q (q (w 0x234c00a81df030a 0x140988001007a 0x2b438d8392801b 0x1fcc0908825003e) (w 0x314273836312be 0x4c4006840307ba 0xf400287c5002a 0x3628280010cca)) (q (w 0x560028131002d 0x5e2de83dd0239 0x291a00ac0150019 0x1994002813f0042) (w 0x37c00440198002 0x295c00c8085049e 0x4c41b6824d0056 0x140a0879b051e)))) (q (q (q (w 0x172c00080030682 0x66073828e8013 0x2aa010c00511fa 0x8bc14685ed0c9a) (w 0x295c10b8abb130a 0x160c147813101ce 0x17a4547802107ca 0x2451e81350bce)) (q (w 0x50428280010b96 0x7b43a24009800a 0x179c01380fb01e6 0xa3c098836d147a) (w 0x141400083410012 0x1dca004c0050282 0xa5403180a9109a 0xdb412681e50646))) (q (q (w 0x172c0a0878b0262 0x2a64241838a8043 0x6bc2fd86030c66 0x17a42f7813d16da) (w 0x19943288a470bce 0x232012c5050002 0x172c01080250b6e 0x210a010c0050282)) (q (w 0x4f428a851d099a 0x4452385e90bde 0x843fb84e70116 0x199432880050012) (w 0xf400680150a0a 0x644a740098002 0x1400685050012 0x167411e85ec8013)))))))) (q (q (q (q (q (q (w 0xf945b681f500b6 0x4742f485ef027a 0x19442b985b1148e 0xd0428280010cca) (w 0x46428181d68023 0x1401d84030022 0x400187d1001a 0xab463340158012)) (q (w 0x543e08c590fa2 0x401d80170f92 0x1f0a00ac009001a 0x443e8807900d6) (w 0x400b87c90006 0x2db404b859c8023 0x291c2f485ef027a 0x199432885730b62))) (q (q (w 0x6da00cc5050002 0xc421582110c3e 0x1d2c19f802b0072 0xdc0a381410a06) (w 0x14743e88a3b05d2 0x291c2f485ef027a 0x1f2400887c10032 0x2400a801d002e)) (q (w 0x19440028505001a 0x7fa004c0010cca 0x6ca006c423000a 0x4606d81950106) (w 0x3c2f684770991 0x40c047400f92ce 0x2d2c489831d04ce 0x4c19f401585de)))) (q (q (q (w 0x194400a40138262 0x2ec0148010802b 0x4605e82170356 0x179c01180951039) (w 0x140400a88070022 0x1994469813109f6 0x24416181df026a 0x14000803d0f8a)) (q (w 0x13bc5444017801a 0x9ca00ac31d002a 0x5440380110186 0x85c108828d0112) (w 0xb0c00b867f0bce 0x4d433288d30262 0xf43e2809103be 0xd8c000800d000a))) (q (q (w 0x3400287c50026 0x70a008c001007a 0x4e48983a70756 0x540818233024d) (w 0x1448989e704ce 0xf4403867116e6 0x77c00885bf026a 0x252a00ac001001a)) (q (w 0x2da00bc2c901d2 0x14f200cc495028e 0x2b3405c84a115be 0x16fc32882351062) (w 0x30ea010c0010ce2 0x149c2918433022a 0x128432783791232 0x160c01085ed0d5a))))) (q (q (q (q (w 0x642b98335088a 0x19c400285e70bd2 0xa416d8015100e 0x4d40df8017103a) (w 0x77c2df865116e6 0x34000803d0022 0x96416680a48033 0x4ec02784328047)) (q (w 0xcd425886ad15be 0x2c3c01185730b0a 0x5c40e8019147a 0x2dcc0df802905b6) (w 0x194440381350ce2 0x1fcc00885bf03be 0x34000803d002a 0x2e1c05c8a0c802f))) (q (q (w 0x119c412822f07e2 0x19440a383fb07de 0x13c51681388033 0x149c2918433022a) (w 0x1ab432783791232 0x3c01089cb0bda 0x15f42c1810f0032 0x5a40e98445103a)) (q (w 0x30c33f8179151e 0x5c08084fb033a 0x201c3388135002a 0x16fc3288b73007a) (w 0x400681df0022 0x2ec0228222802b 0x1401480150476 0x8241068042802f)))) (q (q (q (w 0x3400a8005002e 0x30c12b81d2802f 0x1413d80c1033a 0xf40068017002a) (w 0xcd408f40158002 0x5e10d857f0b06 0x279c13382dd1511 0x1d8a010c0050002)) (q (w 0x1840fd80710036 0x843f98365067e 0x443328263007a 0x20c00685e90002) (w 0x6540b080db00fa 0x5402f8081000a 0x125407181588037 0x1fcc40e836509be))) (q (q (w 0x65400d804b154a 0x43c00a808100be 0x4006803d100e 0x8200dc0110b7e) (w 0x4133831d1906 0x20944d3881c8043 0x843f98c590032 0x43c00a85e918c6)) (q (w 0xf40068665002e 0x442df80010ca2 0xcd4366800e8033 0x642b98aa50286) (w 0x13ec0ce80c3151a 0x4ac2df80170036 0x19440088c63002a 0xf440385e90cca)))))) (q (q (w 0x12da007c00d0002 0x160c0c3844501aa 0x5e2df821b0afe 0x20741ec81bb0d95) (w 0x2a9447087630312 0x2a3415380f5053e 0x9ec060819d0186 0x44631805f002e)) (w 0x20400286650ca2 0x401e800f002a 0xf801a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126),(1,69825498636343),(2,45),(3,468427693265330217),(4,6510256168),(5,869295895434567841),(6,1581152),(7,7315652693),(8,6443147304),(9,314472435467128747552873398276),(10,10201333845),(11,36876591420786679010893861),(14,869296443109417000),(15,224308560101466),(30,1040449),(35,105564391350336),(42,38387896264766051968630826),(43,572010482681241625),(46,106115221422124),(47,10805780576),(50,828762947555819622),(52,2576158205553331286055836241551401),(57,164384102629452),(60,7933005245046042615863),(62,9731940396),(63,468427693265289257),(64,1253525),(65,9463439404),(70,12214337590),(75,12953509927),(87,11678236816),(90,12953329817),(92,468396903785332753),(95,53332622934033),(107,3800416628338231418905),(109,120957017686156),(128,990894183341555753),(135,4685941401522220113956),(146,1342130966160039970),(148,549710667369536414716009046057),(152,11342749740),(153,1572948),(158,2576168112700570601904410454491208),(160,12953460780),(164,7121271971546856669276),(167,118479416344732413582884956),(181,8117432186375732985900),(187,10872856660),(188,876636),(199,12953329809),(200,14832279693),(202,120957017735316),(204,12953329823),(226,33551528876489936300703783),(227,3800358068347996520473),(235,12349374617),(243,792723703766818860),(246,106114214813798),(248,106115422756908),(250,38387748681800764673851464),(256,869295344739156012),(258,2361403943108284235792),(264,1062946280089681964),(274,106114751733804),(307,69826370822199),(316,58337459990928342710452311),(317,12550692908),(327,106114214690860),(352,842262201163087956),(357,31435650392684366317953041),(398,69825297080375),(431,1049460773397643367),(469,572022027821768727),(518,2576128492271936313337056757792784),(540,222658218901580),(569,224853215133712),(570,224307486343244),(575,4686022498754461663263),(576,220459195646028),(627,119310434631777),(634,60480052191273),(670,3911115109377417396240),(682,968375087236759696),(745,445905846233350148),(877,3350807),(886,3318049),(903,3219773),(909,3350845),(915,572013781484757033),(1161,69822948237334),(1169,7248601124),(1180,531457195314110505),(1267,69822948237350),(1310,8523710556),(1311,59380607639588),(1348,4686022466316049661978),(1355,436871705521192977),(1356,38387305919409498479771664),(1381,572022030372134943),(1415,59380607557667),(1418,12349530135),(1461,53332622581777),(1551,10256777044239291965461),(1564,11275149396),(1566,436871705521209361),(1578,69826908110910),(1585,8187977805),(1607,572010485097603104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2285773 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x2a242ec80730249 0xd943f9893904ce 0x4332820f03ae 0x4c49182448033) (w 0x1bec23982970172 0x10e423a83ab0e02 0x12ac2ba85d301ba 0x161c51f83e50962)) (q (w 0x1400c810f0b1a 0x1404587866518c6 0x432885bf147a 0x6540b0816b100e) (w 0x3c51e84fb0102 0x34008803d000a 0x3e000801500be 0x36c0ca80830581))) (q (q (w 0x4ca008c27b02ee 0x73a006c00f001a 0x1bb428c8c8f017e 0xf438b87190902) (w 0x3e00685050002 0x3c1c9872700d1 0x17a401e8005011a 0x141423f8a3d0bde)) (q (w 0x3400086510cca 0x26004800c802b 0x2200cc519029d 0x25c05c4015802a) (w 0x141c9810f081a 0x160c23f800f007a 0x17a4003801500fe 0x19942df8a3d0bde)))) (q (q (q (w 0x3428286510012 0x43c1c9400f8002 0xb2c00f8a990e36 0x1c00b81f5027a) (w 0x17a4332803d000a 0x19442df8a3d0bde 0x2400685050002 0xf40068047001e)) (q (w 0x1e00482630002 0x2d4002836f00b9 0x1c3c00c84808013 0x5e41c985ef0e2e) (w 0x343288005147a 0x1a2007c0010cca 0x28f40bc800f0bde 0x5600680010ca2))) (q (q (w 0x2600380090f31 0x1c00281f10021 0x17641f080128023 0x1a40e288410466) (w 0xcb4133807913ce 0x13fc28380111022 0x217c328801509f6 0x1c2df80010006)) (q (w 0x4a2009c3b7001a 0x2dac27385150d0a 0x71c2018603040a 0x4c11c80d709ea) (w 0x217c1db80050b7e 0x3400080570006 0x4e00380090256 0x13ec0c881e71479))))) (q (q (q (q (w 0x5da00ac0050002 0x1f3c002828f03da 0x5e00387fd0026 0x3fc28a835f0505) (w 0x279c489831d045e 0x4c400a80111022 0x89400b801d051e 0xc42f80130f9e)) (q (w 0x4ac00280070ffa 0xe004800d0002 0x2e1b3800b0401 0x17f402a837b18a9) (w 0x433286510bd2 0x1400540138ae6 0x2c5461e400b8006 0x19416d80130a7a))) (q (q (w 0x6640c78acb015e 0x141c00881011022 0x3409584fb09fe 0xd8400086510012) (w 0x1f41084011800e 0xb6c0878555041e 0x2a5a009c0050002 0x14f436d8c3d183e)) (q (w 0x17bc23f8179003e 0x194400686650cfe 0x14640a440158002 0x179c42f8013002a) (w 0x4433f800f04f2 0x141db83610282 0x30e433280030682 0x34003800b0f9e)))) (w 0x4ca000c0010012 0x1000e 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h28 h30 h33 h44 h50 h56 h58 h60 h62 h64 h90 h94 h95 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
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
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2285773 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4043,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z827 1),Z1817,Z2821⟩,⟨Z289,Z1017,(R u101 (R u71 Z2000 71) 101),Z3211⟩,⟨Z494,Z1193,(R u62 Z2335 62),Z3524⟩,⟨Z680,(R Z1473 u157 157),(R u50 Z2551 50),Z3930⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u90 Z892 90),Z1858,(R u120 Z2890 120)⟩,⟨(R u71 Z321 71),Z1053,(R u57 Z2070 57),(R u120 Z3310 120)⟩,⟨Z531,(R u120 Z1224 120),Z2392,Z3610⟩,⟨(R u7 Z713 7),Z1563,(R Z2620 u179 179),Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4105 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z938 u3 3),(R u101 Z1892 101),(R u57 Z2922 57)⟩,⟨(R u7 Z344 7),Z1103,Z2188,Z3382⟩,⟨Z577,Z1341,Z2433,Z3690⟩,⟨Z764,Z1649,(R u50 Z2663 50),Z3982⟩⟩,⟨⟨⟨Z182,(R Z4133 u106 106),Z182,Z182⟩,Z969,(R u101 Z1935 101),(R u57 Z3014 57)⟩,⟨(R u65 Z418 65),(R u7 Z1137 7),(R (R Z2270 u106 106) u124 124),Z3446⟩,⟨Z599,(R u90 Z1421 90),Z2477,Z3866⟩,⟨Z795,(R u50 Z1728 50),(R u101 Z2736 101),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),Z1825,(R u120 Z2833 120)⟩,⟨Z293,Z1021,Z2029,(R (R Z3233 u64 64) u191 191)⟩,⟨Z500,(R Z1206 u56 56),(R u62 Z2346 62),Z3550⟩,⟨Z687,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3941⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4074,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u90 Z904 90),Z1866,(R u120 Z2896 120)⟩,⟨(R u71 Z330 71),Z1060,(R Z2086 u33 33),Z3319⟩,⟨Z541,(R u120 Z1228 120),Z2401,Z3635⟩,⟨(R u7 Z722 7),Z1568,(R (R Z2644 u113 113) u123 123),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z155,Z4113,Z155,Z155⟩,Z945,(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨(R u71 Z366 71),Z1109,(R (R Z2195 u44 44) u171 171),Z3388⟩,⟨Z583,Z1358,Z2444,Z3701⟩,⟨Z776,(R (R Z1653 u94 94) u95 95),Z2683,Z3987⟩⟩,⟨⟨⟨Z186,Z4142,Z186,Z186⟩,Z982,(R u101 Z1939 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z444,(R u7 Z1146 7),Z2276,Z3471⟩,⟨Z626,Z1426,Z2483,Z3900⟩,⟨Z799,Z1751,(R u62 (R u50 Z2758 50) 62),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4056 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z865,(R (R Z1842 u44 44) u164 164),(R u120 Z2839 120)⟩,⟨(R u7 Z305 7),Z1030,Z2052,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z514 u3 3),Z1213,(R (R Z2378 u106 106) u126 126),Z3560⟩,⟨Z696,(R u62 (R u30 Z1515 30) 62),Z2600,Z3947⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,(R u65 Z66 65),(R u65 Z66 65)⟩,Z918,Z1870,(R u120 Z2907 120)⟩,⟨Z334,(R Z1073 u69 69),Z2135,Z3324⟩,⟨Z551,(R u57 Z1251 57),Z2411,Z3651⟩,⟨(R u71 Z733 71),Z1577,(R u60 (R u50 Z2649 50) 60),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z159,Z4117,Z159,Z159⟩,Z952,(R u37 Z1907 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z387,(R Z1123 u94 94),(R (R Z2219 u105 105) u123 123),Z3415⟩,⟨Z591,(R (R Z1365 u28 28) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3754⟩,⟨(R Z780 u14 14),(R Z1657 u95 95),(R u37 Z2703 37),Z3991⟩⟩,⟨⟨⟨Z190,Z4161,Z190,Z190⟩,(R (R Z996 u28 28) u148 148),Z1958,(R u57 Z3118 57)⟩,⟨(R u90 Z469 90),(R u71 Z1165 71),(R Z2299 u173 173),Z3488⟩,⟨Z632,(R u90 Z1434 90),Z2487,Z3910⟩,⟨Z803,Z1765,(R u62 (R u50 Z2771 50) 62),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4064,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 Z877 50),Z1849,Z2850⟩,⟨(R u7 Z316 7),(R Z1047 u5 5),(R u120 Z2056 120),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z523,Z1220,Z2385,Z3603⟩,⟨(R Z703 u94 94),Z1558,(R Z2615 u179 179),(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2911 120)⟩,⟨(R u7 Z340 7),(R u30 Z1087 30),(R (R Z2142 u58 58) u170 170),Z3351⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u90 Z1328 90),Z2418,Z3666⟩,⟨(R u71 Z746 71),(R u30 Z1608 30),(R u60 Z2656 60),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4123,(R Z163 u3 3),(R Z163 u3 3)⟩,Z961,(R u37 Z1913 37),(R u57 Z3010 57)⟩,⟨(R u1 Z401 1),(R Z1128 u94 94),Z2254,Z3427⟩,⟨Z595,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2468,Z3823⟩,⟨Z788,Z1712,(R u37 Z2716 37),Z4000⟩⟩,⟨⟨Z284,Z1004,(R u37 (R u7 Z1974 7) 37),(R u62 (R u30 Z3167 30) 62)⟩,⟨(R u90 Z480 90),(R Z1177 u95 95),(R (R Z2325 u105 105) u125 125),Z3501⟩,⟨Z644,(R u30 Z1448 30),(R u57 Z2499 57),Z3920⟩,⟨(R u1 Z814 1),(R (R Z1791 u3 3) u33 33),(R (R Z2804 u114 114) u126 126),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4045,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z828 1),Z1818,Z2824⟩,⟨Z290,Z1018,Z2011,Z3226⟩,⟨Z496,Z1194,Z2340,Z3525⟩,⟨Z682,(R (R (R Z1494 u89 89) u94 94) u95 95),(R u50 Z2560 50),Z3938⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4070 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z895 90),Z1861,(R u120 Z2893 120)⟩,⟨(R u71 Z322 71),Z1054,(R u57 Z2074 57),(R (R Z3313 u124 124) u126 126)⟩,⟨Z535,Z1225,Z2394,Z3611⟩,⟨(R u7 Z714 7),Z1564,(R (R Z2641 u113 113) u123 123),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4106,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z940 u3 3),(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨(R u71 Z361 71),Z1105,(R (R Z2191 u44 44) u171 171),Z3384⟩,⟨Z578,Z1352,Z2435,Z3691⟩,⟨Z765,Z1650,(R u60 Z2667 60),Z3983⟩⟩,⟨⟨⟨Z183,(R Z4135 u106 106),Z183,Z183⟩,Z970,(R u101 Z1936 101),(R u57 Z3015 57)⟩,⟨(R u65 Z424 65),(R u7 Z1139 7),(R (R Z2272 u106 106) u124 124),Z3449⟩,⟨(R (R Z620 u5 5) u14 14),(R u90 Z1422 90),Z2478,Z3868⟩,⟨Z796,(R u50 Z1729 50),(R u101 Z2742 101),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4053,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z849 65),Z1828,(R u120 Z2834 120)⟩,⟨(R Z295 u69 69),Z1022,(R Z2034 u56 56),(R (R Z3234 u64 64) u191 191)⟩,⟨Z503,Z1209,Z2359,Z3551⟩,⟨Z689,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3943⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z907 90),Z1867,(R u120 Z2903 120)⟩,⟨(R u71 Z331 71),Z1064,Z2122,Z3321⟩,⟨Z546,Z1229,Z2404,Z3644⟩,⟨(R u7 Z723 7),Z1569,(R Z2645 u123 123),(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z156,(R Z4114 u106 106),Z156,Z156⟩,Z947,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨(R u71 Z368 71),Z1112,Z2214,Z3390⟩,⟨Z587,(R (R Z1362 u28 28) u155 155),Z2450,Z3706⟩,⟨Z777,(R (R Z1654 u94 94) u95 95),(R u120 Z2692 120),Z3988⟩⟩,⟨⟨⟨Z187,Z4146,Z187,Z187⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1940 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z455,(R u7 Z1148 7),(R u37 Z2278 37),Z3472⟩,⟨Z628,Z1428,Z2484,Z3902⟩,⟨Z800,(R (R Z1759 u106 106) u114 114),(R u50 Z2760 50),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z868 50),(R (R Z1843 u44 44) u164 164),(R u120 Z2841 120)⟩,⟨(R u7 Z306 7),Z1034,(R u120 Z2053 120),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨(R Z515 u3 3),(R u120 Z1215 120),(R (R Z2381 u106 106) u126 126),Z3599⟩,⟨(R Z699 u94 94),(R u30 (R (R Z1521 u14 14) u26 26) 30),Z2606,Z3948⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4086 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,Z919,(R u37 Z1873 37),(R u120 Z2908 120)⟩,⟨(R u7 Z336 7),(R Z1075 u69 69),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3325⟩,⟨Z557,(R u57 Z1253 57),Z2412,Z3661⟩,⟨(R u71 Z736 71),Z1578,(R u50 Z2650 50),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z160,Z4118,Z160,Z160⟩,Z954,(R u37 Z1908 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u1 Z389 1),(R Z1124 u94 94),(R (R Z2220 u105 105) u123 123),Z3417⟩,⟨Z592,(R (R Z1366 u28 28) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3756⟩,⟨(R Z782 u14 14),(R Z1658 u94 94),(R u37 Z2710 37),Z3992⟩⟩,⟨⟨Z191,Z997,(R u37 (R u7 Z1962 7) 37),(R u57 Z3123 57)⟩,⟨(R u90 Z472 90),(R u71 Z1167 71),(R u101 Z2304 101),Z3491⟩,⟨Z635,Z1437,(R u57 (R u50 Z2490 50) 57),Z3914⟩,⟨Z804,Z1773,(R u62 Z2773 62),Z4035⟩⟩⟩,⟨⟨⟨⟨Z35,Z4066,Z35,Z35⟩,(R u50 Z880 50),Z1852,Z2858⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1049 u5 5),(R u120 Z2057 120),(R u120 Z3298 120)⟩,⟨Z525,(R u120 Z1221 120),Z2386,Z3604⟩,⟨(R Z704 u94 94),Z1559,(R Z2616 u179 179),Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4102,(R u65 Z71 65),(R u65 Z71 65)⟩,Z928,(R u101 Z1889 101),(R u57 Z2919 57)⟩,⟨(R u7 Z341 7),(R u30 Z1091 30),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3352⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u122 (R u90 Z1329 90) 122),Z2420,Z3668⟩,⟨(R u71 Z749 71),(R u30 Z1609 30),Z2657,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4130,(R Z164 u3 3),(R Z164 u3 3)⟩,Z964,(R u101 Z1932 101),(R u57 Z3011 57)⟩,⟨(R u1 Z402 1),Z1129,Z2256,Z3430⟩,⟨Z596,(R (R Z1391 u89 89) u123 123),Z2470,Z3824⟩,⟨Z790,(R u50 Z1724 50),(R u37 Z2719 37),Z4001⟩⟩,⟨⟨Z285,Z1008,(R u101 (R u71 Z1988 71) 101),(R u62 (R u30 Z3168 30) 62)⟩,⟨(R u90 Z483 90),Z1182,Z2329,Z3505⟩,⟨(R Z647 u69 69),(R u30 Z1449 30),(R u57 Z2503 57),(R Z3922 u106 106)⟩,⟨(R u1 Z819 1),Z1799,Z2806,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4049,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z833 u145 145),Z1819,(R Z2829 u56 56)⟩,⟨Z291,Z1019,Z2022,Z3231⟩,⟨Z497,Z1199,(R u62 Z2341 62),Z3545⟩,⟨Z683,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R u50 Z2562 50) u58 58) u178 178),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4071,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u90 Z901 90),Z1864,(R u120 Z2894 120)⟩,⟨(R u71 Z327 71),Z1056,(R u57 Z2076 57),Z3317⟩,⟨Z538,(R u120 Z1226 120),Z2395,Z3613⟩,⟨(R u7 Z716 7),Z1565,(R (R Z2642 u113 113) u123 123),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4107,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z943 u3 3),(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨(R u71 Z362 71),Z1106,(R (R Z2193 u44 44) u171 171),Z3385⟩,⟨Z580,Z1353,Z2437,Z3694⟩,⟨Z768,Z1651,(R u120 Z2679 120),Z3984⟩⟩,⟨⟨⟨Z184,(R Z4139 u106 106),Z184,Z184⟩,Z973,(R u101 Z1937 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R Z436 u89 89) u105 105),(R u7 Z1143 7),(R (R Z2273 u106 106) u124 124),Z3469⟩,⟨(R (R Z621 u5 5) u14 14),(R u90 Z1423 90),Z2480,Z3896⟩,⟨Z797,(R u50 Z1732 50),(R (R Z2748 u113 113) u125 125),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z859 u89 89) u113 113),Z1831,(R u120 Z2836 120)⟩,⟨(R Z296 u69 69),Z1023,(R u120 Z2049 120),(R (R Z3235 u64 64) u191 191)⟩,⟨Z509,Z1210,Z2370,Z3557⟩,⟨Z691,(R u62 (R u30 Z1504 30) 62),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3944⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z913 u114 114),Z1868,(R u120 Z2904 120)⟩,⟨(R u71 Z332 71),Z1067,Z2124,Z3322⟩,⟨Z547,(R u57 Z1248 57),Z2406,Z3645⟩,⟨(R u7 Z725 7),Z1571,(R (R Z2646 u113 113) u123 123),(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z157,(R Z4115 u106 106),Z157,Z157⟩,Z948,Z1905,(R u57 Z2928 57)⟩,⟨(R u71 Z369 71),Z1114,(R (R Z2217 u105 105) u123 123),Z3412⟩,⟨Z588,(R (R Z1363 u28 28) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩,⟨Z778,(R (R Z1655 u94 94) u95 95),(R (R Z2697 u114 114) u124 124),Z3989⟩⟩,⟨⟨⟨Z188,Z4148,Z188,Z188⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1941 101),(R u57 Z3116 57)⟩,⟨(R (R Z461 u14 14) u26 26),(R u7 Z1149 7),(R u37 Z2287 37),Z3473⟩,⟨Z629,(R u90 Z1431 90),Z2485,Z3906⟩,⟨Z801,(R (R Z1762 u106 106) u114 114),(R u62 Z2762 62),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 Z871 50),(R (R Z1844 u44 44) u164 164),Z2843⟩,⟨(R u7 Z314 7),(R Z1044 u5 5),(R u120 Z2054 120),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨(R Z519 u3 3),(R u120 Z1217 120),Z2382,Z3601⟩,⟨(R Z701 u94 94),Z1554,Z2610,Z3949⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,(R u37 Z1879 37),(R u120 Z2909 120)⟩,⟨(R u7 Z338 7),Z1076,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3327⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u57 Z1254 57),Z2414,Z3663⟩,⟨(R u71 Z740 71),Z1579,(R u50 Z2651 50),(R (R Z3971 u14 14) u106 106)⟩⟩,⟨⟨⟨Z161,Z4119,Z161,Z161⟩,Z956,(R u37 Z1910 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u1 Z395 1),(R Z1126 u94 94),(R Z2221 u123 123),Z3424⟩,⟨Z593,(R (R Z1388 u89 89) u95 95),Z2464,Z3820⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),(R u37 Z2712 37),Z3994⟩⟩,⟨⟨Z192,Z999,(R u37 (R u7 Z1971 7) 37),(R u57 Z3124 57)⟩,⟨Z477,(R u71 Z1171 71),(R u101 Z2311 101),Z3495⟩,⟨Z637,(R Z1445 u124 124),(R u57 (R u50 Z2493 50) 57),Z3916⟩,⟨Z809,(R (R Z1787 u3 3) u33 33),(R u120 Z2783 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4067,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 Z883 50),Z1853,(R u120 Z2887 120)⟩,⟨(R u71 Z319 71),Z1050,Z2059,(R u120 Z3299 120)⟩,⟨Z526,Z1222,Z2388,Z3608⟩,⟨Z705,Z1560,(R Z2618 u179 179),Z3953⟩⟩,⟨⟨⟨Z87,Z4103,Z87,Z87⟩,Z932,(R u101 Z1890 101),(R u57 Z2920 57)⟩,⟨(R u7 Z342 7),(R u30 Z1094 30),Z2170,Z3353⟩,⟨Z573,(R u122 (R u90 Z1330 90) 122),Z2421,Z3670⟩,⟨(R Z754 u95 95),(R u30 Z1620 30),(R u60 (R u50 Z2661 50) 60),(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z179,Z4131,Z179,Z179⟩,Z966,(R u101 Z1933 101),(R u57 Z3012 57)⟩,⟨(R Z410 u137 137),(R u7 Z1132 7),Z2258,Z3443⟩,⟨Z597,(R (R Z1392 u95 95) u123 123),Z2473,Z3825⟩,⟨Z791,(R u50 Z1726 50),(R Z2722 u181 181),Z4002⟩⟩,⟨⟨Z287,Z1009,(R u101 (R u71 Z1997 71) 101),(R u62 (R u30 Z3178 30) 62)⟩,⟨(R Z488 u106 106),Z1183,Z2330,Z3506⟩,⟨(R Z651 u69 69),(R u30 Z1450 30),(R u50 Z2547 50),Z3924⟩,⟨(R u1 Z823 1),Z1813,Z2817,(R Z4041 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4050,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z840 65),Z1822,(R Z2830 u56 56)⟩,⟨Z292,Z1020,Z2026,(R (R Z3232 u64 64) u191 191)⟩,⟨Z499,(R Z1205 u56 56),(R u62 Z2343 62),Z3546⟩,⟨Z685,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3940⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,Z902,Z1865,(R u120 Z2895 120)⟩,⟨(R u71 Z328 71),Z1058,(R u57 Z2080 57),Z3318⟩,⟨Z540,(R u120 Z1227 120),Z2398,Z3632⟩,⟨(R u7 Z720 7),Z1566,(R Z2643 u113 113),(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z141,Z4109,Z141,Z141⟩,Z944,(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨(R u71 Z365 71),Z1108,(R (R Z2194 u44 44) u171 171),Z3386⟩,⟨Z582,Z1355,Z2439,Z3696⟩,⟨Z775,Z1652,(R u120 Z2680 120),Z3986⟩⟩,⟨⟨⟨Z185,Z4140,Z185,Z185⟩,Z976,(R u101 Z1938 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z440,(R u7 Z1145 7),(R (R Z2275 u106 106) u124 124),Z3470⟩,⟨(R (R Z623 u5 5) u14 14),Z1425,Z2482,(R Z3898 u14 14)⟩,⟨Z798,(R Z1734 u33 33),Z2753,(R Z4008 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,Z864,(R (R Z1839 u44 44) u164 164),(R u120 Z2837 120)⟩,⟨(R u7 Z304 7),Z1028,(R u120 Z2051 120),(R (R Z3236 u64 64) u191 191)⟩,⟨Z512,(R u120 Z1212 120),(R (R Z2376 u106 106) u126 126),Z3559⟩,⟨Z693,(R u62 (R u30 Z1509 30) 62),Z2594,Z3945⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,Z1869,(R u120 Z2906 120)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1072 u69 69),Z2126,Z3323⟩,⟨Z548,(R u57 Z1250 57),Z2408,Z3647⟩,⟨(R Z728 u143 143),Z1572,Z2647,(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z158,Z4116,Z158,Z158⟩,Z950,(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z386,Z1121,(R Z2218 u105 105),Z3413⟩,⟨Z589,(R (R Z1364 u28 28) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3753⟩,⟨(R Z779 u14 14),(R (R Z1656 u94 94) u95 95),Z2700,(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z189,Z4152,Z189,Z189⟩,(R (R Z995 u28 28) u148 148),Z1957,(R u57 Z3117 57)⟩,⟨Z467,(R u71 Z1161 71),(R u37 Z2291 37),Z3475⟩,⟨Z631,(R u90 Z1432 90),Z2486,Z3908⟩,⟨Z802,(R (R Z1763 u106 106) u114 114),(R u62 (R u50 Z2770 50) 62),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4060,(R u65 Z33 65),(R u65 Z33 65)⟩,Z876,Z1846,Z2847⟩,⟨(R u7 Z315 7),(R Z1046 u5 5),Z2055,(R (R Z3262 u95 95) u123 123)⟩,⟨Z522,Z1219,Z2383,Z3602⟩,⟨(R Z702 u94 94),Z1557,Z2613,Z3950⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4090,(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,(R u37 Z1880 37),(R u120 Z2910 120)⟩,⟨(R u7 Z339 7),(R u30 Z1081 30),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3328⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1256 u26 26),Z2415,Z3665⟩,⟨(R u71 Z742 71),Z1606,(R u60 Z2655 60),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4122,(R Z162 u3 3),(R Z162 u3 3)⟩,Z958,(R u37 Z1911 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u1 Z398 1),(R Z1127 u94 94),(R (R Z2222 u105 105) u123 123),Z3425⟩,⟨Z594,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2467,Z3821⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R u37 Z2714 37),Z3998⟩⟩,⟨⟨Z247,Z1000,(R u37 (R u7 Z1973 7) 37),(R u62 Z3166 62)⟩,⟨(R u90 Z478 90),(R u71 Z1174 71),(R u101 Z2317 101),Z3500⟩,⟨Z641,Z1447,(R u57 (R u50 Z2497 50) 57),Z3919⟩,⟨Z811,(R (R Z1788 u3 3) u33 33),(R u120 Z2795 120),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z885 u26 26),Z1854,(R u120 Z2888 120)⟩,⟨(R u71 Z320 71),Z1051,(R u57 Z2067 57),Z3300⟩,⟨Z529,(R u120 Z1223 120),Z2389,Z3609⟩,⟨(R u7 Z710 7),Z1562,(R Z2619 u179 179),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4104,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z935,(R u101 Z1891 101),(R u57 Z2921 57)⟩,⟨(R u7 Z343 7),(R Z1099 u150 150),Z2185,Z3359⟩,⟨Z575,(R (R u90 (R Z1335 u89 89) 90) u94 94),Z2432,Z3689⟩,⟨Z758,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 (R u50 Z2662 50) 60),Z3980⟩⟩,⟨⟨⟨Z180,(R Z4132 u106 106),Z180,Z180⟩,Z967,(R u101 Z1934 101),(R u57 Z3013 57)⟩,⟨(R u65 Z415 65),(R u7 Z1135 7),Z2267,Z3445⟩,⟨Z598,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2475,Z3854⟩,⟨Z794,Z1727,(R u101 Z2729 101),Z4004⟩⟩,⟨⟨Z288,Z1013,(R u101 (R u71 Z1999 71) 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z493,Z1187,(R u62 Z2332 62),Z3519⟩,⟨Z679,(R u30 Z1452 30),(R u50 Z2548 50),Z3926⟩,⟨(R u1 Z825 1),Z1814,Z2819,Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
