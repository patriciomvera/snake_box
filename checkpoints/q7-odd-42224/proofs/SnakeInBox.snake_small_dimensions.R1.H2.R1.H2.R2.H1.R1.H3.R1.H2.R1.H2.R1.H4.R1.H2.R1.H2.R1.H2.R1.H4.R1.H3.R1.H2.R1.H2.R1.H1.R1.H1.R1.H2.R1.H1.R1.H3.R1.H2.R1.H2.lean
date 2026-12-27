import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s1936598 : Store4 := (node (node (node (node (node (lf 286725) (lf 1450033) (lf 8121032807) (lf 3383707)) (node (lf 1302663) (lf 97926681079912863791333380) (lf 1007715) (lf 15302099044)) (node (lf 120409073885339) (lf 1958095) (lf 3211535) (lf 14362001475)) (node (lf 25841275035683) (lf 121510733455517) (lf 3342667) (lf 25841275035683))) (node (node (lf 1089541) (lf 20669939748) (lf 108807751456828358694338600) (lf 1523719)) (node (lf 11879587985) (lf 127008023060679) (lf 25233924200) (lf 126455112319016)) (node (lf 6375596055) (lf 6107619411) (lf 3244321) (lf 123158724870216)) (node (lf 127005875298467) (lf 6376087639) (lf 3277149) (lf 127005875298467))) (node (node (lf 1122313) (lf 12752216234) (lf 15906726059) (lf 16644104312)) (node (lf 116558702723204) (lf 8560262142083443769480) (lf 16980476124) (lf 2064556)) (node (lf 123705863954585) (lf 119311441764553) (lf 3391797) (lf 2064463)) (node (lf 1400875) (lf 7181475939) (lf 3457381) (lf 1400875))) (node (node (lf 110511187435657) (lf 175926021586976) (lf 909419) (lf 125354526933016)) (node (lf 118209782161559) (lf 7315628109) (lf 3195139) (lf 13423296584)) (node (lf 2751766563) (lf 136903761928345) (lf 3522881) (lf 16913268832)) (node (lf 1062946280693907596) (lf 127558718357668) (lf 3457393) (lf 1062946280693907596)))) (node (node (node (lf 548899) (lf 401449) (lf 66527500754985) (lf 3506559)) (node (lf 927837191354318982) (lf 125907571875973) (lf 811059) (lf 11544100904)) (node (lf 10805813403) (lf 6510223437) (lf 3326223) (lf 15301640259)) (node (lf 56628540153895) (lf 139103322218701) (lf 3375445) (lf 56628540153895))) (node (node (lf 1122437) (lf 1396146124410372118) (lf 136904835915945) (lf 13422362631)) (node (lf 3422740499) (lf 1646665) (lf 17249018089) (lf 1523884)) (node (lf 12819095707) (lf 186922681647172) (lf 3227941) (lf 16913072200)) (node (lf 26940786663461) (lf 122610245099679) (lf 3277151) (lf 26940786663461))) (node (node (lf 22541666164741) (lf 4228309023) (lf 7315693645) (lf 92369177608216)) (node (lf 47830433718291) (lf 1679555) (lf 7449862207) (lf 109963377180726)) (node (lf 123705863905425) (lf 136903762043081) (lf 3359031) (lf 125358553464916)) (node (lf 102815948431523) (lf 55531981545509) (lf 3424615) (lf 102815948431523))) (node (node (lf 95118293082253) (lf 680003) (lf 7449960495) (lf 11275567144)) (node (lf 1253401) (lf 15906480325) (lf 3285391) (lf 14362820694)) (node (lf 6778331173) (lf 6376104027) (lf 3227973) (lf 136354877866086)) (node (lf 3288719399) (lf 61029942616135) (lf 3252619) (lf 3288719399)))) (node (node (node (lf 1335429) (lf 97318457409680) (lf 7047258153) (lf 1277959)) (node (lf 5435957257) (lf 8412634141899923931268) (lf 2040023) (lf 13087604776)) (node (lf 14832378013) (lf 6510223377) (lf 3326231) (lf 16643981379)) (node (lf 88858040197222780681601030) (lf 121510330736797) (lf 3490133) (lf 88858040197222780681601030))) (node (node (lf 73735) (lf 855785096552431766) (lf 128108474212521) (lf 14228185172)) (node (lf 10537345171) (lf 44535120437257) (lf 16711884985) (lf 1409103)) (node (lf 6509830175) (lf 1761367) (lf 3375401) (lf 15033172047)) (node (lf 10920940892388331929608) (lf 1585320401457348688) (lf 3408225) (lf 10920940892388331929608))) (node (node (lf 40133852274697) (lf 4228309039) (lf 139104127639725) (lf 10201096216)) (node (lf 30238650327059) (lf 1925315) (lf 210014103650366) (lf 117659958689846)) (node (lf 2885984291) (lf 136904298930389) (lf 3506487) (lf 123159664394326)) (node (lf 129205167022243) (lf 13134568226422340206628) (lf 3391851) (lf 129205167022243))) (node (node (lf 253969) (lf 1613893) (lf 7449976881) (lf 1278019)) (node (lf 1261025489527685128) (lf 1695823) (lf 3449251) (lf 16644522104)) (node (lf 95119098552483) (lf 1810525) (lf 3342663) (lf 95119098552483)) (node (lf 11879702695) (lf 13208364209916567371814) (lf 3449251) (lf 11879702695)))) (node (node (node (lf 1335443) (lf 417811) (lf 8121032777) (lf 1409031)) (node (lf 11879456909) (lf 56630687899719) (lf 1761463) (lf 116559507521576)) (node (lf 2214846487) (lf 1008921229322190992) (lf 3490073) (lf 13422420040)) (node (lf 100616656707747) (lf 6510338139) (lf 3424599) (lf 100616656707747))) (node (node (lf 1122439) (lf 136901614182553) (lf 7449976939) (lf 15033491552)) (node (lf 14295474329) (lf 8560262142083443769540) (lf 1007707) (lf 15033794656)) (node (lf 6509830161) (lf 1540278906820018198) (lf 3522857) (lf 15435874383)) (node (lf 8560081976655523119240) (lf 141302345490649) (lf 3539297) (lf 8560081976655523119240))) (node (node (lf 79791760605864921497911300) (lf 105015575691422) (lf 139104127393965) (lf 13892780056)) (node (lf 84023517438318590189256710) (lf 5436448837) (lf 17249042656) (lf 136351656640566)) (node (lf 11476967587) (lf 136903762026649) (lf 3408193) (lf 16913186902)) (node (lf 130304007577765) (lf 130307766132933) (lf 3285391) (lf 130304007577765))) (node (node (lf 9961593105864873607174) (lf 55531042054213) (lf 1657385143260479536) (lf 1695900)) (node (lf 14564139161) (lf 909391) (lf 3178761) (lf 1695811)) (node (lf 125905692598437) (lf 1567303803656110156) (lf 3195211) (lf 125905692598437)) (node (lf 12819226795) (lf 7047274597) (lf 3187075) (lf 12819226795))))) (node (node (node (node (lf 548869) (lf 3288719401) (lf 7047274569) (lf 3408255)) (node (lf 1433735) (lf 117111747322053) (lf 1007699) (lf 15436316774)) (node (lf 102815008776339) (lf 1712209) (lf 3244303) (lf 14362894422)) (node (lf 30239321546787) (lf 139103053766813) (lf 3178833) (lf 30239321546787))) (node (node (lf 2483101701) (lf 1499191) (lf 128108608659657) (lf 1523847)) (node (lf 14027071633) (lf 7896134315035445444742) (lf 3080313) (lf 136350717116456)) (node (lf 10805829787) (lf 1744981) (lf 3277089) (lf 125357748158536)) (node (lf 8486285992611741450374) (lf 6376054815) (lf 3342685) (lf 8486285992611741450374))) (node (node (lf 13745036271621) (lf 12752216218) (lf 130857723322538) (lf 2064391)) (node (lf 1237015) (lf 8560262142083443753096) (lf 140754468831452) (lf 12483739702)) (node (lf 88521223381137) (lf 119311441764505) (lf 3424565) (lf 2064591)) (node (lf 163830319898658) (lf 6778806307) (lf 3506533) (lf 163830319898658))) (node (node (lf 110512261243017) (lf 1597507) (lf 909415) (lf 126454038577176)) (node (lf 6715326495144419672198) (lf 14027432133) (lf 3227907) (lf 1523791)) (node (lf 55528088969251) (lf 9150593986187843240136) (lf 3547567) (lf 126459138850916)) (node (lf 1062944631225090188) (lf 129757741613220) (lf 3482023) (lf 1062944631225090188)))) (node (node (node (lf 9518817198302440767492) (lf 401425) (lf 57731273269289) (lf 3539327)) (node (lf 1187857) (lf 125908377247941) (lf 679987) (lf 100066832859176)) (node (lf 10537361549) (lf 6510223433) (lf 3211543) (lf 15302418532)) (node (lf 30239724199971) (lf 123709890863261) (lf 3391829) (lf 30239724199971))) (node (node (lf 1155205) (lf 1396149973036613654) (lf 128108608430249) (lf 13422878792)) (node (lf 1237139) (lf 44535120453701) (lf 17249018073) (lf 1409091)) (node (lf 14966841503) (lf 1531274456545771588) (lf 3211559) (lf 14228774996)) (node (lf 57727112224777) (lf 1843297) (lf 3318163) (lf 57727112224777))) (node (node (lf 40133852209157) (lf 516151) (lf 1639370194860933196) (lf 11543969816)) (node (lf 30238650343447) (lf 1794255) (lf 210014909087838) (lf 12214460470)) (node (lf 1008894837821472912) (lf 119311441666201) (lf 3408183) (lf 126458065109076)) (node (lf 129204227498147) (lf 57731139018789) (lf 3457383) (lf 129204227498147))) (node (node (lf 95118293049477) (lf 811075) (lf 7449927727) (lf 1409180)) (node (lf 18143619768329) (lf 13758931085) (lf 3326211) (lf 15033909344)) (node (lf 55528088969221) (lf 14832853147) (lf 3211591) (lf 16913317990)) (node (lf 7449485359) (lf 57731273252903) (lf 3375481) (lf 7449485359)))) (node (node (node (lf 1597573) (lf 97318457376912) (lf 66527500738633) (lf 1278087)) (node (lf 5436088337) (lf 8412670170696942895236) (lf 2039991) (lf 109962437656616)) (node (lf 14832345229) (lf 101553310987325458780586000) (lf 3375385) (lf 16644595832)) (node (lf 88859811084653856798556166) (lf 139103053717661) (lf 3539285) (lf 88859811084653856798556166))) (node (node (lf 188423) (lf 101717107875993) (lf 136904835670185) (lf 14362001415)) (node (lf 14295441555) (lf 12101532530700077023300) (lf 141303956054201) (lf 1695916)) (node (lf 2214797329) (lf 52232641372183) (lf 3408169) (lf 15034081376)) (node (lf 10920940892388331913224) (lf 1585320401457348640) (lf 3440993) (lf 10920940892388331913224))) (node (node (lf 40134926016521) (lf 4228309023) (lf 139104127590605) (lf 13087473688)) (node (lf 47832446984211) (lf 1925339) (lf 141304224751841) (lf 123157516910646)) (node (lf 6644080675) (lf 123709622493337) (lf 3522871) (lf 125358687682646)) (node (lf 1053937981860438178) (lf 13134550210374361710628) (lf 3178861) (lf 1053937981860438178))) (node (node (lf 385041) (lf 46734412161093) (lf 7449747505) (lf 1597596)) (node (lf 153933775577096) (lf 663631) (lf 3482023) (lf 2064570)) (node (lf 125905424130211) (lf 53332555817045) (lf 3457353) (lf 125905424130211)) (node (lf 12819243183) (lf 13208337187768711561254) (lf 3473785) (lf 12819243183)))) (node (node (node (lf 1597587) (lf 3691405347) (lf 8121032745) (lf 1409159)) (node (lf 10805715081) (lf 98530627489893313900199942) (lf 136354878636214) (lf 117659019165736)) (node (lf 4228128799) (lf 5839167571) (lf 3522841) (lf 13893173320)) (node (lf 127004935774371) (lf 6510338135) (lf 3490135) (lf 127004935774371))) (node (node (lf 1237127) (lf 136351858475176) (lf 7449960547) (lf 15301927012)) (node (lf 14295441541) (lf 7969930299079227113608) (lf 141304224653533) (lf 15302230116)) (node (lf 10625756950164884619280) (lf 1540282755446259734) (lf 3195179) (lf 15436734566)) (node (lf 8560118005452542083208) (lf 141302345375905) (lf 3375461) (lf 8560118005452542083208))) (node (node (lf 92919001325701) (lf 516145) (lf 1067481769849749676) (lf 116558433779736)) (node (lf 84023517546408279781031942) (lf 6241787981) (lf 17249009888) (lf 16912924726)) (node (lf 11476983971) (lf 136904298930377) (lf 3440961) (lf 125359358771296)) (node (lf 130303739076749) (lf 129757943210180) (lf 3375473) (lf 130303739076749))) (node (node (lf 1187975) (lf 55531042086981) (lf 1657385143260282928) (lf 14228357204)) (node (lf 7969822190145161576584) (lf 1712335) (lf 3211529) (lf 1695939)) (node (lf 125905424130181) (lf 139103322218715) (lf 3244363) (lf 125905424130181)) (node (lf 16040452267) (lf 66527500755045) (lf 3219847) (lf 16040452267))))) (node (node (node (node (lf 286739) (lf 401455) (lf 7047274537) (lf 3441023)) (node (lf 1695903) (lf 125907840344261) (lf 1007667) (lf 16644276344)) (node (lf 120409073868947) (lf 53331750395977) (lf 3260687) (lf 15033172035)) (node (lf 30239724216359) (lf 139103322218709) (lf 3211601) (lf 30239724216359))) (node (node (lf 4630585349) (lf 1396149973036711974) (lf 128108608659625) (lf 1105987)) (node (lf 14027202705) (lf 8486430125394151096454) (lf 25233924200) (lf 16912810024)) (node (lf 12819112095) (lf 1531274456545771588) (lf 3326241) (lf 126457259802696)) (node (lf 8486322024707295297670) (lf 105784551419033653416149022) (lf 3211615) (lf 8486322024707295297670))) (node (node (lf 22541129293829) (lf 12550750362) (lf 1941613) (lf 2064519)) (node (lf 17044108140563) (lf 12175328519692063703106) (lf 8255299679) (lf 12214362166)) (node (lf 123705863938201) (lf 136904298930391) (lf 3506485) (lf 117661971955796)) (node (lf 96218878664867) (lf 7181492323) (lf 3539301) (lf 96218878664867))) (node (node (lf 6198790635083801870468) (lf 565315) (lf 909359) (lf 136349643374616)) (node (lf 7895918115861830975622) (lf 15906513101) (lf 3252619) (lf 1695930)) (node (lf 6778298403) (lf 9150593986187843240088) (lf 3178821) (lf 136354743648356)) (node (lf 1062946280693858444) (lf 1062977070777794724) (lf 3359091) (lf 1062946280693858444)))) (node (node (node (lf 1106053) (lf 97318524526761) (lf 8121032805) (lf 10200743943)) (node (lf 2214731785) (lf 125908377182341) (lf 1666398938913718322) (lf 12483625000)) (node (lf 14832345243) (lf 53331750363153) (lf 3227927) (lf 15435874371)) (node (lf 56628540137507) (lf 139103322218653) (lf 3424597) (lf 56628540137507))) (node (node (lf 1351813) (lf 12819292327) (lf 136904835899593) (lf 1695751)) (node (lf 1269907) (lf 40136939708425) (lf 17249018041) (lf 1597612)) (node (lf 1318945) (lf 186923151433796) (lf 3227943) (lf 14362001487)) (node (lf 10920940892388331929636) (lf 53332690051153) (lf 3342687) (lf 10920940892388331929636))) (node (node (lf 40134925950981) (lf 516143) (lf 139104127639781) (lf 100065759117336)) (node (lf 47830836387863) (lf 1925327) (lf 210014909087806) (lf 13893025846)) (node (lf 1335331) (lf 136903762043033) (lf 3424567) (lf 136353669906516)) (node (lf 129205167038635) (lf 59930162274341) (lf 3506535) (lf 129205167038635))) (node (node (lf 112711552966797) (lf 1614019) (lf 131407344681134) (lf 12215091254)) (node (lf 153933775577110) (lf 15906611405) (lf 3350935) (lf 15302344804)) (node (lf 6778298373) (lf 14967070875) (lf 3227975) (lf 16913465464)) (node (lf 7449468967) (lf 61029808136231) (lf 3408249) (lf 7449468967)))) (node (node (node (lf 1204359) (lf 450611) (lf 66527500738601) (lf 11274616839)) (node (lf 5436219409) (lf 8412670172895966150788) (lf 1892567) (lf 11274936360)) (node (lf 990879889489084556) (lf 123709085556881) (lf 3408153) (lf 2064451)) (node (lf 88859811120685952352403462) (lf 139103053652125) (lf 3359063) (lf 88859811120685952352403462))) (node (node (lf 319495) (lf 136901614297257) (lf 1117020816129425576) (lf 14362402902)) (node (lf 14295474323) (lf 12101532530700077023240) (lf 1153058409375531192) (lf 14228488276)) (node (lf 53328528744465) (lf 1540282755446358086) (lf 3424553) (lf 15301640271)) (node (lf 6789194545579406164104) (lf 1585320401457250336) (lf 3490145) (lf 6789194545579406164104))) (node (node (lf 40134926082057) (lf 105015911309487) (lf 139104127590573) (lf 109961363914776)) (node (lf 47832447049751) (lf 1053962173398220994) (lf 17249042680) (lf 125356540198966)) (node (lf 6644097059) (lf 136903762026697) (lf 3350935) (lf 126458199326806)) (node (lf 95119232770189) (lf 13134568224772871192612) (lf 3195245) (lf 95119232770189))) (node (node (lf 647185) (lf 55530505183301) (lf 7047094321) (lf 13423050824)) (node (lf 10268893321) (lf 647239) (lf 3514795) (lf 13422362691)) (node (lf 125905692565667) (lf 53332555767885) (lf 3490121) (lf 125905692565667)) (node (lf 16040468655) (lf 1071984270166769830) (lf 3506553) (lf 16040468655)))) (node (node (node (lf 1597603) (lf 3691405331) (lf 7047028777) (lf 12214255623)) (node (lf 11879456905) (lf 98531217785703672605851654) (lf 2039929) (lf 123156577386536)) (node (lf 6375612447) (lf 6107603027) (lf 3178785) (lf 116561655005256)) (node (lf 100617059377319) (lf 53332690001951) (lf 3178845) (lf 100617059377319))) (node (node (lf 1368199) (lf 136351858360472) (lf 109412288176133265261609002) (lf 15436144742)) (node (lf 14295474309) (lf 8560226109437932765320) (lf 17181941996) (lf 15436447846)) (node (lf 88521357631641) (lf 999917878962077846) (lf 3457327) (lf 16643981391)) (node (lf 8560118009301034123400) (lf 8302034753247350751392) (lf 3391845) (lf 8560118009301034123400))) (node (node (lf 110512261111941) (lf 516129) (lf 1957999) (lf 117657945423896)) (node (lf 100615582834835) (lf 7315529805) (lf 3162371) (lf 1523779)) (node (lf 93469629776035) (lf 123709622395033) (lf 3473729) (lf 126458870415456)) (node (lf 792728653582860428) (lf 129757943210148) (lf 3408241) (lf 792728653582860428))) (node (node (lf 1302673) (lf 55531042021381) (lf 1657385142991847472) (lf 14362574934)) (node (lf 102815008792731) (lf 1695943) (lf 3260681) (lf 14227767363)) (node (lf 125905692565637) (lf 123709890977949) (lf 3260747) (lf 125905692565637)) (node (lf 12819226791) (lf 57731273498697) (lf 3416479) (lf 12819226791))))) (node (node (node (node (lf 548883) (lf 3288670225) (lf 66527500755017) (lf 3473791)) (node (lf 1695919) (lf 125908377215173) (lf 811091) (lf 2064540)) (node (lf 981871590655615122) (lf 5436448841) (lf 3293455) (lf 15033983072)) (node (lf 56628003282983) (lf 123709890928797) (lf 3244369) (lf 56628003282983))) (node (node (lf 4630814725) (lf 1396149973036711958) (lf 136904835915977) (lf 1597575)) (node (lf 7674638256168252833928) (lf 8486466157489704943750) (lf 25233924200) (lf 12215222326)) (node (lf 10671579287) (lf 186923151433810) (lf 3178789) (lf 136352864600136)) (node (lf 1384489) (lf 123710025195735) (lf 3244383) (lf 1384489))) (node (node (lf 40133315338245) (lf 1564735) (lf 7315742821) (lf 10470227992)) (node (lf 30238247673875) (lf 1695949) (lf 8255168575) (lf 13087719478)) (node (lf 123705863938193) (lf 123709622509721) (lf 3522869) (lf 123159530176596)) (node (lf 102816082665643) (lf 1876069) (lf 3359079) (lf 102816082665643))) (node (node (lf 7379382255801213173892) (lf 581699) (lf 7449960551) (lf 16912678936)) (node (lf 7896026205551422750854) (lf 14832738501) (lf 3260675) (lf 14228602964)) (node (lf 2751766533) (lf 1794139) (lf 3195205) (lf 16913301604)) (node (lf 1433647) (lf 1892455) (lf 3391859) (lf 1433647)))) (node (node (node (lf 1204357) (lf 97318390276241) (lf 7047258185) (lf 10201653272)) (node (lf 3288473609) (lf 7822338331541218279556) (lf 2040039) (lf 11274838056)) (node (lf 10805813389) (lf 5436416017) (lf 3277079) (lf 15436636262)) (node (lf 56628540203047) (lf 139103053717709) (lf 3473749) (lf 56628540203047))) (node (node (lf 1613957) (lf 12819292311) (lf 136904835899561) (lf 1695879)) (node (lf 10403111059) (lf 44535120453641) (lf 16712016089) (lf 13423181896)) (node (lf 2214846489) (lf 120960776315076) (lf 3309863) (lf 14362992726)) (node (lf 10920940888539839889416) (lf 53332689952801) (lf 3375457) (lf 10920940888539839889416))) (node (node (lf 22541666230281) (lf 516127) (lf 130307900350637) (lf 12483493912)) (node (lf 47832447000599) (lf 1794243) (lf 210014908956734) (lf 116560447045686)) (node (lf 2617548835) (lf 123709622493385) (lf 3473719) (lf 16913170516)) (node (lf 102816082649251) (lf 13134568226422340206660) (lf 3228009) (lf 102816082649251))) (node (node (lf 918828891648401540) (lf 1630403) (lf 131407076245678) (lf 1523868)) (node (lf 153933305790472) (lf 8707854109071898083468) (lf 3416479) (lf 15436562534)) (node (lf 10773348921001831055364) (lf 122060556427418) (lf 3260743) (lf 10773348921001831055364)) (node (lf 91277957943850287122169894) (lf 13208364209916567371846) (lf 3424633) (lf 91277957943850287122169894)))) (node (node (node (lf 1335431) (lf 417827) (lf 57731139051561) (lf 11275395112)) (node (lf 9731940489) (lf 1630279) (lf 1892535) (lf 13892911144)) (node (lf 1302559) (lf 123709085524113) (lf 3424537) (lf 2064579)) (node (lf 96218610196643) (lf 1826911) (lf 3408215) (lf 96218610196643))) (node (node (lf 581639) (lf 136901614297241) (lf 1925227) (lf 15033171975)) (node (lf 10537345157) (lf 12101532530700077006856) (lf 1007723) (lf 14362706006)) (node (lf 6509830169) (lf 1540282755446358038) (lf 3457321) (lf 15302516836)) (node (lf 8560118009301034123428) (lf 1585320401323032608) (lf 3514795) (lf 8560118009301034123428))) (node (node (lf 79790579942186610048679940) (lf 105015911309471) (lf 130307497500845) (lf 10201194520)) (node (lf 84022336846697872777953286) (lf 1679437) (lf 141304157634784) (lf 126456051843126)) (node (lf 11208532131) (lf 119311307448473) (lf 3375425) (lf 136353804124246)) (node (lf 130303739125901) (lf 13134568226422339960868) (lf 3309933) (lf 130303739125901))) (node (node (lf 385055) (lf 42336097181701) (lf 1657385143260479568) (lf 1278031)) (node (lf 14563877015) (lf 778319) (lf 3547567) (lf 13423370312)) (node (lf 95119098552453) (lf 1567305453124927564) (lf 3162443) (lf 95119098552453)) (node (lf 11745452199) (lf 1908841) (lf 3539321) (lf 11745452199)))) (node (node (node (lf 873787397950718084) (lf 417829) (lf 66527500509225) (lf 12214919222)) (node (lf 14026940553) (lf 98531217821735768159698950) (lf 25233924200) (lf 125355600674856)) (node (lf 4228112407) (lf 5704933395) (lf 3211553) (lf 117661166649416)) (node (lf 127005875314855) (lf 6510338079) (lf 3195229) (lf 127005875314855))) (node (node (lf 1630343) (lf 105015911211163) (lf 16040960235) (lf 16643981319)) (node (lf 116558434287748) (lf 8560262138234951729288) (lf 17181941980) (lf 16644407416)) (node (lf 123705863954589) (lf 123709622509781) (lf 3375413) (lf 16644694136)) (node (lf 8560118009301034107016) (lf 6913040483) (lf 3424613) (lf 8560118009301034107016))) (node (node (lf 92919001391241) (lf 401441) (lf 7449960551) (lf 123155503644696)) (node (lf 100615985504407) (lf 6241755205) (lf 3187075) (lf 1597626)) (node (lf 1351717) (lf 136904298930329) (lf 3506497) (lf 136354475212896)) (node (lf 1062946280693907620) (lf 1062977070777794724) (lf 3441009) (lf 1062946280693907620))) (node (node (lf 1433745) (lf 97926090784102505085681668) (lf 1657384043480219696) (lf 15033663584)) (node (lf 102814874558611) (lf 1827023) (lf 3162383) (lf 14228676692)) (node (lf 1368103) (lf 139103053766869) (lf 3293515) (lf 1368103)) (node (lf 16040583343) (lf 57731273498665) (lf 3359103) (lf 16040583343))))))
set_option maxRecDepth 524288 in
private def p1936598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90c0e387c2850b0d8434b86910f7a0fdc213842d0d421a7c1df83d30b7a13bc2ee87de827b118c23b41038086040c02386550122023c046808b004600940208021027a0a1433244d98af20b12142c6590c1e194c323864f0c96136407e828501120fdc0e387f70c9a1ed612a824089b3183c32c824504861fbc0e38559011213bc12b85410fb61932142c0fd01fe02243f0801e827b196430786530c8e199c327864b027a196c1c984c108a2116416a8101048a1ed40eb8114827b10cc09e8235100104f619186590ca604f41ad87dd0692197c2c587d50cb904f63fc82850f91040e023808b0042040c33a86e10dee18ac38d86af0162007c0e481710f8a0912081c10309b2030c047808d0116008c0128041004204f23e2c0fd02161fac04447c381fa0222088c111038b136c25f413d827a08cc3bd81c50f86187a0e2c13d046607143e287cd0d9a0fdc3fb47c58f9e02243e186a7041a071c120824703fa1f142b086d48f9f03f405887c30d8e1a9c00f87c1839209120e2c13d04661f0c361413d827a188c0e28357069618c43e08634838b03ec05c81090c621f3c04180810f1e18d424c8259048504f609e8357069607143bd819d0fce1edc04487c10e5d1f9e07e825704851dee3bd87cf8b161ece27785ed09451dee1a583570ef61b3c3fa87b28ef71e3c36887db0ef6128a0e2c6e70f821ba209ec7fb01f604f405880b9021e07143e786df0f9a10c43f346df81f604243da41c58dbe1b94354801f011205c40e287eb841a07723f2c3570fd5040e26c80c3011e02340458023004a0104010810289db13b42c047df88c611f2091c39b099d040e09182330ce6184c33c866d0fb6150427785590cde19ac3f280890fbe090412181c902051f960e382410fbf091c13041238cf2184c339866f0cd6048c1ab834b0cf61f0433e412381f61ed409180ad0112007c10681710fbd1ed61218245024a1ffa3d7c20d011113660618091011a011c0458025008200843da84d90e4e08e405c871d0c561c6c37b86e10d5e1f941af834d0e421c7c18d87f1065113663da80c3011e023404580230082008426c87af04661f0c36c47af8f6a02e40108041004a022c04680c30f6a13643fd875f0e26190439f80910e9a1bc435f87af0fcb03ec09e810f0162022400f81cf041a05c40ee47af8f5e1f943f8c58b0fab13bc2d8839b0769136611c8433096a1fec05c87d509b11ed602387b50ce906760ce8255046112d611c843309691ed6061808f011a022c011802500820084342843304721fc43428433018202b43da47ef8fde09823d5c1bd02ae06fa2e3c7ab0b8d200e3ca8328900319343e1c215049608843e182608fbb0d24194831b0cb91ef63de82850ff21f723f8c3570f9a1f5c05c86130fe21a1225ac36109691fee1ae814501f51f563ea88008f6b1ed411c82330db2085411086f10a8213bc2ac8261048e090a3eac36105091ed63da87fb0f761d3414287d48f6b1db41b080fb06c21f343eb84b509b205141dd86130f6920061b087cd0fae1fe43e447ff83f202223fdc7fb0fae1f3407d87d5050a1a1432080b1027a007c04481970ffb05cc0dd42858f9a1f5c3de87f905091fee1b087e50b1613bc2ac8261048e090c37847d58faa1f5c07d87c9007e1fe434280b1027a007c04487e10d7d1fe601f87e28fef12843fac77b0fb51fce22a83dc8fe30d8407d87e3096a0afc160828707761f723f7c2470486193a3f6c35f0f791fae1ae834b0e8e1e3c3a842858f9a0afc1608285063115be2ec856e8b83170425087e989e617ca3f3c2c705f60bf414a82ba8f83128c18d87c08fcb1e3c3d747e3891e124415347dd8fba1f223f0c171041a065c0dc47df832e06d23eec2c1057e0a0c18c47db842a08823ecc3bf07f60f4a3ebc26d04de0afa3eac2c70df60bec17e829505791f4e0cc82308fa307cc09280888f6b123c24887b48f9f09b413782c90df60c6415d47cd85f60bf4160477d8efa16f23e5c5fd0b7913c62ad84f10bde128a3e4c2c1057e0b8c14a478f86360ca22b0c40d04c21e3c2b047a58f4a162a3e3c45509791f160bc843103711f0e3bc85588a7717ec29d47c186521efe3c085ec8dff1bfc00f47bd89a612d23ddc36106ae1d323dcc40109411ede318872b01111ed615382c08f670d841ab84a30e9916fe2f885be8f631b7c311801e8f5f0d841a587568f5b1e2429847ab8c02176a2a4c0ed0a92180428947a980f20b1428085fb0af11e9e1c984be8b6b16dc2da47a58bfa16c23d1c5ff0bb517262f885c88aa713dc2a947a1885e0f722ffc6010bfd1e7e2e485f10c091e762f885ee81c7049c05780e28f37118c23c4799872613022a6c5f10a99166630285f10b311e5e09b82608a8f13dc2a3479589ea15120a4c149011117962f2848c8f2701e402c84ff0bf213e2284c07909da14223c8c0690111040e081801e8f1f129427b85f68b2309c419444f589ea16423c6c6010b8d1e2e2ab87898c0215223c3c5f10ab51396005807909c217ec28044e38016139427147858bc617023c1c4f70ac11e062fe858a8eff002c16284e30bd215ea2a1c4f10a851df62fe85ec8ef717b43bcc5fd0a811dde0a3813f01110b46168801e8eeb06241f8839d89120892124c0d5073a09243b9c3370916089a3b8c287065d1dbe20684010ec5) (ReplayFast.packedGroup 6 0x9c418182bc90b3155c2ff84d090af12141104855909e1bb2429c39f01b52146126824f09cd213e22a84c087ff0efc1ff83d0909b1e043e2484b826e19fa41dc6cd003a004c00d85d8900f132c2cc83348ff30dcc1ba85808f371f2c2ee879a8fc7118426c47dd88c613323ebc4e70ada0a7220bc41704f21f7237dc0130df51b1e00986c68e2f0e641cf87a8826b013c09a80f28e27015420e81b28dff004c37f470f863e0c9a385c375076d1c1e130855b0a2e03ca2bec57d04c11c0e18487a88dff006c00e85aa8afb156c28b857c85430a8415d46fb803a006c3d846f7803a006c2e745f9803a17e2356c1850d591b1e00e801b0bc11ab60c187c88d230f841ee82e9034519ce34a868f09c9194e03481dc8c771d6c0b286358e0a1cc431b84e48c63083c106883a8c5f07240b8819902b918ae11884970482072401e46278ef2152a312c33d092a0a9230dc2170432138a2fec5fd0485185e33481690d01184e10a82268c1f085411245fd820a0b3a2fdc72b0392073400985f9803617a2137c2fd04dd007e31c801e8bcf19142f345e38c1e178a2f0c6410bc1176630f85d88bd318c437f45d58c6a17522e8c63d0ba1173e30985ce8b9718ec2e545b78c2e16da2d5c61b0b55167e315859e85ab18bc16a42638c4a098a147c2fd051d0a9e17e82a685470bf415142a585fa0a922aac62f0aa90a7e17a829e853b0bd414e429b85ea0a6a14fc267053d0a76133829c8537099c14d42d58c4e0b5200ec01d05a9004e00982d48037006c16a401f8e0e007a2f3c717003d178e329801e8bc31c4c00f45d98d8e007a2eac703003d1746387801e8b9f19cc00f45cb8e16007a2dbc691003d16ae356801e8b3f1bdc00f45558df6007a167c2cf003d098e131801e85930b2400f426d84da007a275c55509d514962aa85248a23155428842c58b560b1203cc5ab00f1002e2ec800a89fb176427e459b8bd2173a296c5e90a5914a62f485288a1b17a4286456d8bd215b226cc5fb09b113862fd84e08aff17ec2ea45678bf6167a2b1c5fb0acd13fe2fc84fe8a73158c29c448d8bfa123221ec5fd087915d62db859a8ae716dc2ba41ef8bc607ba29ec5e30bc1141e2f185ca8a07178c2b9448d8bce123221ec5d108790b162bf82c483df14f40f740798a0e01e227fc4ff00f1139e28180788017139c00544eb89d6002a3e4c033100d07ee18081fa8f271f5c3e443a580621e4a137c26f0ff105262288148832b00d40ca4191806a064206bc03301ad064e01a819285030994140431985ee0e9213fc26504fd0166018805880af00c402b429f806e0a7a14ec03705390a6e01b829a86270bcc18940db8066036a06cc03301b10a3e13787e2834709b4147406580720192033c03900cd039617d8318807700ec07240e78076039a01ec03d0345069601e81a4852309b4148429384da0a4a237c30108dd0a9e13782a6854709bc15142a584de0a922bbc10d0aed038e01d80e290930c6c06783368fa3143c282c50500f111b6005846d0a151386270800a8397072c0ef40a181421f42423c3d1108b12241104601841e02222f2c6010bc9210e0bf822890830724120483f862e0ef241ec5ff0bd520ee0448839807600f4118481b8dca206a41bc1cd04811ece32481690cc115063d98540906b104c252483387460e843d444ed858a13b4292451d8a3a01e2418c3b105560cd228ec4ff0bf21472417c4df0ac914162ec8504905b085436f482b8dd60e6c374429584da0a523dfc31b0f7e128a414c06b02ee078a1efc17907bd209e18d8326904b100420c87249047208c20f84070d41208e34984090e4920862c685ea903f0c6c19c481d8836128240dc623011120660b881c903b9205e0e4815c89bb17e426e800a8ad317a42b4481583d208922f8c40d093d17be23e85ef0be2177a3dfc7bf0649204e3c685308b031604162481182d210440d947eb877e0ffc2ca87eb07a1203e22284c0901b0dfc1b742b5861a0ad2405c3610866018c15f480989060c9a403c0cb018e13922c5c1690fb515062a0858b100b088424583268a37033c11345178be2145a27bc4f70a351406280807890030a643f4c3bf07dd14de3f4853689e713cc29b47ff80f2160c2fc84fe8ff711643de47f1863612943df83268a6b17c429a4787836609843c385348fdf0c2c1db457b8af60b123f5c7cb0a651f861df83ce8fbf04dc07647dd87a61f5624383288f9f09e43c747c584f20cb23e1c271065915f602a80f289d30b14274857c8f7b01b40f247b5894e03b42fa85198b6e14623bdc7870a2d05260e681e2828305040a446df831208922dec033006a08a22cac3ff031206b20d7c189081606ba2c6c6010b2915de056836b86d6041a0bdc42f02f606ea26fc4df0aee0b122bcc46307361342236c5fb09c110fe105831108fd07ee21f846d03fe07ec12044ef8496118c20287748477023c0468260846f0c6c19b4103890a133a023c1690ec901162f8858c808708dc08180450086192402386930186022c0118025008213bc334849d0c2e1a5c11d868d084e1a22277c6690c2e1a5c34686890dbe1dec213c7e701120a160e387b4846f0114081802100820094011808b011a023c04880470d26010c32486a50d46185c34b8285046e1a2c10a866904421504277868d0d12156413082470482)) (q (ReplayFast.packedGroup 6 0x220444a48ad84ce22b22c8c2670b2111b6134846c801f0054007430185fa0c041fa48e18736238243bc88110ed22e645388b89133223c44c45a985ee16a244ac2f7112922b617b88ac835f102c0d741a383460a4a419c2f911e10fae17983ea830700d40c140c980660322400c2f710651c5e17b87168b230bdc2c8432189720c82236c03308d919ce30a86728dff0fe440041cb889e072a37dc49312051b1e35986fe88bf1b9437d42a78e7e1b1a01fc03f054d0a9601f82a48537035c37841cb82ea072a0d2c31d063e13ac0d241f182b600f20d2c5710b020a6c22f417b880a08240d6405b80b605ec0df81f10349201e2dd83d28ef7073412240e78ef603b203ec07d00be039c07d45fd8e460c343a942d38ab60982082c39b116d003e0828019001e0b4c2fe890b04891e8e05e85e08efb1e8c26840af893202ba2c8c39b0732230a1edc43107b50f86243859107c1171e0b2877c854700fc151430d8806118c4034211861a04e41db41b78736048c2418334813b06dc04e8210824f171c23c40af815e049a488c24d08d6133223dc44508f50b9617280e4921f0dc425f429585d20a52486c2470af1242e0fc81d284a309442808909873e133a477c3bf11dd241e3d581a4920b0efc1fc83f0920712641cd8756824f049c01d48db809603ca04ec1b7013a06ea300c1f30c011bde33c86f68b9b172430285cd0aea0cd424184ca900f0a641cd88db0902121c403483d8946092c41e45f9890617e41b741fd83f207f40ae4901815a0dba47fc169043208823bec3cd113a0c7419444a589121df425248fd86160ec247dc32f108b09c442283d28efb1df41e840df8466037c07d48f982d20f5a211c0d70de2108c20686ec88471bcc06b86f10846106c346442381ae1bc420c84010dc21bbc354845502f2108a47bc091011a0ed247ac409094122be4578334830706140c184e491e709c402082be91db13dc305433989160ce2430c7dd08c621820d7c189035e0ab41f948d5882223b2190c3210742118c46a48f188ca11843d4413d8616100c09e48ef87f20f42476c16903591fa61fc84630fd12006231880081af035c37948eb818604b407d41a38346114c17384c091d30c2c1da45498a92184a473c459098123961d7847c91af1f7424083ee88e711cc1f584b70999035e46b84ad01ad23862ad85b30bbe181413084d1024604c409c846508c212e43d487e307d60b841d848cd8aa215342ba860511c122d613088cd08f5221e1268465040a22d426847a586ea09cc44387a50649188e25b8622919f0c6c19a428f849a081413040d7919e0a3c46b40a98152035a381c4630fba134425b87168c4712e43d444ef81860cf20dac041040206d21f5c3110e050a3e37586230926123c248828f095212ac36186ef0dd220ac12585790c16181c2a9850709de1a3437585790c16154c304857511c6193c303853d0a0e118c10a822507d60cd4243831b07de1b9c20183f90dc21bb4143880a87d705fc14c83eb0dc2018c16081bd0606080423e48e3819e146c245833687ab121c1ea43ff82d20ffa470c3370906048a46fc4450979235e354866f097a114446b48dd817219ba46bc6e5097e116446b48db87de17342e485750c0a0cd424188ba91af0e0c37d48cf919e235c3728389071a0dec37d88d988a219aa46bc4d30979235614c880691a7092c28d48d1870a233e26984be919b14f42ae48cb89c215ac14d4803900603cc28a87790f0208840138328919305b411048038046009440148c781fe090a45bc51b116e2122462c2150496089a2e1c1690b861224243880390060882461c29b118315b42bd45c382d2170a3bfc449088e1dfa45fc5070a9d22f602480f2819b121426640c9819a0324272421b8436087427047a38f4611da45dc39b099522e6196886704e61ea245bc5750aa122d63d1847c8fab1f541e7483d907a133a459c11902420eca458c1ed03d606b2457c48707e522b62bd856d0f520e8c14d48ab872e0ef2454c2f305ee0ec2453c26904ca0c922c1c5830625058e1e181628847108c1ee445f88be0fba356c2250d5a089a452c13309cd228e024816b036522860f681b090e721a4439889f8892136244ec449088e0f342c084eb11370c7c194489988f211fc0f687ff8ffe0c4a2cec59d06ed225e3a1801d0026006c2f345f9872e133a129c72b0bf1094612982510a01058e0b183d08fc711fc3f183110a0122561b48327110722144414893835a008c0d8489186e60eca447c2f305f211f2446c2db05b20cb2445c2f305ee0ed2444c2810f1d221e18483750761221619382df0651220e27485a106ed16a61b484ff0a0a16742d4831906361e3c19382df06ed22061348265065121fe027813301e5169627085a5063121f6097812101d90da618e8369064d21ee1d584da90f30e6c06d446d86360c7c23680da90ef13fc280856509c20c7c193832905be0a0208dc11b023a133a43ac2f905ee132a3f1c47f08f20c243f1487390d20f5c13d84d890e31a5c009801d003616da437c52d032921b623184ca90d70ed423984d090d3111c1e083d090cf0c741b9832690cb11f41d784d090c71184223847890c31e8c23c485f889a13022fcc0130bf120be417827e8b870f4c2e285c30a8e13d4110848b06511bde00986f690bb00cc01880ee90b7) (ReplayFast.packedGroup 6 0xbbe12c88410d650b1626982a1871a12fa0ffc1ff08dd07d60fa86b685271af435b86b903eb0c3435741f3849612ba0f1c7630bfa1d6a0ecc74300321b020e5c1730f4107263cd88ee834305a43b1417591021bf20a6c13b0a461194282410b8c06133204bc78901862312033c4110f360ffa00cc1c90396042c0ee815f103200643898067012e1db40ba844509261a94247879082171c4c0e481cb02ea019c04b844503b213541008767082207240b485ef021614c429987890f960ffc3b5815d02fe068430786da80cf07240e581e103e60a4c3b581f50bde1c4c0e481cb03c60b140af81e1040205d43b381710d4a118c1df841100ce1d3c0a6853f0b1216ec2ed83d308fa09c415042c588860072150c30305de0dc4402414d839607240f1815f03c2080400b871302ea1d9c0b886a5029a1b6c23180190eda1c54321878d0bfe24143ee84d1030e12dc1cb8241084e110c050808b014a007416b88010e2e1d643b0834507160ef20a6c24b029907d60fa846e852707cc00c848f0ed907ce26081c90396078412081f3048a04a41c684bd04b2124c26d421386920a820d6c4dd09f1055e2ad85df10ca09820a6c5950f5a20b2085c1ad02fe057200cc7130392072c0ba814d003220640f081dd088a025c0af86430e821d9c352840d094208242f585f70bda17cc2ff87830a721f2c29e81b3035a180447788f908fe11e424083af01221194125886f10a1006624e8067002e004438981c9039605d400c820102ae057c0b881d90f82106c08587670e6a1c2425082410bd617dc2f685f3048e02840f985ff0a8e1e0429e8213014a0b1400e839509860bbc05f84db04e20a4c11083ab0fca22ac08142c5886e110c22e84cd08f211f425c82dd058a175c225410b8f82106c03387130392072c100815703b205c40af810b0f5e1d3a085c10b0bdf091c420410b8f82106c100815702be12842fb8539036600c42f9853d111e06b42f687cb0a8e1e0c2f585ff03b205c40a68561047617bc22e846508c6042c38a87eb0fee06523f5c52b0a5e21cc03c84b90235042e0e581c90e2609040f98213014a110c085801c8bdf12842f9853d111e17b43e588690bd617fc23c85ef099a2194224848109720f4c13282790b07137c2c147c18e2607240e581750402055c0ec817102be1a9434f840d0f5f128412085eb0bee17b412381f30bfe151c3e58213014a042c00e844308ba215c26641578e2607240e5817503c6111404b876702ae135635287af01fa09120abc40d0e2a1d0432184a10bd617dc2f987890a7214f423f847908ca118c3b5815d02fe06840d888930db6024412582250456158410d81190a01042e1ca884505dd019e38981c9039605d4033810b09aa08a43f58841048e055c0ae815f0f82078422287670eda105425085eb0bee17b42f985ff0f0614e43e5853d0c0223e424083af899e082413088d5036611fc049811b05620b641d788988f83135442081f30f8204a424b825882af210412384d50452072c3f5810b0e2607240ba817f02ae06840ee82010ece1b6c46a87ad0c1d248e0b48921882a1fda0e5c1cb108108a60cd82288fd7042c35247af802e206410787ae89ab1354420460183c20774222815f07a11356300810b00ce1352300c1cb002e1f0409487eb0c0220623f5c1cb0f4e1c4c0e481750fd61a940b487668fd7072c3d38713039205d403387eb0e2607240e581750ece019c00b87130392072c0ba87c10eda11140f0812903e60224052891f0d4a1dac47a83bf0bda1f2c1e9827108de110c00e839105dd1fae3d3891f0eda1d9c3b585c18b8223ba3d5c38707791e46104879087c71d8c2c586d682eb05d41f181e28f231a9436d87670fd61daa2e2c2090d39076e0ed826089631074207869e87c7113c1f144af842a146a0edc1370ccd072e0e480170e2601b4034801d048a04a4213825903fa07fc0ed8442835f17fc2bc410b8e260e4c260809788b2114400e406783921c4c249810b048209141a8835906aa12c425784ab02521e9c49081cb00ce124424781af05cd019e00887ab1032025c03341cb82ea072c1ee83e388ae00720d7c41d0eb2123c24982eb0e421d6c32f86d30eba033c0d742eb891e1dac186872885cf1a74349869b061a1a82085c1c90e260b9c48e801d10820914123812909260bac490810b0f2207840af84511032042c0f0844507c609c42478493123e1714352492183e6096248fc91f082210143b1491f8d3e0fe435045c58ece1b6c3b583d7042a171436f479183fa09621f1c10d065d0bae14382ea85cf072400b871310820b9c0ba81fd05d60a2c00e844f048a078c094879085d705d419783e30722113c00e42e790820724173832f021a0912173c1c9002e004414882e905ce0bac0f080a103e60454094849304b11076208841d0e4524761418391065d0bb625e82ed097d1c4e08087c0894b129411045c79192171c11045378836129c29b87128b2316441f7491b8202045248cc06b03c9245e2a389158f022012489c1c703b9242e08082429207110412048f184961b5240bc16702c2138a28ec51d027515f62668461112913ce104857c845305c440b41af82d20efc10a81890452152c2a787cb09e6141c0d783d28b8b154c2e2436f82020dba2f7c40d0bde1282239c2f308e5226601a8898912b))) (q (q (ReplayFast.packedGroup 6 0x175e0bc87f28b83006c2f14595828602222bec013003600742e54577816e02c42f044ed89da04ea2b0c1990ff9018603080888aab1f1c35f44d5817219f2257c459072a1302256c0b50f45074e22c81d28953090c2e88349020205dc10787fb0025117e1c18395054d10ae22c82a6871f0e3c1c841a58646067c0d2434186822472213c013003600742ea43918036004c00e801e851b0a3414582d50036007413643818daa213c35341ff83fe0af21bec747071a19ea1b4c4bf08a20e0c129429182fe091c118415b805e0cbc22c829080bb01740ad401980ba0062009c05d0025006e02e801a86cb0174318401d80ba0072050c05d0141050602e814086930174213408980ba02221a2c05d0eed0b1625f82ed097a0b141bd88d90ded0c061c9819f039a19aa17fc4db121d00be017832e85fb111c3d442fb813e02940de42f188a6130216dc3410ee10b361d3837d06dd0b2e144826c857b213c35f42bb8eda1d841a28758852b1b6c36783930cd90a4e26d819083ff1d3434283930ed9072e1d982db076906963a7868707220e0444b419f87260dfc1c786f683231db43d38684810b09e4194405d810a1cfc02e84a281e310642534085810a1ccc3a182c50cf1021604284ae815f0e6c466408583220a5417e82fb061a1c6c21980850cb204dc057872b06aa0b0424980410d9a033c12580f111da15e2057c191061a1c6c042865909aa0e6c12588490b3215e2042c29508660d840ff405d80ba1cfc257805d0e7e17cc29e85f50b6a17ac3c4829505fa0bfc23180af046a08e43668659042a2314125851b01861cbc19e8349068a1c6c3998137010902be02e873f015e0646248872e815f064439980af0d9a17ac2ff824b0af106463a1805d0e7e124439780af0d9a118c2f585ff0f12092c2668485090206443f6851b0cb1064602e873f08c617ac3c6829507ee10cc25483ee815f0174249873e810b1d0c201830b08ee02bc1db405d8e86017404283930cf1047e26d84bc810b1d0c2608445010a12740e28742810b047c0d2805d0be614f42f5878d010a18b4178834f03961cdc206824b049a1b340cf873b03fa118c0b2890508f20644105852d10a1047e33c86b3034a0174125811f0d9906963a1805d093a17ac3c486790f4e06943668215044e030c149872f019e02e432c429385fa0bfc19e833f09b506963a185f70f061acc02e86790726213c39b840d098211143d3849d0be614f42f687cb0bd617fc3c6862d05f60bfc26d811f05520d3c3d5812d0ac20a3c105819f0e761f7423187e9077e12dc25c84d108ee0f3c16c88ac833f0a54215819e823f126439787430726213c39b85eb0f1a117c38d40ed89b61e9a02ec05d0e5e03b412584990d9903b6359849d0cf2047c39585ed0f961e042fb85470df218b4178840d01da0ca42458487063a0c7c11088c9079e05943bf40ed8e560174206872f0bd61e3437c82f104f209ec13e80ed043e0f240b281a50bca125439d84b70972230c3f441a58e5e1e3437c862d05e2069414940ed8e5609f413d840d0bda1f2c3c085f70a8e17ac2ff86f90c5a0bc41108869090a186c2bd8369099d0176395805d01d9047e39b8743109e1f1c1c684da81db0c6c2f687810e860c9c19483710d66213c39b82790bda1e0418d8885064e17ac2ff80ed099e048c2be40ed8bfe163437c82f1096e12e426c84e90ad616841bb8579053a06da02ec72b06360cc437285ed0f021d0c123832706520dc416586b31082213c39b805d0aaa231c33c405d863617b43c0832904f21c6c206873304e217cc29e85f709ee0a5404282fd05e20bec010805d057a0aec215835d0e76196412e825b01e603b408f824d08c60e94048847c8597091c24e83ab0cf21acc46382710e561d0c14a82fd05f6210442785550e6e09e438d805d057602dc1b242c782fe030c11841cb852a0bf417d843103950a560428696833f021434b819f060102be1b8880e810f02bc1184085895a1cfc04286cd0e86021c16382cb059a1bdc1c6841b094e17cc29e82090982111423c84630529117e37f8295892e1cea043c4ad0e7e082420d84a7010e1e7439986f90c5a0bc447084990e5d021e256824705960b3416384db0aee117a042c4ad0e7e106c25085eb0f12085411182cb010e021416682c70496096414a845f0cb21acc37b8841118e02dc2aa4195890621b20b1c16303290a5614a851b0e5d15de04282430aee12fa291c4490b0112b625684d589261b32256c4ad095f123c39d44ad8496082416582cd058e1014231882d0e86153437b82c50c0a055c39944ab81860cea254c2990e350ffe0818220875f05a42a0438b82721422177c18904550b960bb8918805705dc01581e4852b1b7c149c4950e7507fe03187cc83fb0fec2e041d9842a092c11241cb850e0ae20adc3950706007204ec1d9091e124c04e8085010e0bba04ec493013a07fc0b981cb03fa114c2268259003a04ac0acc38306dd027600c8243048204040ac815b03a2073c00e82ed095a12a404e41ff803209bc2488493058a004412381ff098212fc22284a909560a4c19782e908b6074412280fd07150a4e149829505721e4c04f82e483ff07fc12380190922124c1628395070600740e88245088603f4222838b84b207f40af86bb0d7a118c47785bb0bfe134435b839b0d71) (ReplayFast.packedGroup 6 0x1e042ff86e310561ba411b871b0636084415480a88423108c37182110dc1132e045834881f303e437580f90cfe07de0fb80190d710abe265867a832306bc33e40f981f21cbc3a682af09ae0642157c72f07ce0abc351472f81f21cbc46e86e68e5f1cbc33480f90e5e1a6407686a48e5f03e424c88f5099617ac2ff867d073619ac33d80bb0166173c42086cd848e1dfa265c0b90e110d8e0cf867a81f303e414d80f903a31a1405b80b10bc2006435f40f983a21a3407c84990dd107460e88669068702dc05887370b6d074607c81d10463126433e41d181f212640d7c63100321ada07cc4a30bd6163438d82f50736074419881b70bea16d42f687810bee14e42ff831b035e1024127824d0fe2096c1ba8373068623dc07c82310f510d0e1b9837508120a6417a839b036606c40b4816707da132c25b857b0ad22222173c3b5012a0982148c399112100f6249803c81c302dc05885d0807b038401e86eb052218bc35c40f78bfe03da148c67f03ef02dc058801e81ef16343c683350906121c267829107e5038607b80e10e9a0d0c0fb84970ed21eec18687268463119c45d40e181ee0384173823086971cbc3b584a30bd616343ac833b05321ca2173c3570e9d08c6070849906c606ee05c868681c303dc24b81bb0186038411883570e8a1d2c1cd87b90bd616342ff8195832a0cda118c36301da08c41cd867c8463128c2f5858d0cfa1cec19d41bb81ee00f424b81bb06960d5c3a2874b094617ac2ff867b0466180448687d2837703dc0dd823107360b9c33e423189321b320ddc0f7092e06ec3a580ed0d0506ee07b803d03760b9c1b184a30bd617fc3c6858d046602cc05d877f048e1f4c118859f0baa05fc14c8407115d0b9e1a1867a8377126405c836281ef03dc3b680f7092e1dac07b82e706961a1c3ac839b0376030c11b88210f7106ee01e834b046619643e982470f7217ac2ff84630e6503de07b81ba8e1b1d541cd82371042128a0ddc03d03761a1405880b70bc20a6c31786be83770b9c1a58497037619f4341874304ba08b633e839b094617d42da8792837700f4173834b0376091c08686e90636128c2f687810e550436119810d046106ee173834b0552125c0dd870d0e721d5425182ff087506ee01e82e700c60d2c11980b1016e08b43c887b1033206ec0b886a8845b00f417380b701620d2c3cd839b0baa18bc35b410d845a090c08681c48f37128c2f585ed0bfe1e0426784830e550fa60ce8089002a003400b85d507360c6c1f4879385fe0eca3c8c82b07ee127c2f585ff0eff118c26843e98b5e16cc2c685ff0f3a0cd426883e9093d1d0e0d784a28e570bfc1934717899a244423387168aab120426283f085cf0c8c24c836280c30a6438d403d807a0184173410b878a119c246810a85cf124c3af4061807a125c03082e6886b0c343ab42e78eda0d843b58729069a0c343ac4061807a125c03086a3069a0d841734417861a19d2030c03d00c107de3ab83590e8907c60fb81f080c3125c157806106b20d343dd87450e960c3438e42af882e1da2030c49700c2124c3b44061892e018420b8361055d105e26d82090aaa1d9446f80668817073422142af8646124c1b14061869a0d2c3b486bf0e4e136c3e3840b04120c2c231876508fa105c2ee403d807a0184343426984ba0eca0dbc26704d21c041cd833480c31cac01ec0f7092e00f433f84a30be614f42f687cb0d3a1d74204849d0dd61f9c24c803f0d720a1405c836300c2136c2e287c708c61d6c21a847d02d2216c3ec408d811a147201ec03d0cd200f424c8497036e0c8c1ab8823055e129a39dc683083f0a6433a41d1806600dc19d41b7893a0d8c154867b0cfa128c2f585f50b6a17b43e587810bfe163420f849d036d00f605c8499007a1a3424e84970dde1ba437381b78812017617f87f0807b126424e803d00320174123868909461ad42f5879d036d017612081d100ba07120dbc58d0a2217fc2b886b70e8606da07cc8850c4500f624c8497007a1a8434d84a30bd617fc344828501f22434315403d8932125c25185eb0f3a16342ff80f90eee00f439d82308eef095411881f70481018601c80608e77091c2b8873b036e00dc3a1c2f50e7f082420d88e08e771d5420487550412118c0ab41af835e17aa39bc0190d111cce268872f87361d622b6c5eb0945107e343867b0cd219c433b867d0cd60e6c38d829d0ad615b420f83b303960dc41b984d9109e12dc3408617117610541e0843907a11cae33c86f28e370e6c467471385ea1f5a384c6b50032180237cc243020220dc25784268ae317fc2c68267036e1c02288c033006e207c319443b8bea16d42f585ff0b1a0e6c09181b70f7e0ec425b84b9053a0b6446040a9853a15ac2b8856d0a22107c1d981cb06e6136425b88bb024610ec12780a90bc9107e18d825d0246219c44284b70af50c16273885104060982157c49d0cf619d433486710c2219dc1a1841f0cfa084617f839b0bea16d42fb85390bd617fc2c6821107620ecc182825f0262097409181b709a2188c15788a08dcb17f433546cd81da0d8a20bc7cb0f0205a420b44c389b6130a08fc44d023d1ace09883b28d2f11843fc46798d82006432cc0b1016e179a318c0b10c5b02dc2ea4601816202dc2f445fd89b61f1a2f7c451023d1706009801d0b81)) (q (ReplayFast.packedGroup 6 0x3620c7c2150f1217940ec818f0c4506be104846310b2098202ec05d035e10c410e41898312102424286de88630e6c1fec4910cf908760d7821d00ba08c6054830c835f06bc02e83fd0461102623184050fba06243cf877487fb0e6c1f4c4910eb108c60d7821d00ba02a411b41af80ba035c0d7870883131534302854f0a0e062420285550fb906be118805d01ae0e6c0d7849100b908c602e80d704620872054c24b015108c602e849107d2085412583fd045e0f0c058823087870bd417c872d0e361664268422f845e18ca118c24b08120f0c0b48411046209941358571100d0f0e00c83c28813006431643fd8d56186435886bb0d6e08c61258209082208c21f4c05d04960ff400c884f02fa0e541c1840701520fa2203c0ff0ef6006a1fec24b0152123c35e43f3816e0fa624785d087c702c41e1c0b70b950e7605b859e86d3125435e40a9815220b20bec84f07060e54035817d0292004a10ec05d007219b401c821c85df16e448b85b0843b1a9c1b480d682d70a5c27740a1819a089202ec05d0d0e017433d8685094617d42da85ed0f0217ac2ff87890ce20e3c050867d073605aa050c38f00ba19a434280e906620284108c4950d0505ae12582e109a20be40b54207896e13142c8416b8496133c08184d1090612dc25c8225038a07b41b883b107660c9416c82ef0b0103d60b580f481531534302877e80bb0e3c125803900ba081c34a868f0c2a1a64351869b09460e6c05480f70bd617d441e87890b1a17fc2da84b70c1e084426881ed0ff20bbc4744207843a14441c7805d03ee092c25185eb0f120b842fb85470ae21e742c587530e6a1cfa02ec5110cf2081c1c781f7066200e407484a30bee017424a854707c50e3e01c838f0cd90d2e353884106950e3e01c86c307171a9c1b4c01901620d2e05b85d886770dfc1c7430d891e1a0a177c13107150b86019803504550b2e45386fc846f123c3b5423191c2150c2c5422f806602bc2de41118fb20442116c019016e02c42db421d8eda081e35f81c50bde117a092c12504b107de26d85fd0e71079e13d87bf05c20f5a0dec0930a39067625e845906d1066636886d7061a1b22088c2790f960f5c42683d305c20dcc24083c107860e742bd84cd03da14b40c9410d88ba05fc1fa40f78662128c2f5858d0bfe15c438d812305ea0a7425b84b9087615ac1ba84d881eb09f41e940dd8bda1e04453870f09c102ee35d82790d5d02a61cd868b0d321a8c12584a3107a17ac24287890b1a17fc112871b07da1342050c4a300bb1024125805c80c3092c361405d8bee14e42f585ff0f1a1e240c486df05de1dd41ce83f3043a040c01982f908d6099c1cf80d90a16143c10d8505040e224a01ec1e7011100e624980390cfe07dc01cc05d0eda125c02e86870172017424c80a9046600f401c805f00c61bcc1a580c3033a022412b87d30cb100f602e84990eb200f4061839b094617ac2c682370e9d00f602e8499015208cc01e865901f6005c0cc87d3048e02842ca81bd0f221bba02ec49700ba1a1402e80a900c20374341839b094617ac2c685ff022208cc05980bb0b9e1b343e940dd80ba08c2030c05d0cf6037424c805d0d060fec24f85eb0b1a02a4119806100c619f41cd803d045a23ac11b40dd80ba1a1402e8499007e02a401e80dd01ea018c340828708620afa07ac683094617ac1198231073619d439d840701ed037602e8499007e02a4119803d0d0201840318431057e158414485cf01ba03ec096822c80c312ac33e405d815200f405c806101ea017414d864100c608cc2ca822f09b612fc25e890308bd017624c80a901ea018c119803d00ba1d2c38686ef018618f42ca405d894617ac07a83fb021a0b2c02e86e685970e6c2ff858d07d1043624c80a901ea018c374810d045e1be435b40f5893202a411980f50ed21c9c3ab874d0df60ff414c8279063603dc2c482ff064903d624c84a30bda1e0407a874b0eaa1f3c39240f5815208cc25185eb0b1a0fec165839b067603dc06182990dc203d408642cb893206bc3744061893200fc0548233007a018403180b109ae0b2c05c8499086a1d0a165c6410eca10c415f85610595135e3b18431057e158414485d0886b128c2f585ff0b1a02a421a86ed0862175c354443587360fa60548063021a0446061819480c302e424c84350932128c2f5858d0bea16d4030874b0eaa1c941cd84d680c3126425185eb0b1a02a408880f50dd21b9c03086e081eb017c01c82330fce022407a819c8223126425185eb0b1a02a4119803d0e860e6c19d80c3022203ea086c0a9046600f407d8143025a12643f3810d0eee091c1f487b6867708dc19d82990e3916563f380fb0eee16523a1c753038a0e0c1ca811f084d10d63b484350e4d12ae25185eb0b1a12aa0fac1f50d791ce625f82ed097a0e0c22686c6895719ec39d871a81ef163425580f68e6f02e433444d589aa02e420b86828153124c05487338cfe07de0fb86ea815302a4397c685016e02c42f086bf00320a6a054c0a90cd219e61a1868c815302a4288c6f301f319e434340a9903a144424c80f901d223740544511903a03e428880b90e57125c341451189321cac33d85110cf91cae38481af0a2317b43c0831b0e55135e17f8211863620c43df40a984461b9c2f5858d0a2206dc2fa85b50bda) (ReplayFast.packedGroup 6 0x8c048832d01b60ac428784fd00b102ee01c84a30bea16d408f85ed0f0217dc27b80bb0c9a1b3c09b80f30fbe150419381f7004611b40b286d4817700ec3f380bb0d321ad414287b7041e01a40e283950706094c2fd845103c102ee25185f50b6a047c2f687810bee13dc01c870f03ee02ec101813701e61f7c2a08327076e008c413832d08da223406d82b102ca142c2b18280840700e432481c5024b00641ca8383080e17042f18451039a20a205dc64b0d7604dc07987df0a820c9c011816508d900ee01c84a30bda1e040ba85f709ee06442fa85b50f0600ec323867b0cee04dc079804f05fe02ea072c4cd087215ea05dc137023e1c3c072403b8072128c2fb878300760bfc2f6878102ea17dc27b81910bea16d42a387830bd61e24454811f0176193c03086e7026e1c3c04a80e58a82205c18240bb823e22a40c880bb0496076404a818509ce03942fe858b02ea1d2438788170fb503960ba86b50e1e205c2a040bb8176039409283af0d9d00ee11182ff007507d625c8399099d00ee01c80bb0076199439e863f0e9a190414d83490116030c3b2804705de068e09b811f07660c141cd850d0346164c387880501b6151428c87de8347151c27b88ff01b61f7a061c29b00320af40be83950706101c2f0403b8072128c2f585f70bda17d42ff84f70f0216d40ab8191018622a4165803a818717d42da811f0bda1e042fb84f70c9e030c373419180661f7c306415789720e6413484ce807700e405d84a30bee17b42fa84f70f021f2c2da811f01ca04940b484150076063c1e983d7090e0b741928156831f09ec16c81578cb604dc1db403b882a05a425185f50b6a047c2fb85390bd617fc3ce82850fce00e40d3823d093207141ca8383080e00ec3158247012a055c21b84b70246109a0abc7a9040609344588156830710540b484a4824b1984061874881cb00640be81c5072a0e0c20385e30bd2030e2a087df064e059c0b0846c8177192c35a86bf094615042fb85ed0bea059c0b084f70f0216d43ef807f864e047c236407d885a0f7202dc1c70249014e02981828023004402d405d88c61e342ff88d6807300e4399405b885e08e402d403980fa06ec03e805d007202ec247826f0922135411c835900c610cc40582c1050601fa05dc07d017219ac0e285ef033d02962df804507aa0c9203ec51100fa017405d867b01ae0274300407f81ca01fc052890705f501f61c7805d0176063c02e80bb091e0e3c0d180c300fa035a061c03f049608e433e8683091a105c06180630866202c07d82c101460b8c072407d80ba02ec11c848f007e00e40c880630866202c16082e300fa03920c8c1f5040e064400c80b1073a08bc2c480b70f9e172a117c58d0e360a641f94207813a18c20fac49f0321068e24880ba831f035c1b0818f0346105c18641a38496123406a834d07360f0c18d8215045e0d840c88019016207d42d781a3016e098c2cf85cb06161e9411888e906e604e417e41a3885e11540bc817d03460f920fac01904960e6c3c4858d0bfe076438d84d107da0fca0c8c48f03e9063e1a68190817702ec0c6c2af0dcd062e22683dc81bb098406e83b6817702ec397411f873e1aca088c261076e07ac23940f784fa23243ca832c81bb07a4239400b801603640c587d081770e3c12584a30bd602ec2b880d103221ba2068c24b094617ac2ff82b50f120b842c6839b098a03dc1248139087502ee198838f01d202ec06e80d105fe092c25185eb0bfe0ad43c481d9118a0b842fa85b50bda1e042fb8783114e1c3c45980d90016143c0c58505012b04e41308095076d034625185f70a8e0bdc3ed40bb86620e3c25185eb0f12231412585ff056a076417085f50b6a17b43c085f70a8e1e0c3c6821500ba069c07480bb0552044435d86ab092a1af41fd83bf031a2324005831f01a222140c785e50272081c17341118bda1e043358739038a12ec1b887c307b502ee12584a30bd617fc15a878903b223142f68781023e1aec05d86ab0d5e104c44d811102da0a7a07bc4a30bd617fc2c6878904960e6c07b871b09a2040c1f68224801713ac00584e10a1e036403b80711166094425b87f885ef00840b686810dda006405885ca856b0be417b84d0853f092c25185eb0f120b842fa85b50ae617dc3c1829f073e04c4474429f81b2142c287850d09c215bc0c5818d053e139c11d82b481bb128c2f5878903b2231412584550fea053c2f5878905c217d42da85ed0f02130c1b8870f11660cb406c802701ba142a277c5470fb5050e23983b6823f047c335411188261f2c088411f838a0e0c1ca811f0d8d01f60a180b100f912ae0bb81710bb1127e21785d68313083448940a9849602a202ec05d0e6502a60c480a884630e6c47e405d84621cdc02e423189de127c02e84ab017219f41cd82308a9b1b1c42f86ba8a3b114416a44ab89560172277c491093d13161cd824b094620f42f585f5090a12dc25c87890b1a17fc2da8225049213441da81ed07d512ae01c80b90cd9127e02e81bb00ba02e4334803900ba02e4336849f0d0a185c4908680893f017405c86e4891b02bc30944319066188c266405d80ba10c4334446b89a2133c25c883285fb20cc207888705fa1df221dc4d1099e119424187a50c4510d643582608863017433c44098c46123210ec31b063e)))) (q (q (q (ReplayFast.packedGroup 6 0x45e04a810f872e0dba072c1371116047c07240a38ab216c405140a5814a0dd418483b6818b0404061809480e3219c15a81370412059c0b087970ab615742af85170a7a16d43ef80f300fe06ac1b883750982111406e8479018a01c2084c4930d4e085408284910d6d0376419843108d608141d688b4814b0a3c1308431073e21aa051c28f04c20a44435839f086211cc385403b826e1de43c080250442026c1ba860b0c1213dc2ba85b50fbe00ec079409b90ce0884402848502060dd4266839f106501c62758696808b002c01c86470c96035c00c84af008a091c46385e3106e242c0094045801600e4323864b01ae12bc0a98661014a1ecc09284bf0982055c2228451021e04242e08367025a05b40b2815f0c9618343288657008a0dd40388201041608140ee81c101ba180c30487810f9616d40c18117073e052c47483b50136028c32a847508661f540df827109660b0a0c1c6230f5220cc1e0843c81bb08141058201025a183432886570e06198c2148431022e0e7c0a5886b013616bc0df81b90f1208d40bf81d90c9901c61b3812d0c1a194432b82610aae15642ae858d0bfe1e0429e85f9065209c413c83cb0caa10fc431847f08f21364181883308c615ac08b8663053a052c38d809b04261972022c0dd051e098410580450c0618243c085b50e1e047c272404586ce17e419380450b6601c206ec5570ab217fc3c085f9064d029601c86470c96002c06b81530cc20374096815706e2049432484110149055e260845908a2170408081150263075c12240a584be04e4098860d0ca200942d885dd0c0602940ab846b1066239206ec0dd0015054e00c884f02fa0e541c184070bc502960c78309089211fc05285de81bb00e430686510cae124c32682150fb614fc2a285430f1217fc27a85b50ab60894433828f04c2082c43580dd073e050e1ba84308177082420882610ab21de43e5884680e3047c0a140258ef22452005c00b0e9e002c01c86670d0e1b0437987610e2a190c3a0876d026e128c2f585f70f121e0c27b87df01e6009410f802300e2092c11281db047607a2038c137094617dc27b80f30e2a190c3a080250046087c2f6878110ce1f7c2fa85b50bd6191436d8071049e09340728375022202ec265824d049e2144311850d0a5205bc002815301b60c6c2f24111804605a4027805502c221da072c023064e0cb41db846d056202440b083a480e31b6c25185ed0f0204dc2fb84f701e617d42da87830bd617fc3218715047601241ba87410c861c541478703092e1daa024c867026e0c9c08f84830221009625185ed0f02219c09b85f709ee03cc3ef85f50b6a151c2f585ff0b1a1f6c2a0822106ea121401280710306013c024861b10a203920d1c4b70f1217fc11284cd08ce064a07bc4b7049611a4266860b0f06154c40a826080170bfc00540c38a26145c2ff855b0b6610d204ac16d026e03cc06185570bfe17e404a40c3826e03cc3ef816d02ca098414780c30c1216d447483a500b203140d640c382da17e443580950b5d002e00580390cca1d343af81370536190431f87110d0a1afc061876501ee057c10185890b2601143c485ff0f0616cc0ab81a306921b6412580dd03b1068e03481490345080e0b681650ebe18fc388873d10ce1c3c19684e304f615ec21b81a388be071207bc00b0d0a1afc0618765007219943af874d026e18fc388873d01ee16242c980450bfe1e0c2a384f70b66055c3ed82210fbe03cc08f83b70766121410c80910736036c28688510223044426640f7826e18fc388873d064e209c19687c5100a120c3ab827d04f614fc2a285430bfe14642da855b01e6047c1db83b3012212543b489110e2e0e9412581a28017002c3a382ff01ed07de26881f5890612dc44a41b581e606d413040f78072197c25185f70dd617b43c084f70bd617fc3c486370e0a1c3c2a08327104e0cb4241831d004e03dc36981d9118a032c41e814f0b4903de35c867f0c7218dc38287310072197c1a4808b0bfa1d6c0b284e30b4e2144267887d063100ee0388024801700e425185ed0f0205d42fb84f7032217d42da85470f0617ac3c4803b0016191c33d86770cd604dc07987df052207d41b8837501ee1a0405d824b042a07643ed8261047623240f4c14f03d21f220fac4a30bee13dc33d813701e619dc2fa85b50bda1e042f585ff023e150419383b7104e0cb4011848301220ac433e83a5092a2444341400b85fe002a0f0c1f506f2168427484b7099e13341cf84690a0903de22a84c281a3053c3e440258916085c10c8329004a138426e850b0aca0a0415882ad076a1c6c42940bb894617d42da8137111617dc27b87df01e617b43c085470bd601c4464822102ca02ec127846d065202541e488f7098e179205dc4a30bee151c1108165119217d42da8137111613dc3ef80f30bda1e043c185eb0bfe08ec04a8483121211b204ac085065201641e484fb0bca12dc26c40718916085c10c8085065209f427084fb0a160164038887911ed002e01c84a30bda1e040ba85f709ee06442fa85b50f0617ac2ff8789023e055c05d824b03b2231404a80dd026e196c38780d103ee002a06ec11f01b9002e10a88a90cc203dc00540bb8072128c2fa85b5023e00ec2f687810bee13dc05d864f0dce108c09b80f30fbe1c3c2a087f1076e) (ReplayFast.packedGroup 6 0x98423e812f0266032c0b4816702c2087c06d85850a020c4c0c380550361036e2bf84e108960c7c08540d19216225a065c405041205ec0d98187009e01543ff40a98d4a124c3b580a90db503160fb87dc814b241440988d48147099c13583ee81370a642318403064211f423c83ef05ba0c3c1e287a880b7016c12240958646002a047c10110e101fe2cc810280eb0e54178407181ce098202cc48b1129014624184b7097201264418808808b0ad42184043885e11541ef4025885e062a005c00b004a1d3a01dc5570ab217fc3bc83fe801700ec1258025001600f624986da807700943b080390016009433384930db6085408283e8804b000c00580250496124c367402580061d1c01c865b023e1b3c01287450067033c24640258922002a010c55f0b6a155c2ff81cb03c20eca003c48109720f4c1e88449105d000e001800b000e092c24986d2800f00e4001865f00161ae406b80070ab2152c301867f095e124c3698215118a031c0658033025a04cc01083830202002409884c08043006431c87050e620e44203802505a21a7401086ac8067085431b87050e620a3c13085c5041600941b38383020217e4218884f110a200c31d84ef0b25009600c86390722101c012817705a1009600c86390722101c0a4806b05a1008e22881cd03bd001e3c087790016000c35c867f01ae12bc01c865f0c721c14398811f0da608543ed80070c16181c3c184f70aa614f428d88c5044a1d4406380cb029e008c096813304be00941b884c1109e11443ad839102da00241b7863500d20ea401e40258c6e1c143988327065a0c7401386ad09ba18d4293846502de22741e5847880470a3c13080f30416008c3e440078ef21f6c3c0867f095e18dc3828731000e1524462812d026604bc2a8851901de00941b884c108a20e440808131001100960118327065a120c18e84cd08ca20cc08882730749001e3bc87db0f0219fc25786370e0a031c00383710982213c228875b072205941b381010bf222141bb816d09d6168a003c78100320c9c003848300d6133c00f8397080e0e0c48040098706246a003c781004a0c9c0af84830292133c1c8839702b1000e001800b008a04dc01c80070c16180c304860709ee1e042da853d032203cc0ba824b01ae096c00440078006096c127824b0016011409b80d7007200cc2cb85150b6217740c887df01e6222c01d88510a1a001c004c0090085001e13380070e36036a004c247118e04dc01d888b05220934127824b0012006424985d9004205f402488f080770c4447b803b076d012628480490fc6218c2914049881e10441d240338006092c00580330087124c336403b86e2132423d84c08067000c125800b0066124c30e40338016035c0018247118e1e040ba824b006601d40048019095e124c2ec802100d600ec0af8149121620ea01dc78110ce1de4012822106e20dd424284890c361304120857b088a0704230843c8067035c12388c70f02219c126824f0496002400c803309261764010817d11e205943658781049a093c42885010a7622740e184e303060dd438740338f02219c3bc802504420dc41ba848509121304419824110ea11140e0843d0f51002624986a68007002c02281370006184433b86710012182c30186070f06151c27b85530a0e0a3c13087df01e60824105803302be087c011803b00a219b201dc261041219a40798041040208d424b81b5037e1a0c0bf842f08c624143404009826e19c433b8611001215642d882610522082c0524009826e19c433b86110ef21e04433803b0cda08542a480c70fb60024039820b062209842ab855b0abe1e2428b85b5044a03cc09a83b7029e010c1ba84e309c215ec29581a2801304dc2a480cb018e085443380710092155c2ad87890a2e0894079814f0046138c27587c909ba03dc293857b0ff200240b7403b892e1a0c2bc83fc801309ec19640038016011409b80d7021212bc08f80090006182c30186090c0e1e0c2a384f70aa61e042da828f04c21f7c0798175111608240478033043e008c01d805181a2089201dc13701e6222c43387df001201fc1b88375109e130436a84511076040408b40338fb600ea001c045026e047c004800b01ae0424257849d056a000c105831104c215642ad855d0abe1de43c085170a7a16d40ba88670fbe03cc09a83b700a2010c1b883750982111445a847f08c611842bd859b0c36108411081650796226c2714003856a04dc004800300b1002601985490c39000e09b82670006001c00482650d8a220410a8549019616242c9858f0f121e0c2a384f70a06089414782610fb603cc0bf81a9074a19cc100815f008206e418583f70565016615a813701460ad409b87790f02026c10f8071012a152406380cb0092155c2ad855f0f12145c2da822501e6053c01184e109d61f2427d80f700b21fe43f7404990ce0ad409b828f0286012204ac07110ce0ad409b80c50ab615742af85170b6a1f7c079807f06e20dd442784c10daa111422880dd10760e7c04a407f804601fc0728151029e081423281ee818b01c443382b5026e0a3c024837106ea213c26084310daa11441cf80c5107502560808094809304dc14782b500920c9c19685b90906009c27b84cd099e03cc230839f11720e92038c2b50412059c03887970f161ab208fc4930015)) (q (ReplayFast.packedGroup 6 0x2152065c031018f004437840318092004401881d10836100424b86a08093193c00886650092100406340498082025400886650ca2195c1d580350942032c2f585ed041608142ff878100be198c08484b70972194432b804882130eac267860d092a19741d185a880bf12842f687810bd617fc02f40f587f2072206fc2f3037900de01b871281af0e1419d40d1855212c2065c6470022199425085f70f06192c04a80a5871a0984096815680bf01443ee4031808200d4008809500be074425085eb0bee17b42ff87830a8e14e43e58031014a02a4053822d0cd102a605480c1871a02b600c884f07c502a614280fb0d020e241bd84550dee0734221849708dd029e0b480a704ca09ac1e940a5812a0044020803500be074425085f30a7a19ac344838d0412130422280a508f1029e1048261056a02541d5816911aa204411d8221090a122410c811b01ea02a2052c4630117125c35e405f802202541d586650c1a195c3238649041212842f585f70bfe1e0c2a3853904c2192c0a986610f662044110823b090a133408d814c806b091c12580350d8619b4463834b0c9900d60528041006a017c04584010137125c377408b8c9e19bc25185f30a7a17ac2ff878d0b1a02540a2838d049e093412d82330c421b74371849709321bbc374846308fa035c04d830310da1b841cb835d0779017e01a80a5048e010404a805f0802103406382330932125c01f88250d060d7403188c709ad017e1238095075612842f585ed0be61e343c0853d04b6041c0458233093220e424b80a7118e1f9c056836500bd02b6123890b011608cc24b85ff0f1a163408280c10d7a218c18d80d7112a21b2053c233092e20e424c81070cd61a0c33e80fb0fd21cec1ae80ac8117191c32588c71216210441b85e30b8200340bb845901160d2202fc1450c5e213c1a4805f00d2029c05b8631062e17442e586ff0b3d023e1c684c08117083c3de4035814a010404a808b094619bc2fb85ed0be60e3429c87cb0a7a1aa4346841b0412213c3768811006a082446a86210dc6093412588510a5a0342045c0a5048e010404586690d12242c065408b812a091c04784a10bee14e42f9853d0062041c06f808b021203ec48588c7020a21044278349001a172a084c25b102200d6048803481bf02541238107094217cc29e825b111e214429680de820f0e341c4837b0cd620dc37b40df848e037c07d890b020a20dc42784af0af904162a680750d7503ee34080f9909e19aa06fc4a104b617b43e585f70a72093412588d501a3203c0338162811f106c20686690d3e0e34121807510be023a065c837095e21c201ac80f08fd00c601880350c2a082420d81b0815b018c14282430282037c056810701120dac1b6883e814b0044332829b048e1a1435f88410aed010600880950756029432187150e821db406584a30bd617dc2f685ff0f0613dc3c080410156021602884cf10fa0212020c0110eda128c2fb86f309ee191404a824704961b6c34386c104ba20dc07980d1008201b41428349068a083c18a80a681ef086c11340ef89a2017424284b9044e0ccc18c40d788c6091c24084c707e20b1c0ca40c7892e198a060c4990d6d02ae099820b04c10296008809507561a9432187150e821db4104841b094217ac2fb85ed0bfe1e0c3c086f3014a0984065812f0266014404240a980fa04ec0c084e30a4101262418048814b190c3a0871509ee151c126824f01ee023643f825d10a222f4079861b02220882042c4cd099e11942d4407d80620232008c09501ca08dc04a80e50022029404280a9012a1ca436086870de605e4166807d08ae113c44b40a5815600440548085085e02541f3803f07561d64394835b09261b6c12580a5018e1f72055c0a901f2004404a80a9010a0f9c2178491007e0c8c333872906be12d4031880b01ae0b0414483bb01f602ac2f3809d018100460088491021202a4042842f0646118c201875906360a64190805d0a2616242ed885d065205d444282710e821b040bc83e507c211141f784790b92173410582050c0a0e8c2184011807a088c04280a9085e0aa41f383230cce1b040bc80110d21029630584f7019e029447980ee814b02943014085812a039404240c7842a092c08b88b6810b1bcc3b380f7046e04243a087150c86127423183f909261b6c10a810b010a22dc268860b0c0e04142a385530a0e088446482270fd2059406388ca810b12e425b8483042a0efc1fc846307ce1d0438a809507560e5c08b82bb0eb2021415480970a7e16242dd85db0442047c22483cd09be1674195411f879e11e423b827b0416160a04bc78900ba05ac11340858e520a94042833d012e162208bc2150a36152c3c081f4821708543ee860b0aa6146c1f4410584f2182c30185470f021f2c04281050fa90426125803c820b122c2e340f98472199a07bc0f90ccd039e22986c681bb0a8406e40a9812a02a4072c4d30589037625e84bf05da11341bd86f68153123c05440db82d2104410485310a6614d42ff87790f9623fc11084850912085c26680f509c61194169812f1149032e2888666814b1e043c7407188c608240658481096e12e41a484df09b2022c2e980a5030e140409781af024201c2052c405014a0fc422581268197118c2028209012a0eac3ee88610c16181c3c185390a7a) (ReplayFast.packedGroup 6 0x192c3238019016a02f42f14003800600c4011829a8007008c02080050646093c126806105361b7431086e30006128c1d5825b04ba108c2f585f70bda17cc2ff84f70f0214f40798051006a026a011c0230062008c00284a30be614f42f687810bee13dc2f585ff012a010419182470496093c126817510ba00b412d825d01e600ec353866d118e21042ec806b0956052430f82410486242c0e380fd1076022422c820f005500ee1d58107092e00ec420884f106e1dbc4478051006a1a0c31e88c7095100ee35886bd00a2100401ac46310da11f404885a8805b001401184a30bee13dc42e80e9064617b43c08175049a093c1258547093a08f401686cb011a1a2a016c0e9048e090401a82428047010400280e906460254008868500761afc1c68641003200b402385e100d6008c107820d01120d14024c0fd0229011e32080ff118e09140fc81cd068a096408a812b00da240415340238c8205dc035802303ba07940e38459068a0024153402d871a19041a4805d028e01a4107811501fe08fc05f802d0ca500ee020809500221a141c683ab00921a8c10486bf109e1d94023805f04c202ec2ac803b088e1de43c080590441017e00886a30412010404a8685071a001402486bf109e1d9431f87110e7a036c40880eb00be1b6430986270b15017e0088041012a1a141c6800500921a8c35f884f0eca104431f87110e7a170c13d864100e2125c3b440498496091c020800501d2004434286d90482090c02486bf00bb242c46386410692006441b820f0bc210ac015404984961b64123823d006b021c24b81f08063001425185ed0f0217dc27b885d1102001425185f70f0602ac2f585ff056a17b43c084f7012a0eac042400f8f1217fc066851a800b003c002855b0f3a128c0634005801e0104031800501161aa2002c041002200d404a83ab001e19bc378838d094217ac2f985ff0a7a0ad4354884f000a01cc03b8205051e119409d86dd0dda133423c851f10c60282002c095006a003c0248031002201041d5805f0de212842f582150f12184c02e866f0d520e3442781d90bfe0ad417085ed0dba1bbc376806f0416001406a84950dd101be04a8035001e00c4008804107561bc425085eb0f1217fc170866f071a023c130405d8bfe118c02e84d106660e5c3748347012d00c6018800f0d85018e02f800f0d190126327800f802202a427880a5012a0044020805f0152024c0a2838d00920fdc200840d08320d0c05686bd0d761abc082807500c6002400780b70b5605cc0cd806f013206e2024c041012602541c680a500fa004401a805f01520eac25085eb0bda1e242ff82e1056a028c1058205042a184c0ec80490162006442780b704c6172c002812101aa13442ea8463092a1742024c4a10bd61e2430985ff0092048406a84d10d6e118c1b44049894217ac3c485ff056a0b8403c85090a5e16b40248193029e1fda051c035012a0eac00880a900fa024c25085eb0bfe0ad42f9853d0bda1e043c48261018a028c03984650276133423c847d0a3e149425b84b905ba159c2c08377114d028e01a80950756004402080a9094217ac2ff807d0f120b841c6808f901e023a049c0110082017c05486690cd6024c200840d0d06028c340409380fa02540088041006a017c05484a30bd61e2433481d90c26085433583ab012608041058205014e03ec340838906f605e401186f6814f128c2f685eb0bfe19c43088677000a048406a84d10cfa118c10840058f9617fc002409380fa02540088041006a017c05484a30bd61e24334866b0be614f42ff878d0ce219dc1d58261018a024c34180a30d02218c05383ab094617cc29e85eb0bfe1e240628611011e037c222847d08ba03bc26040a5802202a4278864700be01f404a8011008200d405483ab0c96054c33085f10bd617b43c485ff042a184c0ec80a504160814060812101aa134432e8463092a198a060c7cb0bfe103432886570c1a001603c85090a0a14bc2d6850f009208740c98005029e055406c81e70811029604a8041006a191c052864a814f01cc232813b099a11e428f80a18972227a047c4a10bd617cc3c4853d018a037c23f407d806219b41c5864c80bf02541d580350082082403e80a1014e106c25085eb0bee17cc3c485ff00be1e0c29e82e104c2031406f847f088a023c33740a7818e01f610481a7012a0eac01a804100220284054841b094217ac2fb85ed0be61e242ff805f0f06151c29c87cb0a7a0b8415a8261018a037c03e847d08fe06cc22e84450196029c07080c101c203ec077c38906f6102c37b40e1811e19aa065c6470c96054c3d940c58232046c24282268153074433240a1808200c401a8011012a19b436c861d09460e3420d85eb0bee17b42ff87830a8e14e43e580a70701017e2ff878908ca061405040498f12118c07787dc806301240188041012a0eac01a86a90116017c04d40a3884a175a02fc6dd05361b8c02f408b85360fdc20685d70dd9012604a8011008200d4024803103a202a4062808b0c5e028c39540c5894217ac2ff85ed0f020eac23180c48153100420680a90115028e24b80e081270ad423187dd08fa11e405184d1096e12e416e8093023a13b2018c0cb09e2032c0188095006a010433786a90d1a0e3431084a3083617ac2fb85ed0bfe151c29c87cb014e))) (q (q (ReplayFast.packedGroup 6 0xcc002867a80670004343806301f10006125800080430d5c3b840018ada00cc1cd83310f1216342ff82e1036e1dcc09184d1020603540698483097212dc22e822509460cd40bf81ed0bea0a5c1f685730b6a005c1f583f7076201ac04080790076021427c852f05be0adc01080570002064a035c39b0bfe048c25185f50b6a12e43c482e1066216340db84d1096e1dcc06a8103044a07b41f58139076901a63e3884f00b721ec03140358a7a1e141eb803f08fd00c603780348013040448586b50dce0064018874f0ef609140e3805b001201ac089806900da17a401a85fb02562402004c009022a0e5412940318dce095c12a877b006a12743a78069033a12bc03e887b00de0022010c021006102160108622810700842804079804201e2040c02109fd01fe01087c880fb006c00e8013005901ee104853680ef018c1be4041827e0102039c3a7008101c619f804080df051c0204067871a0102032c3530081018e1c2804080bb0d3c02040218042001c39e84a30bd617fc03180510d950086005805d090200843dc405d880201743c685eb0f71018e12582b480bb0bd417c83ee808f083c1068034807f0b6413f803f0625010602080070ec2136c3d3867e808302543a34025839e0092006c00d008100f600682ce807300343124035801a0222016c00d003e178c16482cf05a200e40168034803f002c00f85e6805b0eac1a980d7008d007e00680030bd209b416885cf034a010426084a30bd61e243c6802d003e00f41a785d50b3e07cc2ec805d08aa16aa02ec5cb0dfe0142016c00d000617a416881a5093a0eac0e2402b860e00aa011c02d00450156114802280a712540114051892e008a00bc3f5004500561f3849a801b0174006864500aa088c041808104b2014c028400d802e003400a85ce80bb005c00680150f61009e0fe8027079d016605c85ce80ab187c040807b0106206c24b849300aa091c3228641002e005400680230b9e0164028838d0f32118c20084a70bd617fc26883970b560dbc257851c80b3020c040807b012a03b43db4055810201ec041881b002e005400685cf00f6020c04080030f6e1914029c083002e1e64120890b1206074c16a4051802e003400a8035800617a2014c0290c9d008e01a86ef0d7a1a0c05e80b50045012e28d87890ad9011e16a801d0026006c136832e807f15a42c34007893a001a01ec33f065d00ee19b833501aa00da015c04b04ee0ada014c6c30dd2146c10a86c2804b065c0ae402380321742010c5eb0bfe21d2008c003031a196a005c00b000e1a1435f805d0535002e015800789220084005801111a2001c1aa80230076092c0128033005219f2012c0250cfd00ee010800b0022001c1aa84930c3e19b41c9829b013a0102008c023001600f400880470ec100a61c98029013a0a6a014c0bd008200542ea4025853602740284011849600cc3ac400b8926004401186cf0e8a092c067803b01ca01541cd8024800f1244247802100a6002c01180e90926018c02c8323007e00a4003824b11e21b5c0b482950982082422280f4800f247c191806500420aa401182090f2e155c2ac855b0aba16342ff87cb0a6a14f415a80670af2048c0db81a10ec612dc451800680cf0ad438087550ea61f740b488a310c6001a032c5c50eba1d6c03384450f3219fa02cc69d0d360164345402986aa10b4014400b8016018e072805380221d3c37986c10d0e0064021c0bd016a179a014c287057e0ae404f802900c9008601080530086000c0ff40438042010c149800a80870a6c010805300061d341c284c1097e1afc0ad845108b20ee4153880d02021a12012c0af0a3601fc47140218922018c010807300a6008c03780710926123c021807d00661ae40bc884f004a067a021c6b7008605e4427828b004a0dfc213406f80c601cc029802300e20a6c24781e3092601f4037871f00661c82037c06f019e00cc3ae8613117e1bfa037c40f0ea21d5418584630d6e19f4257839309821114228877d021e109a031c06300a5017e22082448043124403980530046008402f869b00de1a7401984930d1501be00888d10d31017e0378077010a1c7c390803300bd021603b84f3026e212c1c9884f0d7101f60cc86d280ef134c06e402180e6014c010802280ab00443a3402180c6234419180550d261c6437a86290e461c7c390841d041205a41cd81370f2e1e1c027802080ab034402a869f0d2a1a3c34d869d073604dc18580c311d2221c46d85af0b7216c42c685ff0f061f2c09184d104c202ac240848308e20f4419b816501910156068820900aa01dc1c984c1088a13cc0978133026e1d443ad86370e0a05a440885310a6614d42ff87cb0bbe23e4434847904ea1194400846a80ef0154104884b0e0d01ce029824b0922124c07286d3091e0662038c0e500a501be008800b09a61f1c35a406381ca002a02fc4930d91017600c84ac80a7014c3b64059849600ca026c0cf0f121634026405380a612443ac82eb0ec1014e01d804786a21a1c360829b0c8a011a028c0b5017a007a026c3390a35011e00c838700830cbc01780b504d900ee008874e806b000c3a5402d819e1e24007810d0455008e14d8023015100ae001874c8047008c016802a80630134029402d807203940dd402b8046004401c80e50e9d008e32780110cb6) (ReplayFast.packedGroup 5 0x3c002404d80d20012023c0470009012e3fd8004808b06240024041833a001201fc2e5000900ee25780048033006400240398bf6001201bc1d5000900ce2288004806301b4002402f82ee0012013c171000900963e380048047071c0024021883e19f200bc063002e239c222845100fa0f3c1388036802f018c26040158836002a007c067109d00360208030800b1b0400186b5001a009c353800b0cd60e4c02a80050d5e008416d864b0d6e092c011400d8d6a012c01386a700161aec2f885eb0f12005425d800d08b6003c35782150cd60d0405c86b711a6192a006c00d0d12009c353800b12461aea006c00b0d7617c42fb86a90096005433584bb0bda1f2c2a3840d1206017c094824700961aa4013800b093a096443d801711f600340af8024802f009c353800b00ca01c432580230d6d0056005804b093a016c260400f801600cc00286bb106a17dc3c185eb0982116c1748015005e003a00ac0330c96009c3538215001620d42fb8547119211142f9853d08261aac185847708fe07ac3ed8165026e10fc03f87b4801f1adc01386a70c96033c2ff858d0f121aac30c845b049602ac16b8773001e08ac1d083a303da0112002c6a9002a1b0400580330c96009c353849d098212fc01f803b10f617ac002802f0d6d005614686c10066192c15480270d4e002c24e803f0bd617cc3c4853d0d52130422283d903f6005410a8016802b0aa400a813d00e201cc40680e30071005e01386a700a61adc15180cf1086005a01fc0f10015009e360804d0d76002c01386af106a17cc29e85ed0f9617ac3c6841300061ad43358799088a01441df84630fd20f3c1558476805f01c419740278d8200bc00186b50c96013435d800b0cd61e9c25185f70f0617cc29e8799081a0aa42228057015617b43e5849d10f601441df8463079e009c01f847680af111412d847908c60142026c0030d6a013433586c100ab11343cc404d80160f1c00186b50d52013412380510f72118c2f586c10bfe13441cb866b034a0dbc082404d80061ad4354824304820f1c360866b00ea0c04080854c805f00bc335404b8f4e19aa006c393001900ee22680e6806f0dfc1974033817219aa017c0e9005702e40084023842a012a002c0cf04961e242c68773072e0dbc000c0010c8e033c25185eb0f1217d42b985f70f061634308867104960134007822b0ee60a5c1f681ed07460e8401183f70156020c4198037005603da000c687006619a425185ed0f96000424e80050cf601dc03280b30cd619bc03484c10d021114017832f081a016413887e100a9001607480048067128c2fb85470066162c340403381d2)) (q (ReplayFast.packedGroup 3 0x2400540178e9e002c24e867b10f6010200ac027005e00b400080ff048a008c01b800d0229004e12082450252011c000803f01fe00b2008c00b093a004c00a84a10bee00043a481690a7217cc008874f041201ec40888a30082013c43d8077101e00d2009c00b0e9e12740038000801f00cc0094007804a21ec0074001800e1a142518687002e000c33d85ed0f9617ac3c680070d0a00743408001077e0fec43d80050fd201c402e8020802f000c25e8017097d00060288000803b1a1c001867b000e0132000c66d000e1a1402980010cf9006e001874e8027007400d8013003e178a00bc03306c5001600b8004801f) (q (ReplayFast.packedGroup 2 0xe4c25f887b002a00141df805100a6004a00ac07100ba1ba437086ff00a2004e03080288023006405a80bd00790036074802b0001002600086f30032010c00d400380060004373874f002e004434c8067002a0024018804b008a011c006804880131b9c3a780090032004434c803900fa00cc00940098dce) (ReplayFast.packedGroup 1 0x200240068003000a1e64008803b001d00160058009001a12740018001000e1bb42f885ed0f9617ac3c68789081a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1936598 : (runProg 6 (evenMask 217) (s1936598,get4 s1936598 0) p1936598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h30 h32 h44 h56 h58 h63 h74 h89 h90 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u26 Z1501 26) 30) 32)
  have u22 := (R u32 (R u30 (R u26 Z1511 26) 30) 32)
  have u14 := (R u32 (R u30 (R u26 Z1512 26) 30) 32)
  have u62 := (R u32 (R u30 (R u26 Z1513 26) 30) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1936598 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1182,(R u56 Z2652 56),Z3881⟩,⟨(R u71 Z327 71),Z1735,(R u57 Z2923 57),(R Z3974 u14 14)⟩,⟨Z635,(R u101 (R u71 Z2000 71) 101),Z3384,Z4087⟩,⟨Z918,Z2362,Z3670,Z918⟩⟩,⟨⟨Z35,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z2671,(R Z3907 u29 29)⟩,⟨(R u71 Z368 71),Z1799,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3994⟩,⟨(R u7 Z723 7),(R u57 Z2076 57),Z3471,Z4107⟩,⟨Z958,(R u63 Z2394 63),Z3746,Z958⟩⟩,⟨⟨Z141,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u101 Z2736 101),Z3934⟩,⟨(R (R u74 Z491 74) u90 90),Z1869,(R (R (R Z3209 u94 94) u122 122) u125 125),(R (R Z4015 u22 22) u62 62)⟩,⟨Z791,Z2251,Z3564,(R Z4128 u62 62)⟩,⟨Z1023,(R u57 Z2493 57),Z3780,Z1023⟩⟩,⟨⟨Z185,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u63 (R u56 Z2808 56) 63),Z3954⟩,⟨Z529,(R u37 Z1913 37),Z3319,(R Z4053 u29 29)⟩,⟨(R u26 Z866 26),Z2269,Z3619,(R Z4151 u62 62)⟩,⟨(R Z1126 u94 94),(R (R Z2591 u113 113) u122 122),Z3829,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u56 (R u32 Z1200 32) 56),Z2656,Z3885⟩,⟨(R u71 (R Z333 u69 69) 71),Z1754,(R u57 Z2927 57),(R Z3980 u22 22)⟩,⟨(R u74 Z679 74),(R u56 Z2025 56),Z3390,Z4091⟩,⟨Z926,Z2369,Z3707,Z926⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z1365 u28 28) u59 59),Z2682,Z3915⟩,⟨(R u1 Z401 1),Z1818,(R u123 Z3083 123),(R (R Z4001 u22 22) u29 29)⟩,⟨(R u71 Z745 71),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3491,(R Z4112 u62 62)⟩,⟨Z971,Z2421,Z3754,Z971⟩⟩,⟨⟨Z155,(R u32 Z1559 32),(R u56 Z2765 56),Z3940⟩,⟨Z497,(R u101 Z1890 101),(R u63 Z3231 63),Z4038⟩,⟨Z802,Z2257,Z3572,Z4134⟩,⟨Z1054,Z2551,Z3787,Z1054⟩⟩,⟨⟨Z287,(R u37 (R u1 Z1677 1) 37),(R u63 Z2821 63),(R Z3960 u14 14)⟩,⟨Z546,(R u101 Z1937 101),Z3324,(R Z4057 u29 29)⟩,⟨(R u26 Z879 26),(R u37 Z2278 37),Z3635,Z4159⟩,⟨(R u7 Z1135 7),Z2600,Z3854,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1232 u96 96) u120 120),(R u56 Z2660 56),(R Z3897 u14 14)⟩,⟨(R u7 Z341 7),Z1761,(R u123 (R u121 Z3028 121) 123),Z3986⟩,⟨(R u74 Z691 74),(R u56 Z2031 56),Z3430,Z4097⟩,⟨Z938,Z2373,Z3713,Z938⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1388 u89 89),Z2689,Z3922⟩,⟨(R u74 Z467 74),Z1831,(R u123 Z3088 123),(R Z4006 u22 22)⟩,⟨(R u32 Z768 32),Z2170,Z3508,Z4118⟩,⟨(R Z995 u28 28),(R (R Z2456 u44 44) u64 64),Z3759,(R Z995 u28 28)⟩⟩,⟨⟨Z159,(R u63 Z1571 63),Z2788,Z3946⟩,⟨Z505,(R u101 Z1899 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4042⟩,⟨(R u1 Z817 1),Z2261,Z3578,Z4140⟩,⟨Z1067,(R Z2563 u58 58),Z3803,Z1067⟩⟩,⟨⟨(R u7 Z304 7),Z1712,(R u56 Z2863 56),(R Z3966 u14 14)⟩,⟨(R (R Z571 u28 28) u44 44),Z1958,Z3333,(R Z4062 u29 29)⟩,⟨Z891,Z2329,Z3651,Z891⟩,⟨(R u71 Z1161 71),(R Z2616 u59 59),Z3861,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u26 Z1245 26) 57),(R u56 Z2664 56),(R Z3901 u22 22)⟩,⟨(R u71 Z363 71),Z1773,(R u123 (R u121 Z3041 121) 123),Z3990⟩,⟨(R u7 Z710 7),(R Z2061 u120 120),Z3437,Z4103⟩,⟨Z945,(R u63 Z2385 63),Z3719,Z945⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1440,(R u37 Z2703 37),Z3926⟩,⟨(R u74 Z479 74),Z1865,(R u63 (R u57 Z3117 57) 63),(R Z4010 u22 22)⟩,⟨(R u32 Z778 32),(R (R Z2194 u44 44) u59 59),Z3515,Z4122⟩,⟨Z1019,Z2467,Z3764,Z1019⟩⟩,⟨⟨Z164,(R (R Z1604 u96 96) u127 127),Z2799,Z3950⟩,⟨Z515,(R u37 Z1906 37),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4047⟩,⟨(R u65 Z843 65),Z2265,Z3615,(R Z4145 u62 62)⟩,⟨Z1115,Z2579,Z3823,Z1115⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1726,(R (R u56 Z2881 56) u64 64),(R Z3970 u14 14)⟩,⟨(R u74 Z588 74),(R u37 (R u7 Z1974 7) 37),Z3351,Z4082⟩,⟨Z903,(R (R Z2354 u14 14) u62 62),Z3663,Z903⟩,⟨(R u71 Z1169 71),(R u56 Z2648 56),Z3866,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u32 Z1187 32),(R u56 Z2653 56),Z3882⟩,⟨(R u71 Z328 71),Z1749,(R u57 Z2924 57),(R Z3975 u14 14)⟩,⟨Z637,Z2011,Z3385,Z4088⟩,⟨Z919,Z2365,Z3689,Z919⟩⟩,⟨⟨(R u1 Z38 1),Z1341,Z2676,(R Z3908 u29 29)⟩,⟨(R u71 Z369 71),Z1813,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3996⟩,⟨(R u71 Z733 71),Z2117,Z3472,Z4108⟩,⟨Z966,(R u63 Z2401 63),Z3749,Z966⟩⟩,⟨⟨Z152,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2748 u113 113) u125 125),(R Z3935 u62 62)⟩,⟨Z493,Z1870,(R (R Z3210 u94 94) u122 122),(R Z4034 u29 29)⟩,⟨Z795,Z2253,Z3566,(R Z4129 u62 62)⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),(R u57 Z2497 57),Z3782,(R (R (R Z1044 u5 5) u22 22) u29 29)⟩⟩,⟨⟨Z187,Z1659,(R u63 (R u56 Z2811 56) 63),Z3955⟩,⟨Z540,(R u101 Z1932 101),Z3321,(R Z4054 u29 29)⟩,⟨Z868,Z2270,Z3620,Z4153⟩,⟨(R Z1127 u94 94),(R (R Z2592 u113 113) u122 122),Z3830,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 (R u32 Z1202 32) 56),Z2657,Z3886⟩,⟨Z334,Z1755,(R u57 Z2928 57),Z3982⟩,⟨(R u74 Z683 74),(R u56 Z2028 56),Z3424,Z4092⟩,⟨Z928,Z2370,Z3708,Z928⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z1366 u28 28) u59 59),Z2683,Z3916⟩,⟨(R u74 (R u65 Z415 65) 74),Z1819,(R u123 Z3084 123),(R Z4003 u22 22)⟩,⟨(R u71 Z751 71),(R (R Z2142 u10 10) u58 58),Z3500,Z4115⟩,⟨Z986,Z2435,Z3756,Z986⟩⟩,⟨⟨Z156,(R u63 (R u32 Z1560 32) 63),(R (R Z2778 u22 22) u62 62),(R Z3941 u22 22)⟩,⟨Z499,(R u101 Z1895 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4039⟩,⟨(R Z809 u96 96),Z2258,Z3574,Z4135⟩,⟨Z1056,Z2557,Z3789,Z1056⟩⟩,⟨⟨Z290,(R u37 (R u1 Z1678 1) 37),(R u63 Z2824 63),(R (R Z3961 u14 14) u22 22)⟩,⟨Z551,(R u101 Z1938 101),Z3327,(R Z4058 u29 29)⟩,⟨Z880,(R u101 Z2311 101),Z3644,(R Z4160 u62 62)⟩,⟨(R u7 Z1139 7),Z2604,Z3858,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1233 u96 96) u120 120),Z2661,(R Z3898 u14 14)⟩,⟨(R u7 Z343 7),Z1762,(R u123 (R u121 Z3029 121) 123),Z3987⟩,⟨(R u74 Z696 74),Z2033,Z3432,Z4098⟩,⟨Z940,Z2374,Z3715,Z940⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1428,Z2693,Z3923⟩,⟨(R u74 Z470 74),(R Z1839 u44 44),Z3097,(R Z4007 u22 22)⟩,⟨(R u32 Z775 32),Z2188,Z3509,Z4119⟩,⟨(R Z996 u28 28),(R (R Z2458 u44 44) u64 64),Z3760,(R Z996 u28 28)⟩⟩,⟨⟨Z160,(R u63 Z1572 63),Z2796,Z3947⟩,⟨Z509,(R u101 Z1901 101),Z3302,Z4043⟩,⟨(R u1 Z821 1),Z2262,Z3579,Z4141⟩,⟨(R Z1072 u69 69),(R Z2565 u58 58),Z3810,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z305 7),Z1723,(R u56 Z2869 56),(R Z3967 u14 14)⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u37 (R u7 Z1962 7) 37),Z3335,(R (R Z4063 u29 29) u62 62)⟩,⟨Z894,Z2330,Z3656,Z894⟩,⟨(R u71 Z1163 71),(R Z2618 u59 59),Z3862,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1250 57),(R u56 Z2665 56),(R Z3902 u22 22)⟩,⟨(R u71 Z365 71),Z1787,(R (R u123 Z3050 123) u127 127),Z3991⟩,⟨(R u7 Z713 7),(R u57 Z2067 57),Z3439,Z4104⟩,⟨Z947,(R u63 Z2388 63),Z3722,Z947⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1442 u90 90) u96 96),(R u37 Z2712 37),Z3928⟩,⟨(R u74 Z481 74),Z1866,Z3198,(R Z4011 u22 22)⟩,⟨(R Z780 u14 14),(R (R Z2195 u44 44) u59 59),Z3519,Z4123⟩,⟨Z1020,Z2481,Z3775,Z1020⟩⟩,⟨⟨Z181,(R u32 (R u30 Z1608 30) 32),(R Z2802 u120 120),Z3951⟩,⟨Z519,(R u37 Z1907 37),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4048 u62 62)⟩,⟨(R u65 Z849 65),Z2266,Z3616,Z4147⟩,⟨Z1121,(R (R Z2588 u113 113) u122 122),Z3826,Z1121⟩⟩,⟨⟨(R u71 Z319 71),Z1729,(R (R u56 Z2883 56) u64 64),(R Z3971 u14 14)⟩,⟨Z597,(R u101 (R u71 Z1988 71) 101),Z3352,Z4084⟩,⟨Z906,Z2358,Z3665,Z906⟩,⟨(R u71 Z1171 71),Z2649,Z3868,(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 (R u32 Z1191 32) 56),(R u56 Z2654 56),Z3883⟩,⟨(R u71 Z331 71),Z1750,(R u57 Z2925 57),(R Z3977 u14 14)⟩,⟨Z644,Z2022,Z3386,Z4089⟩,⟨Z922,Z2367,Z3690,Z922⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1363 u28 28) u59 59),Z2677,Z3913⟩,⟨(R u71 Z370 71),Z1814,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z3997 u62 62)⟩,⟨(R u71 Z739 71),(R (R Z2138 u44 44) u58 58),Z3475,Z4109⟩,⟨Z969,Z2404,Z3752,Z969⟩⟩,⟨⟨Z153,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2753,(R Z3936 u62 62)⟩,⟨Z494,(R u37 (R Z1888 u5 5) 37),(R u63 Z3225 63),Z4036⟩,⟨Z797,Z2255,Z3569,Z4132⟩,⟨Z1050,(R u57 Z2499 57),Z3783,Z1050⟩⟩,⟨⟨Z188,(R u37 (R u1 Z1666 1) 37),(R u63 (R u56 Z2815 56) 63),Z3957⟩,⟨Z541,(R u101 Z1934 101),Z3322,(R Z4055 u29 29)⟩,⟨(R u26 Z873 26),Z2272,Z3632,Z4155⟩,⟨(R Z1128 u94 94),(R Z2593 u122 122),Z3833,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1209,(R u56 Z2658 56),Z3895⟩,⟨(R u7 Z339 7),Z1758,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3983 u29 29)⟩,⟨(R u74 Z685 74),Z2029,Z3425,Z4093⟩,⟨Z932,Z2371,Z3710,Z932⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u123 Z1385 123),Z2687,Z3918⟩,⟨(R u74 (R u65 Z418 65) 74),Z1822,(R u123 Z3085 123),(R Z4004 u22 22)⟩,⟨Z758,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3501,Z4116⟩,⟨(R Z992 u28 28),Z2437,Z3757,(R Z992 u28 28)⟩⟩,⟨⟨Z157,(R u63 (R u32 Z1562 32) 63),Z2784,Z3943⟩,⟨Z500,(R u101 Z1896 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4040⟩,⟨Z811,Z2259,Z3575,Z4137⟩,⟨Z1058,Z2560,Z3791,Z1058⟩⟩,⟨⟨Z293,(R u101 (R u65 Z1692 65) 101),(R (R Z2856 u120 120) u127 127),(R Z3963 u14 14)⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u101 Z1939 101),Z3328,(R Z4059 u29 29)⟩,⟨(R u26 Z884 26),(R u101 Z2317 101),Z3645,(R Z4165 u62 62)⟩,⟨(R u7 Z1148 7),Z2613,Z3859,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 (R u26 Z1239 26) 57),Z2662,Z3899⟩,⟨(R u7 Z344 7),Z1763,(R u123 (R u121 Z3039 121) 123),Z3988⟩,⟨(R Z702 u94 94),Z2052,Z3433,(R Z4099 u62 62)⟩,⟨Z943,Z2375,Z3716,Z943⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1429,(R Z2695 u120 120),Z3924⟩,⟨(R u74 Z473 74),(R Z1843 u44 44),(R Z3104 u122 122),(R Z4008 u22 22)⟩,⟨Z776,(R (R Z2191 u44 44) u59 59),Z3510,Z4120⟩,⟨Z1017,(R (R Z2460 u44 44) u64 64),Z3762,Z1017⟩⟩,⟨⟨Z161,Z1590,Z2797,Z3948⟩,⟨Z512,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4044⟩,⟨(R u1 Z827 1),Z2263,Z3613,Z4142⟩,⟨Z1108,(R Z2566 u58 58),Z3811,Z1108⟩⟩,⟨⟨(R u7 Z306 7),Z1724,(R u56 Z2878 56),(R Z3968 u14 14)⟩,⟨(R u74 Z574 74),(R u37 (R u7 Z1971 7) 37),Z3337,Z4079⟩,⟨Z897,Z2340,Z3658,Z897⟩,⟨(R u71 Z1165 71),(R Z2643 u113 113),Z3863,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1251 57),(R u56 Z2666 56),Z3905⟩,⟨(R u71 Z366 71),Z1788,Z3052,Z3992⟩,⟨(R u7 Z714 7),(R u57 Z2070 57),Z3469,Z4105⟩,⟨Z948,Z2389,Z3742,Z948⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1446 u90 90) u96 96),Z2722,Z3930⟩,⟨(R u74 Z484 74),Z1867,(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z4012 u22 22)⟩,⟨Z785,(R Z2218 u105 105),Z3540,Z4126⟩,⟨Z1021,Z2483,Z3776,Z1021⟩⟩,⟨⟨Z183,(R u32 (R u30 Z1609 30) 32),Z2806,Z3952⟩,⟨Z522,(R u37 Z1908 37),Z3317,(R Z4051 u29 29)⟩,⟨(R (R Z859 u89 89) u113 113),Z2267,Z3617,Z4148⟩,⟨(R Z1123 u94 94),(R (R Z2589 u113 113) u122 122),Z3827,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z320 71),Z1732,(R (R u56 Z2884 56) u64 64),(R Z3972 u14 14)⟩,⟨Z628,(R u101 (R u71 Z1997 71) 101),Z3355,Z4085⟩,⟨Z909,Z2359,Z3666,Z909⟩,⟨(R u71 Z1172 71),Z2650,Z3875,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1199 32),Z2655,Z3884⟩,⟨(R u71 Z332 71),Z1752,(R u57 Z2926 57),(R (R Z3978 u14 14) u62 62)⟩,⟨(R Z647 u69 69),(R u56 Z2023 56),Z3388,Z4090⟩,⟨Z924,Z2368,Z3691,Z924⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1364 u28 28) u59 59),Z2681,Z3914⟩,⟨Z386,Z1817,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z4000 u22 22)⟩,⟨(R u71 Z742 71),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3488,Z4111⟩,⟨Z970,Z2409,Z3753,Z970⟩⟩,⟨⟨Z154,Z1553,(R u56 Z2754 56),(R Z3939 u14 14)⟩,⟨Z496,(R u101 Z1889 101),(R u63 Z3227 63),Z4037⟩,⟨Z799,Z2256,Z3570,Z4133⟩,⟨Z1051,Z2541,Z3784,Z1051⟩⟩,⟨⟨Z189,(R u37 (R u1 Z1672 1) 37),(R u63 Z2817 63),(R Z3958 u62 62)⟩,⟨Z545,(R u101 Z1936 101),Z3323,(R Z4056 u29 29)⟩,⟨(R u26 Z878 26),Z2276,Z3633,(R Z4156 u62 62)⟩,⟨Z1129,Z2594,Z3835,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1220,(R u56 Z2659 56),Z3896⟩,⟨(R u7 Z340 7),Z1760,(R u123 (R u121 Z3027 121) 123),Z3985⟩,⟨(R u74 Z689 74),(R u56 Z2030 56),Z3427,Z4094⟩,⟨Z935,Z2372,Z3712,Z935⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u123 Z1386 123),Z2688,Z3920⟩,⟨(R u65 Z424 65),Z1825,(R u123 Z3086 123),(R Z4005 u22 22)⟩,⟨(R u32 Z764 32),(R (R Z2164 u105 105) u122 122),Z3505,Z4117⟩,⟨(R Z994 u28 28),Z2444,Z3758,(R Z994 u28 28)⟩⟩,⟨⟨Z158,(R u63 (R u32 Z1563 32) 63),Z2786,(R Z3944 u29 29)⟩,⟨Z503,(R u101 Z1898 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4041⟩,⟨(R u1 Z814 1),Z2260,Z3577,(R Z4138 u62 62)⟩,⟨Z1060,(R Z2562 u58 58),Z3795,Z1060⟩⟩,⟨⟨(R Z296 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R Z2857 u120 120) u127 127),(R (R Z3964 u14 14) u29 29)⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z1957,Z3331,(R Z4060 u29 29)⟩,⟨(R Z887 u22 22),(R (R Z2325 u105 105) u125 125),Z3647,(R Z887 u22 22)⟩,⟨Z1151,(R Z2615 u59 59),Z3860,Z1151⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 (R u26 Z1244 26) 57),Z2663,Z3900⟩,⟨(R u71 Z361 71),Z1765,(R u123 (R u121 Z3040 121) 123),Z3989⟩,⟨Z705,Z2055,Z3434,(R Z4100 u62 62)⟩,⟨Z944,Z2382,Z3718,Z944⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1430,Z2700,Z3925⟩,⟨(R u74 Z477 74),(R Z1844 u44 44),(R u63 (R u57 Z3116 57) 63),(R Z4009 u22 22)⟩,⟨(R u32 Z777 32),(R (R Z2193 u44 44) u59 59),Z3512,Z4121⟩,⟨Z1018,(R (R Z2461 u44 44) u64 64),Z3763,Z1018⟩⟩,⟨⟨Z162,Z1591,Z2798,Z3949⟩,⟨Z514,Z1905,(R (R Z3313 u96 96) u127 127),Z4045⟩,⟨(R u65 Z840 65),Z2264,Z3614,Z4144⟩,⟨Z1112,(R Z2567 u58 58),Z3816,Z1112⟩⟩,⟨⟨(R u7 Z314 7),Z1725,(R (R u56 Z2880 56) u64 64),(R Z3969 u14 14)⟩,⟨(R u74 Z576 74),(R u37 (R u7 Z1973 7) 37),Z3339,Z4080⟩,⟨Z902,(R (R Z2353 u14 14) u62 62),Z3661,Z902⟩,⟨(R u71 Z1167 71),Z2647,Z3864,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u30 (R u26 Z1293 26) 30),Z2667,Z3906⟩,⟨(R u71 Z367 71),Z1791,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3993⟩,⟨(R u7 Z722 7),(R u57 Z2074 57),Z3470,Z4106⟩,⟨Z952,(R u63 Z2392 63),Z3743,Z952⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1487,(R u101 Z2729 101),Z3933⟩,⟨(R (R u74 Z490 74) u90 90),Z1868,(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z4014 u22 22)⟩,⟨Z788,Z2250,Z3563,Z4127⟩,⟨Z1022,(R u57 Z2490 57),Z3778,Z1022⟩⟩,⟨⟨Z184,(R u32 (R u30 Z1620 30) 32),(R u56 Z2807 56),Z3953⟩,⟨Z525,(R u37 Z1910 37),Z3318,(R Z4052 u29 29)⟩,⟨Z864,Z2268,Z3618,Z4150⟩,⟨(R Z1124 u94 94),(R Z2590 u113 113),Z3828,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z321 71),Z1734,(R (R u56 Z2885 56) u64 64),(R Z3973 u14 14)⟩,⟨Z631,(R u101 (R u71 Z1999 71) 101),Z3382,Z4086⟩,⟨Z917,Z2361,Z3668,Z917⟩,⟨(R u71 Z1175 71),Z2651,Z3880,(R u71 Z1175 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1936598 ok1936598)
