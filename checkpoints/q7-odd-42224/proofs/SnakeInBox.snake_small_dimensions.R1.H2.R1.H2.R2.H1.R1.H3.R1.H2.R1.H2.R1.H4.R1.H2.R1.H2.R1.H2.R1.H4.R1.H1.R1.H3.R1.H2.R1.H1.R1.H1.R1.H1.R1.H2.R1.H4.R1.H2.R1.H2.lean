import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2294913 : Store4 := (node (node (node (node (node (lf 155653) (lf 26941055115281) (lf 139103053717661) (lf 3490133)) (node (lf 5435957257) (lf 11585104749883086422042) (lf 68727060930637) (lf 12885426183)) (node (lf 10404369013426501148690) (lf 44535120437257) (lf 69827243663455) (lf 139649252048936)) (node (lf 94569275629730) (lf 1531274456545771540) (lf 3195163) (lf 138551887888456))) (node (node (lf 319495) (lf 106114751733905) (lf 1843297) (lf 3408225)) (node (lf 46732801122323) (lf 139101174472885) (lf 69826572574767) (lf 16912539772)) (node (lf 2080595991) (lf 1925325) (lf 2072817) (lf 12080144436)) (node (lf 26940786647049) (lf 118761685827734) (lf 3260715) (lf 117661971955796))) (node (node (lf 756688309946753158) (lf 1387137825643986964) (lf 195720318058532) (lf 3391859)) (node (lf 98966516727957) (lf 21475369008) (lf 974931) (lf 131951596797976)) (node (lf 106113677861009) (lf 14832738501) (lf 3293443) (lf 117660227125306)) (node (lf 96218878664867) (lf 6376087579) (lf 3522871) (lf 138553901154406))) (node (node (lf 253969) (lf 1396180759026647062) (lf 7583899689) (lf 3408255)) (node (lf 1261021641035644936) (lf 117111747322053) (lf 8389615675) (lf 138548935098396)) (node (lf 29140078338083) (lf 62128917192777) (lf 3244303) (lf 139650862661696)) (node (lf 1433647) (lf 53332555767837) (lf 3227975) (lf 1433647)))) (node (node (node (lf 1327238) (lf 35737416572945) (lf 53332690034775) (lf 3424599)) (node (lf 11879456909) (lf 103366643761306) (lf 68726792233005) (lf 1695879)) (node (lf 1286173) (lf 972891882211819716) (lf 1720444884832075870) (lf 11543273516)) (node (lf 6912548903) (lf 120960776315076) (lf 3391773) (lf 14362001487))) (node (node (lf 1368199) (lf 3959857203) (lf 1585320401457348688) (lf 3539297)) (node (lf 46730922074117) (lf 139100905971885) (lf 110620845065368920025317422) (lf 92369177608216)) (node (lf 10805829783) (lf 128657491869900) (lf 16980385985) (lf 116560312827956)) (node (lf 792726454291169416) (lf 14564384981) (lf 3522861) (lf 138552693194836))) (node (node (lf 15944059559941) (lf 103915996881045) (lf 61029808136231) (lf 3252619)) (node (lf 1237015) (lf 21475369008) (lf 679987) (lf 94568469331996)) (node (lf 1335331) (lf 647239) (lf 3449251) (lf 138550948364346)) (node (lf 1417261) (lf 14832853147) (lf 3506491) (lf 139654889193596))) (node (node (lf 9961593105864873607174) (lf 101716973658265) (lf 7449960491) (lf 10200743943)) (node (lf 153933305774088) (lf 56630687899719) (lf 8255266875) (lf 102265856147496)) (node (lf 3020234789) (lf 132505178579145) (lf 3457297) (lf 15033172035)) (node (lf 7449468971) (lf 68725718556749) (lf 3195211) (lf 7449468971)))) (node (node (node (lf 1409392645) (lf 91882494582086001678942224) (lf 69825498701855) (lf 3277149)) (node (lf 1543675923) (lf 106115557187741) (lf 132507057627309) (lf 14362402902)) (node (lf 86322065875085) (lf 972891882211803272) (lf 140203706269886) (lf 117659287601196)) (node (lf 127004935774371) (lf 1761367) (lf 3309861) (lf 15435874383))) (node (node (lf 22541666164741) (lf 417827) (lf 1925351) (lf 3211631)) (node (lf 46732801122309) (lf 106115691405471) (lf 7584211053) (lf 105563317338136)) (node (lf 12819095707) (lf 5436448781) (lf 1144052859925168320) (lf 131953475846196)) (node (lf 1400875) (lf 15101272277) (lf 3391797) (lf 131955757547606))) (node (node (lf 9887797112474236461060) (lf 101167217803412) (lf 843849) (lf 3375485)) (node (lf 5838675991) (lf 581699) (lf 1040503) (lf 10469531676)) (node (lf 10699336765825203077155) (lf 1695943) (lf 3211529) (lf 12885549120)) (node (lf 90673421184014633310388236) (lf 53332555817045) (lf 3408193) (lf 90673421184014633310388236))) (node (node (lf 1302663) (lf 12953526441) (lf 16040943787) (lf 11274616839)) (node (lf 7969822186296669536392) (lf 963883583378350214) (lf 1711436586065690716) (lf 11274936360)) (node (lf 3557138469) (lf 5704933395) (lf 3227925) (lf 17046683715)) (node (lf 16040452267) (lf 105180088500219139439820828) (lf 3490125) (lf 16040452267)))) (node (node (node (lf 4630683653) (lf 106114751766697) (lf 105785658223678075989245982) (lf 3293535)) (node (lf 1220629) (lf 103916399599773) (lf 1957999) (lf 15436144742)) (node (lf 8117414157133615939732) (lf 876611) (lf 2089201) (lf 138550008840236)) (node (lf 2751782949) (lf 12618104422856248573974) (lf 3326247) (lf 16912449615))) (node (node (lf 40134926082057) (lf 1482805) (lf 892997) (lf 3342703)) (node (lf 99516339658901) (lf 140200551866527) (lf 7583965233) (lf 116558433779736)) (node (lf 106113677910169) (lf 7315628109) (lf 3227907) (lf 12482797626)) (node (lf 58827831877675) (lf 15101272217) (lf 3359031) (lf 131956428636256))) (node (node (lf 112711552966797) (lf 170432221560870) (lf 6912811049) (lf 3506557)) (node (lf 118208171548823) (lf 5704851525) (lf 1769656) (lf 117658213859356)) (node (lf 1400995) (lf 53331750395977) (lf 3244301) (lf 123158187999296)) (node (lf 130303739125901) (lf 51133398294557) (lf 3522881) (lf 130303739125901))) (node (node (lf 1187857) (lf 1531963) (lf 7315742765) (lf 12080021511)) (node (lf 32437673631771) (lf 44535120453701) (lf 208915598770268) (lf 123156577386536)) (node (lf 95119098552483) (lf 51132995624981) (lf 3408153) (lf 117661166649416)) (node (lf 35737416622125) (lf 139103053766813) (lf 3277139) (lf 35737416622125))))) (node (node (node (node (lf 548899) (lf 35737416605713) (lf 139103053652125) (lf 3539285)) (node (lf 5436219409) (lf 104466222637226) (lf 68727060930605) (lf 12886007872)) (node (lf 102815008792731) (lf 4899512329) (lf 14093884496544902529118) (lf 98967589650476)) (node (lf 1368103) (lf 1531270608053633044) (lf 3244315) (lf 139651399532616))) (node (node (lf 581639) (lf 132504104607913) (lf 53332690051153) (lf 3440993)) (node (lf 29139004497941) (lf 106115557073053) (lf 69826438324327) (lf 17046683655)) (node (lf 6375596059) (lf 1794255) (lf 2072801) (lf 109963242962996)) (node (lf 10920688686960707141640) (lf 999917878962077846) (lf 3309867) (lf 123159530176596))) (node (node (lf 900803498022609030) (lf 1387137825643986964) (lf 1892455) (lf 3424627)) (node (lf 116558702772373) (lf 2621505) (lf 974899) (lf 138548666662936)) (node (lf 8265006124671624773784) (lf 15906480325) (lf 3326211) (lf 123157785346106)) (node (lf 102816082665643) (lf 8255135771) (lf 3359035) (lf 139653412798566))) (node (node (lf 647185) (lf 106115288703145) (lf 1925227) (lf 3441023)) (node (lf 153933305790484) (lf 13691846853) (lf 8523833451) (lf 139648446742556)) (node (lf 3020202019) (lf 53331750363153) (lf 3260687) (lf 13422362691)) (node (lf 3288719399) (lf 68725987057741) (lf 3342663) (lf 3288719399)))) (node (node (node (lf 872488965) (lf 62126769446953) (lf 69825498701915) (lf 3490135)) (node (lf 10805715081) (lf 104466155389082) (lf 132507057873069) (lf 14227767303)) (node (lf 1279072873654468628) (lf 7969930299079227113608) (lf 1720444884563640414) (lf 109962706092076)) (node (lf 3154436131) (lf 120960776315028) (lf 3522845) (lf 14362992726))) (node (node (lf 1630343) (lf 3557187619) (lf 193520556818512) (lf 3391845)) (node (lf 46732801155093) (lf 139100905971869) (lf 8855513644349823500462) (lf 94568200896536)) (node (lf 12819112095) (lf 5436448837) (lf 1974497) (lf 117659824472116)) (node (lf 828755251310133384) (lf 15101272279) (lf 3178801) (lf 139652204838996))) (node (node (lf 24740152582149) (lf 846777897163456660) (lf 16040911047) (lf 3449251)) (node (lf 1677910035) (lf 12953575585) (lf 1666398940255895602) (lf 98966515908636)) (node (lf 2617548835) (lf 778319) (lf 3514795) (lf 139650460008506)) (node (lf 26941055131685) (lf 14967070875) (lf 3522875) (lf 26941055131685))) (node (node (lf 1187975) (lf 12416622761) (lf 13355992209000642732074) (lf 10201653272)) (node (lf 119307280490633) (lf 98531217785703672605851654) (lf 8255135803) (lf 105564391079976)) (node (lf 29139809902597) (lf 8855446076609906966672) (lf 3490065) (lf 15435874371)) (node (lf 7449468967) (lf 51132995575837) (lf 3244363) (lf 7449468967)))) (node (node (node (lf 2483134469) (lf 97318524526761) (lf 69825364451415) (lf 3211615)) (node (lf 1812111379) (lf 103916399665325) (lf 139104127393965) (lf 15033171975)) (node (lf 103914654638229) (lf 647245) (lf 2089213) (lf 123156845821996)) (node (lf 1384489) (lf 12618104422856248672326) (lf 3227943) (lf 15436734566))) (node (node (lf 40133852209157) (lf 417811) (lf 1892515) (lf 3260783)) (node (lf 83417800140907063963435012) (lf 140200686117039) (lf 62129856946225) (lf 10201096216)) (node (lf 14966579355) (lf 6241755205) (lf 3162371) (lf 138550545711156)) (node (lf 32438747504683) (lf 14564368585) (lf 3424565) (lf 138552827412566))) (node (node (lf 9887797121270329483268) (lf 103366241058964) (lf 843817) (lf 3391869)) (node (lf 5838659603) (lf 680003) (lf 974951) (lf 109961632350236)) (node (lf 11476967587) (lf 1827023) (lf 3326217) (lf 13893107776)) (node (lf 11068532859376786243596) (lf 68725987057755) (lf 3440961) (lf 11068532859376786243596))) (node (node (lf 1433735) (lf 12953526425) (lf 1941613) (lf 11275395112)) (node (lf 7969822190145161576584) (lf 1035941177416278150) (lf 208915598884972) (lf 13892911144)) (node (lf 3020201989) (lf 102157552558725185994768402) (lf 3211543) (lf 13422420040)) (node (lf 12819226791) (lf 105181121531399715726917660) (lf 3178833) (lf 12819226791)))) (node (node (node (lf 4630814725) (lf 97318390276241) (lf 140202699612375) (lf 3318163)) (node (lf 29138736029715) (lf 139100906021021) (lf 69826572574827) (lf 16107044871)) (node (lf 8117414157133615939724) (lf 12175328519692063703106) (lf 2089185) (lf 139649520484396)) (node (lf 26940786663433) (lf 122060287959238) (lf 3424553) (lf 16913129596))) (node (node (lf 79791760605864921497911300) (lf 29140480991253) (lf 892965) (lf 3457393)) (node (lf 117108525703317) (lf 1144019871287591070) (lf 13577312605488510795824) (lf 117657945423896)) (node (lf 106113677893785) (lf 100344827939109294114897932) (lf 3252619) (lf 109963645616186)) (node (lf 58827831894059) (lf 14564270233) (lf 3408183) (lf 138553498501216))) (node (node (lf 112160656195725) (lf 170432221560854) (lf 925769) (lf 3539325)) (node (lf 86871620378758) (lf 46734412128261) (lf 8523849851) (lf 123155772080156)) (node (lf 1351717) (lf 62128917192781) (lf 3326221) (lf 126456722931776)) (node (lf 6936768500368374268044) (lf 68725718605853) (lf 3547567) (lf 6936768500368374268044))) (node (node (lf 1140957193) (lf 1414162721943142426) (lf 68726792478765) (lf 12080701492)) (node (lf 32437539397651) (lf 5436416071) (lf 16980353213) (lf 126455112319016)) (node (lf 99517145063587) (lf 46734814781461) (lf 3424537) (lf 123158724870216)) (node (lf 35737416622121) (lf 123709890928797) (lf 3375445) (lf 35737416622121))))) (node (node (node (node (lf 9518817198302440767492) (lf 62126769446957) (lf 9298167940976811278492) (lf 3359063)) (node (lf 10035389090457605734408) (lf 104466222637210) (lf 8389501005) (lf 1105987)) (node (lf 120409073885339) (lf 12101424440460528091144) (lf 1720444884832141422) (lf 102266124582956)) (node (lf 2751782947) (lf 12544200348022960848916) (lf 3277083) (lf 14227767375))) (node (node (lf 1122439) (lf 8855301943827497320592) (lf 1585320401457348688) (lf 3490145)) (node (lf 46731190542357) (lf 139101174472861) (lf 69826438324271) (lf 17046757502)) (node (lf 6375596055) (lf 1925327) (lf 2072769) (lf 12080242740)) (node (lf 101716168335497) (lf 122060220711062) (lf 3326251) (lf 126458065109076))) (node (node (lf 900812294115631238) (lf 169328347742228) (lf 7449927719) (lf 3506547)) (node (lf 116560313385109) (lf 21475369008) (lf 1007699) (lf 139648178307096)) (node (lf 8265006124671624741008) (lf 15906480269) (lf 3350935) (lf 126456320278586)) (node (lf 102815948431523) (lf 104576584825608357357961242) (lf 3391803) (lf 138554572243056))) (node (node (lf 647199) (lf 106115288703129) (lf 7449976939) (lf 3506559)) (node (lf 1261021641035644936) (lf 14228750533) (lf 8523833435) (lf 94569274638376)) (node (lf 3557072931) (lf 62128917192721) (lf 3293455) (lf 14227767363)) (node (lf 7449485359) (lf 53332555702301) (lf 3424585) (lf 7449485359)))) (node (node (node (lf 2483101701) (lf 62125695639569) (lf 69825498701911) (lf 3539287)) (node (lf 11879456905) (lf 106115557187765) (lf 139104127639725) (lf 14228185172)) (node (lf 1279072873654419468) (lf 972888033719779464) (lf 17114718431) (lf 13892943916)) (node (lf 6912598055) (lf 118761551593620) (lf 3391779) (lf 15033172047))) (node (node (lf 1122313) (lf 3557187603) (lf 193520556802128) (lf 3424613)) (node (lf 29139004465157) (lf 139100905906333) (lf 9372026984762365821102) (lf 98966247473176)) (node (lf 14966595743) (lf 6241787981) (lf 1974465) (lf 123157382692916)) (node (lf 828759099802173576) (lf 14564384969) (lf 3309873) (lf 123159664394326))) (node (node (lf 24740957921293) (lf 103366442524836) (lf 130857387475110) (lf 3187075)) (node (lf 2080579607) (lf 7121298999747529801888) (lf 8523800679) (lf 102265050841116)) (node (lf 2885984291) (lf 909391) (lf 3547567) (lf 12885450816)) (node (lf 24741897609229) (lf 122060556427418) (lf 3350935) (lf 24741897609229))) (node (node (lf 1302673) (lf 12416622745) (lf 16040960235) (lf 10469212167)) (node (lf 7969714099905612644488) (lf 98531217821735768159698950) (lf 2072701) (lf 11274838056)) (node (lf 3557105701) (lf 5839167571) (lf 3178773) (lf 16107044931)) (node (lf 12819243183) (lf 68725718556701) (lf 3260747) (lf 12819243183)))) (node (node (node (lf 4630618117) (lf 132503030849709) (lf 69825364418591) (lf 3244383)) (node (lf 3422724115) (lf 103916399665309) (lf 1135039063399416012) (lf 15033491552)) (node (lf 121506572181645) (lf 745551) (lf 17114833121) (lf 126455380754476)) (node (lf 26940786663461) (lf 12618104422856248672278) (lf 3260711) (lf 16107044943))) (node (node (lf 22541666230281) (lf 3959840803) (lf 1925283) (lf 3285391)) (node (lf 83418980732527781374738436) (lf 140200686117023) (lf 7584210993) (lf 109961363914776)) (node (lf 14966579351) (lf 7315497029) (lf 3187075) (lf 139650057355316)) (node (lf 58827026571307) (lf 14564368537) (lf 3506485) (lf 139652339056726))) (node (node (lf 9887797121271134789636) (lf 3422871575) (lf 7584145481) (lf 3416479)) (node (lf 5838725143) (lf 1613893) (lf 974935) (lf 10469629980)) (node (lf 1351843) (lf 1958095) (lf 3178765) (lf 116561118134336)) (node (lf 95119232770189) (lf 53332555816989) (lf 3473729) (lf 95119232770189))) (node (node (lf 1433759) (lf 12416524441) (lf 68727060930667) (lf 11543085063)) (node (lf 7969822190145161560200) (lf 1035945575865442438) (lf 208915598884956) (lf 116559507521576)) (node (lf 3557072901) (lf 1744981) (lf 3277079) (lf 13893173320)) (node (lf 16040583343) (lf 139103053766869) (lf 3211601) (lf 16040583343)))) (node (node (node (lf 73735) (lf 132503030833321) (lf 8265145767599913156766) (lf 3342687)) (node (lf 46730922074131) (lf 106115557138605) (lf 62129856929839) (lf 16107233392)) (node (lf 8117414155484147122316) (lf 1695949) (lf 2089153) (lf 102266661453876)) (node (lf 3288670247) (lf 999917878962077846) (lf 3195179) (lf 17046683727))) (node (node (lf 92919001391241) (lf 169328347856932) (lf 565285) (lf 3482023)) (node (lf 117110136316053) (lf 1581121) (lf 1085498367919390896) (lf 123155503644696)) (node (lf 123705863938201) (lf 14027432133) (lf 3260675) (lf 12482895930)) (node (lf 10994736874783114616866) (lf 6376104027) (lf 3424567) (lf 139653010145376))) (node (node (lf 112161729937549) (lf 1396180759026647062) (lf 925737) (lf 3359103)) (node (lf 1253401) (lf 5704818693) (lf 8389615723) (lf 126454307012636)) (node (lf 24741763391523) (lf 53331750395921) (lf 3162383) (lf 131954281152576)) (node (lf 8707709976289488486564) (lf 53332555767885) (lf 3227973) (lf 8707709976289488486564))) (node (node (lf 5435957261) (lf 1414197357163462698) (lf 8389533805) (lf 12482723847)) (node (lf 50031738724379) (lf 44535120453641) (lf 139104060407996) (lf 131952670539816)) (node (lf 99517413499043) (lf 51132995510293) (lf 3490073) (lf 126457259802696)) (node (lf 62126769446959) (lf 139103053717709) (lf 3391829) (lf 62126769446959))))) (node (node (node (node (lf 1335431) (lf 62125695672337) (lf 1826911) (lf 3408215)) (node (lf 10805715085) (lf 855787295844155546) (lf 8389500973) (lf 13422878792)) (node (lf 119857371906203) (lf 110514274869385) (lf 1720444884832141406) (lf 105564659515436)) (node (lf 3154452519) (lf 1531274456545656852) (lf 3326235) (lf 14228774996))) (node (node (lf 1237127) (lf 434227) (lf 193520556818524) (lf 3514795)) (node (lf 29138736029701) (lf 103915996946589) (lf 69826438291503) (lf 85772107743256)) (node (lf 10805829787) (lf 1925339) (lf 16980517057) (lf 13893009460)) (node (lf 828759099802173604) (lf 119311441764553) (lf 3391789) (lf 131955623329876))) (node (node (lf 1155085) (lf 103916265447573) (lf 6912794663) (lf 3539315)) (node (lf 116560313417877) (lf 21475369008) (lf 1007667) (lf 92369446043676)) (node (lf 8265006124671490523280) (lf 663631) (lf 3416479) (lf 131953878499386)) (node (lf 129204227498147) (lf 14967087323) (lf 3440955) (lf 139654083887216))) (node (node (lf 647215) (lf 12953526453) (lf 7315742763) (lf 3539327)) (node (lf 153933305790472) (lf 1630279) (lf 8523833403) (lf 98967321215016)) (node (lf 29140078370853) (lf 101553901283135817486237712) (lf 3326223) (lf 14362001475)) (node (lf 3154468903) (lf 68725987057693) (lf 3162443) (lf 3154468903)))) (node (node (node (lf 4630585349) (lf 62126769446929) (lf 53332690001951) (lf 3359067)) (node (lf 11879587985) (lf 106115557187757) (lf 139104396091565) (lf 14362001415)) (node (lf 88521223397525) (lf 972891882211819656) (lf 17114587327) (lf 116559775957036)) (node (lf 88859811084653856798556166) (lf 120960574849172) (lf 3424547) (lf 15034081376))) (node (node (lf 22541129293829) (lf 483379) (lf 15101321425) (lf 3359083)) (node (lf 46732801187861) (lf 106115691405487) (lf 1974385) (lf 102264782405656)) (node (lf 10671579287) (lf 7315529805) (lf 1843393) (lf 126455917625396)) (node (lf 828759099802157192) (lf 14564384921) (lf 3375413) (lf 126458199326806))) (node (node (lf 24740957888517) (lf 103366442524820) (lf 925799) (lf 3219847)) (node (lf 47830836387863) (lf 565315) (lf 8523800663) (lf 105563585773596)) (node (lf 2886000675) (lf 1712335) (lf 3178761) (lf 109964048269376)) (node (lf 11068532859376786292772) (lf 1810525) (lf 3375425) (lf 11068532859376786292772))) (node (node (lf 1433745) (lf 106115288604825) (lf 1958123) (lf 10470088732)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 68727732019293) (lf 109962437656616)) (node (lf 29140078338053) (lf 6107603027) (lf 3195157) (lf 16912449603)) (node (lf 12819226795) (lf 68725718491165) (lf 3342667) (lf 12819226795)))) (node (node (node (lf 2483200005) (lf 106114751783081) (lf 105784551419033653416149022) (lf 3277151)) (node (lf 1812127763) (lf 139100906021045) (lf 1135037413930401964) (lf 15435874311)) (node (lf 6936696433977169445004) (lf 876623) (lf 17114833089) (lf 131952938975276)) (node (lf 22542605918217) (lf 12618104419007622332438) (lf 3309863) (lf 16107823216))) (node (node (lf 40133852274697) (lf 3959840787) (lf 15705358498) (lf 3309935)) (node (lf 83418980840616371454885892) (lf 140200551866543) (lf 62129856716849) (lf 10201194520)) (node (lf 106113677910173) (lf 5167947789) (lf 3195139) (lf 105565599039546)) (node (lf 32438613270563) (lf 15101272265) (lf 3522869) (lf 126458870415456))) (node (node (lf 95118293082253) (lf 170427658059798) (lf 7584145449) (lf 3441021)) (node (lf 84023517438318590189256710) (lf 46734412161093) (lf 1777849) (lf 116558702215196)) (node (lf 1368227) (lf 1712209) (lf 3195149) (lf 117660629778496)) (node (lf 130303739125925) (lf 68725718605909) (lf 3506497) (lf 130303739125925))) (node (node (lf 927837191354318982) (lf 864792845361676440) (lf 8389501035) (lf 11543830572)) (node (lf 1269787) (lf 1646665) (lf 1711436586065690716) (lf 117659019165736)) (node (lf 88253503491431971867082756) (lf 51132995625029) (lf 3375385) (lf 116561655005256)) (node (lf 1450033) (lf 121510733455517) (lf 3342673) (lf 1450033)))) (node (node (node (lf 188423) (lf 132503030833297) (lf 9371954918371161129118) (lf 3375457)) (node (lf 29139004465171) (lf 106115557138589) (lf 69826572574823) (lf 16912449543)) (node (lf 8117414157133615890572) (lf 1794253) (lf 17114734785) (lf 105565196386356)) (node (lf 2751782921) (lf 122060287959190) (lf 3244331) (lf 17047347326))) (node (node (lf 110512261243017) (lf 169328347856916) (lf 7315431461) (lf 3359091)) (node (lf 117110136348821) (lf 21475369008) (lf 1007735) (lf 126454038577176)) (node (lf 106113677893777) (lf 15906513101) (lf 3285391) (lf 116560715481146)) (node (lf 10994736881380318601250) (lf 6241869851) (lf 3506487) (lf 131956831289446))) (node (node (lf 139271) (lf 170432221462550) (lf 598057) (lf 3383707)) (node (lf 13745439023113) (lf 97926090784102505085681668) (lf 8389615707) (lf 131951865233436)) (node (lf 29139809902627) (lf 62127843418129) (lf 3211535) (lf 138551351017536)) (node (lf 8707709974640019669132) (lf 68725987057749) (lf 3211591) (lf 8707709974640019669132))) (node (node (lf 3288473609) (lf 1414197357163462682) (lf 7584194605) (lf 12483354682)) (node (lf 10404368998033204142098) (lf 5436416069) (lf 2089087) (lf 138549740404776)) (node (lf 99517413531813) (lf 1531274456545771588) (lf 3522841) (lf 131954818023496)) (node (lf 35737416605737) (lf 121510330736797) (lf 3424597) (lf 35737416605737))))))
set_option maxRecDepth 524288 in
private def p2294913 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8fc2d9c5b30b6a192c31386570c0210e61c08387098a10e427b45b78bb616dc3f8497986da0e024bbc69900110c26173830883eb136c0fa430985aa0c22110c0290056113210bc221042d25d6113881a92e713d44b8c4c506fd25be013800892db12fc27a496b83ea08fa4b4c0c9073d07d62d981f509e9259e0648965880e0e7a4b1c179038a076a4b0c4db0a0d177632485dc92bf0eec01f831092bb03441ca8609884e15262a4860892b7134c3e1465389aa1ed22a3c5470ca525661d5839e92af08fc4aac82b0701254e2ec82c292a313844a7c3e709e917be2f7831a929b24a44a5c80305852526055857c928f0a4c129494591fe039a2bec57d01d1250e11380d1128303842bec57d0c4e16d411f493f927224f647284f49277188c216493987be0e0249bc22f057e24d64018928926713141c04931819a032c3fd489782da225a497c2a7049924b6120892b89920e02494c0d109aa096a2bdc57b0c96188c4414895912a15f2493c47d09e515fe325857a8a9b15342bf49258ba20b0a2afc55f00d1248e05e824e924302fc127491f8ba616f447e47ef8a42148c3e387bd04160f843f782c88b37192c2cd491d814a242a48dc8510859246629187bc91070d8421645eb8bd60c6a417c883121d17f641785fc922f0ebc26c4915815e244e1f0890e9223082c164490f85b20e1a486c36d0f69242e01c80e8921302ac1c145ed8c2214fe18d853f0bd9241e06488a6920b061c12c49038c4e15f2480c0e311ff0afc3ffc7ff0af523f6269818904b123ee102848311f1230627084d1118213ca47cc4e111e923de00f802104b9211e26384c3108d23d642a84f28c0b02ac122456d8cbe1812299c28d049902d600280b50a6619342b6482d905a170a32ec65d0cbe16ba479c8010ca123c621980088bcf0bbc1cd45358a6a179c18d48ef893e103428443cb850a0f2c288446d89b613ca0fac64b0cad051e23684ad03ea07c41414143828601b40a348ed80fe0b1a475c1330796107a285c36d0729142628584bf0a1123a6273827c91cf130c2638506827b04ec09e875891cb195c2ffc64b0bfd238e268825a91c3201c12948df838a0a0a46ec4c709e9236e233844091b311cc27e43a585de0e9246bc5e906352356155824e91a708a412148d1856e0ae403b48cf82060a22466c1c50511232e05d88b88a8b0e8434842b18a8a17ba157c2af0561232620685068427084c03b48c784d202e412748c5890e13e241fc66b107d230e1e083bf0851230628382b590821942159c2b3056a01da45fc39f0d7522f64158382917707140ee48b988020e2a45bc435065122d6415824291670aa4458c17d04a521de0be88768b1319542c448af8a461bfa456c17f115708740d748a982fe21da3fcc2450b631fe42d848a785de0e82452c4db1147121c27948a187da227e27084f4913b131427a430d861a0b9244dc17f035d22661d984d8861b0c3c18682e106d5225e113824080b7076c0ee834500b50ac61588076912b189c32c489383da04ac03b4891869e0d44187458b8a9a162a10bc21700ed18ae32a862a911f05ec12645478a8e1884216488d84d20cf61dd84d885cb0c3c186833d05c915262a4862291170eec444c27309b1221e2b985818c9e16022d3c6550b4d221634e80088fbf1a0c3ef4883885a212642485fc91030f3c1c5487f82fe0942111c223043208743ae42238e0e088c38b487d8cf6002243dc7e10ba121e633b80088b3b15cc327859c90ef0aa412648758d1a1e1c03b48738d060022438c67f0011145628a87588b43161431a85a090df15242ff8386888b1114282486d844606b2316c5490c5a1102435c71f0a4a1cca434c7a30a361eaa2cac6350b29211e42382c090cf210430f486586820b8a431c00910c30554126485f81c616e62dc865f0aed2176034831b0abe193c2f4485b864e101242cc2d50719215e1fd838a90ab202c1644853884e21462eb86258c4e1892427c26d109b0ed426c484b884e194c424c6550c41211e4198504908b0b1c419c8330cb917062a685c090870f8421344fb89f6093a420c65f0cb920fe3ef824c907b0564004412f825e036a41dc40d084d20e633185bd8c9616f241bc663106b192c30448338cbe173a418c54d0b6d20be32a85788c7f132c27a863f105b197c328482b8a9616d2414c3ed09e9209e31f84ca904b01a401d855d0c9a153a411c0bf04a5208614a82528acf01a42a28566903f0f9c213481d82ce08f240dc17104791fbe3f78380903308a440bc16d047920561d7877890271fa432b454b8a961802408c229047d203e40582c2901b0b0c27a880b8ba2202632a8652900f05f4004480589a607fc0c482bf04b2200e2e788018cbe16e221bc155086d1ffe32585d28ffb0434085804f01f603e43fdc00500d214dc327855e8ff3151c2e882be8fef13041c0453b800a14e629d85388feb08a411e47f3844e08f23f8c227047d17662a685d88fdf17443f6c6550bf91fae002831b0a7219242f547e98a9216ca3f3c4e109e5150e00285450a851f9608282888fc716e412d47e18caa16c23efc17b00111f7637e87310fb709ac26c47d98e761cfc3ebc2d906fd1f560a980088fa7135406883968fa30fe420183288f9f035420783950992096a3e6c35b07ca10b21eac3d50812109a3e5c2050581) (q (ReplayFast.packedGroup 6 0x235c30ac9a1019a24c429d83630c2a10b421583d1082d235e11784d109ce23a413f8507036e0f0429c415d933205744cd89b111ae26ca4dac5250a461d624d9c6eb0a4a1bfa4d8c71913531494383499b8d8624ee29286b091af24ec46b47fd845e15dc2bc8801043e162412c899d021a061402687fc927715ec435893b0ebe099c26c493b8a4a148c289874d0ea21b3c3b08759014a0f844d4893b133603443ab49a989a200b41888801135212a2188c5fb0c3e0e1c21682d506ae0c424d4c035006208bc400821f04b226744d2c1851261266e117893b01d203242bb880111fa238c3ad493b81ca16e425448d787b21b3c3f7c5250dc115ee39b85250e910f66052857b0f021d7c297852d0f760f643e2457b814a149429185210e9e1d643ae83d987c215ec48542f78afe24ea13dc75d04ce1cc20d9c0a507c20e1c167842d068e007c0d9415d82ba26620c5c3e11075057613d815d0d921b3435386c70dc207fc11782c10b9e200449488fd0db21b7428989a50dc5057617b815d0dca1ba437886710dda1aa437f822f058602942e785d10ba6200410f85890fda15fc07180e9019a1fbc1ec81b3104a06dc0c5899a87b3013c1ec47ef809a0f6608683e10a461be20aec15d0d561b0c35783c38d6619a435b81ff045e0b042e785d71002087c4208625133a148c29086bd0d82144c1f087cd0d8a10b421384d109ce23a4208840b0a0a0d94234885c82bb02940a88705045e0b0c2e785d3100215fc49488fd01c61c44483871482a302940ff82c90ba615fc07480350062007407185d10fda173c10f81510ede1e643a481b3045e15920a8c0a503fe0b242e9857f01c603a401a8031003a17443f685a70b9e20040a883c3046206140ae43c38e7a1ce406581ff014a24c429d818702ba13241c083eb07b217ac0b481b508f2073a0aec0a504b2130426887ee82a302940ff82c90ba615fc07480350062038c2eb86250ba21fb42e7821f100208bc4ce83c3030a05740db81508787033406583c30a46235a1e1c0a507c210b41c38347059e24c213dc27b0d8e1b4c370852108c21b7a13dc9a90dca1ba437886710dda1bbc35482c3014a173c2e885d3043e1fb42bf80e301d200cc01b81b30292189a0d9c0cb014a08bc2a18931036609ec13e83c3098a13a41c083eb0bdd26a64d789a90d8526be05289aa935b1ffc07449ab8586173c2e885d31002087c2bf80e301d200c401c80350ec61dcc385873b133a08bc4988565830a05740db856493531aac35a81ff0582175c31285230d7a0f8429089a7885a0d8436049998e7e1ca44cc87a8934b12a44d1c0c911c5266638789990de926860c2815d0345266611780c30c7626643aa880508661e924cfc4d104b1267611781870366266e12c84bf04f926661508267049d265e37886ed0ff5235e3b4878d0d261fea346c1fd08ea2172344c5670c391a1610c826f059919be113864d047e1f842dd465f845608b429d43738816103429f8373104d195623e86fc8c9f0f24144464d844e096a325c22704b1192629d84850bd5191e11788048c8b13544cb46438d2a0022320c6a1001118f633580088c771a3400446358d220022319c66f001118be35280088c4f19cc004461b8d0e002230cc02b0011183e342800885eb0d4417a42f186a20bc2179c35105e51736344800880470d2401142eb86920baa011c2d100450bae16882ea8b3317342cc45878b9a161a2adc5cd0ab5154e2e6855280d3186c03440058c360012305c61b0c3114f631a853c8bf318d431945938c92164a2b8c6490ae1178632485e08bb7193c46b45378c9e14da2b7c64f0add155e32785568abb19342ae45a98bb616a22b5c64b0ad5054632581508bcb192c2f245698caa15a22b2c6550ac9171632a85c48677189c19d45618c4e15822f8c6270c15021631e80848b1f18f431d446b8cbe11aa1e2c65f0789132e32284ca8b1b191c265456b8c86132a2b4c641099511ae317846a878b183c1e243738bf20dca19dc5f1067505462c781508acb16340a840858ad202122b0c56b010901a62b280688abb157403445418ac201a2002c541000914f629e80048fdf144c3f74931803e24c23e7c4d50f9d0c6e1a6831a828f0d540a34825803a2092471c3ad114d12a611788e2831f00840c7437385a60dca1b3c34706cd10661a684a8882f0d2c20c42ed8696105a16fc2cf05bd00ee00e803a8047008c17642eb80460baa06bc01f01ad01160128044808300940204043804a010a1b5c34f06d5036e01380da89570d54255441f86a6107a256c355095910761a9841c91d70d4c475412f804e04ba4cbc36d01a20e522b1c56300d125ae1f6896a932b08b4115816b0a75264e0558810932303443a045378a6e00124c7c1b108e60772449c0990231172e44f80f70cb609fc2e1c5db0b95125618f83270929087e32f85c2811f023c4494215843e085403b48278cbe209a2f4c15500111696058853981fe001429c858286370c6c25485e90c9e18c2158c1bd06360ac42d2498d880e0e6a495c92b047d262e409824488271054209885c9313060c0d642f9884a0be41c947e38cbe1f8a4b5c0af12d5261e26d84f4930b060c12c43a385de0e8a4c1c47d09e1158e31a8562930314140c18499089925fe11388fc92fb1d0c3a5840d0e8125ee0578601844e) (ReplayFast.packedGroup 6 0x184185404180821ea24dbc7c1135f10cc32047f789ce141414081e908d218de03486370831010611786c300821b8405282c30b9e174c400857f125223f448587b30f821e041d687f680830a9c02084d712cb19040aec17d0499010615381c9045e1b0c3cd815d125223f43d987c112ca1f2428d85190f8a082c16385d30afe11843c082ef0fee026408f805700820c324b2c22f12521ecc0cec4d109520324273819d058e173c42089650a0d067611784d1033a09620aec8010b9e05743e4851912221f120aec15d0f7614ac2b2c45d0f8905762de866309a2139c28385051002173c2df89030b761714084822f0d861e6434f841108160b1c10481fb00d2158c2d18585135e0a0423481bd02921902023c04702ba159445fc6af0a46144c290874b0e8e134410582c70b9e2004420845708c21d1439d899b11ce101c4be8677875a179a2b2c6770d5a159428986c509ce134445f85bd0cc6148436085130d8a141424f89b38d7e10cc31e48bf8a421b0410585130d8a139c26884a90192211428986c50a461af42838407081a22fa4d8c8770c3519de29085130a46072433b85bb0b7e20042de85c51206173c33189b112221f1a4d8c22f0212134427385050a0e0d344d5841108160b1c10481fb04161a6c03485630b4616144d7828108d206f40a48884935f03fc04980cb01c526ae22e87b8934b24443d346778a42144c33b89a188ba1f1a33bc22f11fa24a425480c90a42117433b47fd86b6217233bc7b10f7e238c2fcc45f0efd151623481b3800a168c0de415d8366011e0ae8545008e1c1435781ff0a46144c290874b0e8e134416385cf1002210422b84610e8a1cec1d6899b12fa239a023c109045e011c35587fd0b39011e1178545008e0aac381859d0b9e2004494872b075a1c8c230811b8a421cc2023c22f0a2614844d085cf0baa200410f8841125217e408d80470e16118438b45f98f6a1f1c1d684610f05011e4ce822f11fa24a426884e7095223dc2828507019603340234545934a17e4013802b0cee19fc0ff822f0582173c40089290a89269608486ab0d5e07fc11782c10ffb173c40088410a461af428986c509a2139c25485070ffa0494206840b110f025c402c0ff110e035a2fcc5230a2614844d2822f0bf2268438187350e62173c0ff8801126e201425484610e561cbc06488e30e452696382874b0e8e07fc26882c70b9e200442084570e8a118439d899b11ce101c2f3897c933724a412d89a30e810df61be842c8bf30aac11789a10b9e174c2ea8801043e21042bf892911fa266c08d87b50f860bbc3fb8099023204bc475839c823708bc47e892909a2139c25488f704b2141428380c9019603340c380470e22238c38a4047869a139c08481ff0ffa23a407b83c10372046c07f80470b0a16042fc85630c26106401a808506ca0bb24cdc9a10b9e20044cd878308c21f1a4d0c59d12221c5a4cdc4e7045e0aac25489290192266c38887fd01ee224c4d5499b87422666179895d886618623fec1ff058209fc2e285d08b3b07fc160430b89a208bc25483d904b106ce0d9830b0d861ab42b2c4d710ee18f2185c30b0aca1b843a480a5045e0b0c2e785d3100215fc494890b0f6615ee1d687808acb159438e84d710ee21c22b2c4d70a46144c2b286cb10ee18ca2b2c22f0586173c2e885d30bae20043f6857f0c4a1592185c1c90e7e1d943c287a90dae08bc16185cf0bae148c28985211002087c42086250f461eac3d387cd09a2139c474825904fe14140f48469030a03f415841b38366072418586c30d5e1a9c11785230a26148435e86c50d821344273820b0582173c400821f108212a412c827f04fa14142838187030a03ec07c8469037a10342ce80d6861715ec3668749014a148c28985210e861d1c1f0820b058e17442e985d70fda15fc3128457070e242c074842d084e1d1416a873b005a0d5c4be82ef061515ee117857b0dc2144c29086e30dbe082c16385cf100224a447e84a90db21b7406488e308c21b4a2bdc22f014a0b0c2e785d3100215fc49488fd121615ec3d987c10f021fde48380e28af70b0c2e9857f045e173c40085d70c4a17443f685230a26159605280e901c600c401a856507c210b41c38347059e0f643fb82588acb1da43c687bd07b2267a1e1c967084d06ce39f86b90f5208bc16185cf100224a447e87a10f4a14843d385130f5612a406488e308c21dda0aec99902ba06cc37486c70dfe0f0c29286ea87871aa4052822f0586173c2e885d30bae20043f6857f0c4a24a407486f7075a0eac37786f907c210b41808386836705744cc81b30e321aac4d486c9014a26bc16183ad0ba61c442bf82ff81a2038a0d9c15d133206cc36186af0d4e0f0c49d41b3933206cc17f43d9830e269217fc3d90a4a26d428986cf07c20bfc3b083ad09a21d5c1b6856487b315ec370869f0ede1e6405283d9076e0eb43dd87b307c2135406887fd01c51596206895c85ff0f84052874f121615e42bf87ed0c460e1c17f842c836707fc4cd83b7075a06cc36689370db106ce0ff80a50592173c2e885d30bae087c3f6857f0c4a03a40718031006a03443a087ad045e15940d9499b83fe26bc366866d0daa1b44369822f00720b042e785d30bae200410f88410afe166c3128929133a1b641d586db1356039c04e80a9019a))) (q (ReplayFast.packedGroup 6 0x2a5e1138a96953b0b1c401864c95372144163487b815e0b2443d823e902f089c40b4a998fda0e023ecc7ed0fb12a5e05589c911ad2a56055866e923f123419445fd8bfa038a0d3c20b123e0b02046c15709b2069c0d583b3011a010a549c84111912a4640182c690cb21941c5482b905608fa547c58f0ba92a361d4839a951709ac54249ad814e1fe4164800d13592a260ba824094df24a45378644950f1344057866e950b05fc149824c878716d4481862507852a0e2638504950308c411985368c1318243224a7f90aa13e253ec57f0c4529ee23e84f894f305f431d4503899e10342814a7788fa05b427988130479298623e8a6090df02941f6886f114103962fe80e494eb05f43214a7384fe025c538c27d04fe119c07f85870bdd0dbe1b783d714be13d2537c5f10b7d29b61b683df09e2195c32c85ff0c4a0e0453480ab0e6929ae1ef886f09e129a61ef883a94cf08bc4ea8839125129960be887294c705f4442480d87be2032530c4e1041623d21e2c0fd078921be437865694bf195c2ff837e94bb1dec17787ac94b707fc47a4a59890e1c1252bc371070529562038960914713844514a53845e15a2528c2350ad1293e0f2831a920b08bc4824a4d845e292e066825a94931aac0ae863c948f2024522c4e1124d07060e081dc948711dc2794a41894a141251fc69b0eda217251ec209059128ee36f82a70e2d28e636d82a70e2528de40489268bdb033407343f18bda0fc251ac29f053a1b22090c12104fd28ce1a3834b084928c616982cf06fd27a64f48a1710b928be10286e4945b00dc07443d984b20f6412d4a2b813a1faa514c79b0651289e2038506891f123c2498797065128960a48870942304240614237846e0dc42b443f394220e0419983f2944708bc2b04a2187a2109a294c01f003a039a28bc5170a521ef228ac5150ec1287e196832b070d287615482ab0d91286e48185d70585209e2f78543046a209a50cc347069610aa308c35b07ba1092199c38106660e0a1f9c53f0c220fca50bc2d3059e0e0a50ac1fb0581284e09280e294230dbc1de8380878b0dbc1e8840b0789283e1a6834b0a0515861698826841b00d410683650ac128362738a0b8822141a502c4e70942141201cc0390dd21bd437f86a90dda19c437885250a46144c29086eb0df21c0437e8a050b292826459862690bf217c2544a078ad6198a502c4e709a208bc05283e10586173c2e885d71002087c42085890c4a096447485070a0a04343e6842d03d611a403e89c693bb1344068840d13b9165627384d1045e0b0c2e78801043e2104254825911d209fc4e985070a0a032c06681eb029e0f0407f818f0b2a1612501c5210df9280622d86ee93ff168c37b49fd889e1bea4fdc83113f305c412149f793aa20ce41982c2905f0d8441749f5876e13624f2c20b13c927ce21584b70a1127c606480e293df0dbc1e8838093db00b4074481990f608f22aac20b059217443f0881880a3074c0e78051037214d42aa49eb8ea60ca24f4c01f003a03924f3c45b0e7527962d8881087870f0c07149e382ce1fe24f0c4530e5d277e48e80a507c215e43f6890e8e4f1c9c19449b193621c2a4eec36d01c6276e1ca856d0aed27663f6838693af02941f0838093ab139c46449d389ce15ea4e8c503106e0e4a4e7c3d107ba17ba4e6c6250859246e0b486aa858b246c16248c9899e23222d1c3ad09b115ee266849f0a0900e601c85a30f521b0c2bd8748939715042f082ea939303444dec5b51206038a49dc45f0f0119de14f824e8af71d7c28e852d0f8a15ec3e487990ede24ec1178676927702ac11784e7137a16ec2df87e1120609040af816b127515ee435875f04ce08bc28e87c90a5a1f14273852f0f76134433b85bd0cc6141c20687b308c215ec26c4677925223f425487b30f82032447184610f01168e01c86770a4a1cda0dec0690ac6168c2c281bd01fe0a024e3c40b082221724e2c03501d124ee07480e3006a24c233bc0390cee24ea100c4530f6d0136100804d03a5270e29087b893830dc41c049bf8a4a144c3b04677845e14944da85130a421d743b084d109ce26fc2de866308c2141c282874f080e103424f87570cee1d6a4dfc92911fa12a43ab875b0192238c230874e937b13440c384a104b220e4282499d88ba1b02020c0ab117d00e601c80410f52067436148bf808e2042020c8bf044e01044ce89bd11ae207438749bd8fc217442ce82c1041626ee2908716933b1aac30ac59d0ba21f8440e4041844e010430a804711ae1b5c051823e91af02ac11f48938a421b7a30ac0410392089c08485130a4206743d589a509a2139c2e78801043e2104254864b11d209fc2838505019603340c3818508d20f042d0c0ff0b4206f20cec22702a302ac0304041844e1ae402086a7015e018611f80478fc22492020c227055a144c29086c50d82139c10582c10b9e174410f87e104fe08fc07b88928073011c3d486c30e921ccc02087190072054437040398d8608bc2ce85cf100224a43d9821f133a175c31285d30b3615fc42081ff0f321dbc34f87a9021206741d683ab0f021eec01c80e701d2032c05480610c290676361822f0b3a173c40089290f66174c2bf88d70f02067423087c9137314643e248d7845e24a447e87c10f660bbc1d080c901ce00b4172406191ae) (q (ReplayFast.packedGroup 6 0x39c58a8576881f2ad4207874101a22502207c8710dd209c439b83330e92103c4a080c9073e101c34687470a321d2c268893190662582346c8710dd20ccc3a482710e6e19f439c873d041e07f449889db15d21a32498c65b106224c24edc4f309f22b1426f83e310b924c643886e904d61c741138ab50e721cf411e823f002e28944984941956a21c437482710e6e09ac38e8227081e250404c838b079e276c2bc80e693b7089c19987490cfa1ce439e87e11012220427c84db09be1d2c28c8747041e1a36240868c881f21c43748ab506661d24066840f0e82276c138826b0e6e1c7411382c31292173c2e8873f10021f8440483a90c9a12fc44049db93b61d0c26c840f0e820eb439d83a90e7e2ad406680e70afe188c199874907be2c2c216841106c22bec3a549db8a5e14ac28d87370e8e1d2c1998749082b11f44cd440f962e132426a8ab5019a103c3a180e70aee15b41ca84151599103e20789db01cd2c5e55a80cd162e15dc0734b17956a2c564008928962714743a54b11877a0fc23fdc187030a1fea438c45310e12c3e2df890301cd220611f888109e919de04c80a50ced2c3623e8a7e96170f7c2134b099502157a583c3330e92136c27f8ab501a213541c8874312fa2a9646486670cca17042f88aa4960b2324073854d0ccd2c0e264839690cf141c433842696030ea409a47d986661d2439f83df101a0b0c26287d90ba121c6438874495ff0274054853695ef02fc42b4af5898e13ca55acab515ed2ae6570865b09e92ad655c874b15ea1ba455a873b0d5e2b74550871c95bb0624268864b15ba16ea57bcaf70e6e2ae43a583330e92134426d8af50dd21abc55a873b0e722a8438e8ae10cb6199c27984f50a0a258419c8465077a11f457ec81706361fa42e98a1495c3089c2ec88310b822b841604ab995722bee28c874695732bd455c4af987a613e257bc6af04e62ad419e873a95eb2ad439d86af15e709d419e4af184ea245a55ac6af08be1ba455a85190bc924be0bf892e956b2ad4577c27509b12bb62968aeb88fa1d1a55ac3330e920ebc1dc83b5156a1cfa574c3d315cf137c27a4ae5890213e2571c4f509e60ce41e985ea95c309640ca823c95bf174456ec7e1102d2b6e3f6837e95b3069c24f820b108d15262a48424910302644404ad7848a08f456ac0a70cbd1b3604c80a310ae1b32569c55f0a8214dc32f809b047d0bde17b80e895a3120c27c4acf87be255605589550cb6195c41885ff1255255605588dd09ea235c2628954959b146c3a54acb8762136233bc6770d992b2628e8736958b11d45624ac783fa1a3442e8ac589ba13ca561c4a1093621724cac245132a08fa560c36d127f0f7c49f4abf86da02ac49c4abd909613d23ffc2c30ffe039a55dc3a909b12a6654c8620957311743744ab78772136253dc65714f52ad63a0836d0e860f7c3a5897d09b6133c27a86510cae19642b685ff05f3189417c837e8a9315241c94ab3866611f43a44ab181320e2a557c38b079e13d2550c26d06792a3e153824e93a311f4236499b901e11b2477c0bd04a121c6219887089730d8421543338a421d1c19984b913361c7413588ee933714843a383330972266c357827511dd04d61d081350735266e2928737044e018419984d7013202ac051873f11721b32477c4610dd112e619985130e9614843a385250e6e148c3a189d10dd209d413586af0e3a1344477874112fa0344308842b09722a72477c33313a21ba4135871d044e144c3a585250e6e1344291874304ea1abc39d84d70a421d1c39e844f0e8a266c17785bb0b7e20042de88ef0fc2240c31285cf0cc61cfc1638aab0156083c4f98a8901d2104441249d18a4211743a348ef87422a3409ac13501b512de25b87fd09c61412428c56d106a187c33189f28bc316fc2de85f10cc62a82285c85108550cce289874b0a421d1c29287370a461d0c26c88ef066617842088611085612e428585cf058d184630f86291082176428484b5896a0b1a199c4d90a461484289874706662a3c4be43338a461d0c290874706b610ac26c85210e8e0ccc39f83b313cd0cce31087ed09b2148c29087470e862a3c3a0836d0c220ccc39d809907761abc4eb80ab0d9a235438e48ef89b2148c29085130e961d1c3a1840b11de10ac30f89d10e822a3e1d689e693a3139454948ef88160d84285873b0c3e0ecc510873e8bc3136429185250e6e1484289874b0e8e1d0c477873b07760eb41d986af0e8225f439f85e1093e274427185030cca17c432249d18cfa1ce439e85db13a210ac31485d91556157c10782c893a319f439c873d0a161ff42e78aaa8bc31cec1d9873f075a1d041b6867d0e721cf44e885eb0bc20bac557860d0ada176430f8aab0ffa10aa4e8c4cf09c6126c28189d10cce199417585d90c4a1784555842b06ca1502477c5210bcb116c3a3437d858e2a3c25d430586c2083c01b82c70ba6175c2bf85e50c4a03a41be83048c230f7416b86110bc721241bf450b86c21cec1d68741099e0ecc39f83bb0d5e0d9433e873d0ada2104557850b019e178c47782ea9553138c55445e38bc6159c2508508955f0eb41d987410e7e133c556c36d07252aae0fe82c69553139442e47fd86ca1ff2553c0d1154b24a4264839495470b0c2e7856d10822a861ca84c511912a7e26484c107b1) (ReplayFast.packedGroup 6 0x10345374027804e00ac1d042f180560bc2366c6cd0cc10ad626d8707114a0ad44644ae7901213e2566c32105c52b261b1842c957b0d8c2154ab587b62b8a1c9c40d119213141c94ab3911e1902021c361008525ce3f6880912e52196432838c80870f9c02144cd899a129c282473d87c21cf23efc7df04992abe4478642953305ec31a4a6982f621e252cc295049d29560bd862e908b0a5c019884513a9290e27389d5045e281a513c62d0cad28960bd88849417270c3dd49e782f6190a4edc7c50a261f1a4dac521110926463d489898a421e9a4bec7190a261c6a4acc755040a1c3a4aac75b040a1c524a0c941128714b429287c492831d74290875e913b1cec3b0889b8a321d7244ac52b0a5e1d72438c5b3048520d63ab852d0f61208e3aa85250f511f66439852d11091d1e4da87ba8e831344505855e8e7f0cac220473d9532109a39dc51d0a5a1f1a39cc7590a5a1ee2382c2a704951b3640488a484c308bc130468d840a1aaa0d7c03f035d13a62b1858510ba03fc274827e8cfb02ec12e467787da25e2306c0af01461ae22f6c3e71579179626d894e8b63009c47845718bc610922a3c2ef0899140e2628a27079912ce1538822848305b4116809b04810f6e26e8a4286670f6c573409f813e08fa09fc1650a7504de09f813700ed02de040842a8087151c27c403390e21ba455a80430066134405b827104d61cdc38e822705ce252c32642e781be018205bc3330e9202dc1738aed0e6d0b9e2048033016e1344199874909b6010c01688710dd21ce439e8801108225842828465096607dc16085d10fc21fb440484f506720ef429f86170a06060c0d5815b05ce1fcc38e42e790e21ba419982e70e91140e01984d100862ad4199874904be096406880cd01be13243a082ed12722aec39f44b380661344021802d10e21ba41998749035e06b40c1864b0e3a0b9e0bf8a58816f00cc1998749016e266c39b40b790e21ba4021802d016e07dc0d7815b06661d2401984db09e6196c4188651156a14bc1738abb0e7e1814259871d0e760c0e1d687da85cf1d0c19987490066136c27f8ab50e8225f406882e6816f0ccc3a4803309b613cc32c86250cb617640218ab505821cdc297852d0e861d1c346873f14d20f7c3a089550e3a19dc2d18a6b06061cea019c74b1592183401981f7008600b443886e9016e089c2b840b7929602dc28145718e3a09ac28c8747040a226c382450386661d2455a88710dd20b0c49485d10e821f842f2823f0e7e1c74207c3a90fb510262e782c2816f00cc40780b684bb0ea41c540b7956a010c06f809906661d240fb80b70e7e24a412d8741097e0ea455740e589ba11ec27940b7956a010c06f802d10e21ba4199874907be02ac27a871d097e09ac4c4825c8067010c55a83330e920b242e785d11002202428d874300661cfc1ef85e509ea237406f84bf04b500ce19987490a361d0c55a82c90bae18942e9857f0ba220242e7880100861ce439e837501ca0ea41d987410e76034401980e315f6034426a8ac506c212e4216840907ce0f8c2f58571153a24a411980b681cb146c3a183330e920b242e888090fc2173c400804310e21ba455a867d0e721cf426c851904d61d1c38e8ac5044e08f411f80170136037c23e88f509f212fc26f83e304ba17ac0a5853a80872ad402180e50e6e140c2f68741081e1cfc366871d044e16c446b440f8a0610841ba851b081e1d2a2f6cab501a2039439b80431289140e072873700862ad416485d30afe1f6439e873906661d2455a804301ca1cdc43886e90e860e44281873f07520b242e888090fc21364135871d044e08fc440809909b60e2c3a583cf0a322bac53f45038592175c31285d30afe174440483df161617b42168a7f09ea0cbc26d84dd09be14fc30b841685cf1344400856d10820e541cc850309920b9c24c825d0306112422687448fb32644073468d90e21ba4138889913cd039658988710dd214bc13880e50e7e2aec583874081cb14bc3a18ab506661d241ef851d0a5a1d2c3a384db01ca255438e40e5956a0ccc3a48677156603a444a84f080871a343a18043156a039438e822711ae1fa432b83330e9214ac28d874713a21d2a346c043156a039438e8333159e1d22072c0e50e82010c43886e904d6168c34686770e6e1b343a183750fb11b3643886e90cff09ac33f468d956a010c07287410d1a15e4074468d90e21ba413583330e9217943a1867f875613622f2c8090fda0f7c44e8938896714b42f240e580862ad4068868d0e6e12cc38e867701ca19dc1b683330e9224e429787428cef21c437482710cee2ad2306c51b0e8512ce055894280871cfc02187430a361d2c39f8743081f2b2c268873f0e860ec443886e9156a0ccc3a487390e7a09ac38e822700de1d04366866f047e03242d7895905d3210452a406f844e134426d80d1125219bc2dd85bd01462024331846d09ea258428283bd067211941f84043881e250439b8abb113214740fb8421156a1d0439d867f05e2034426a88710dd2037419987490e9625f417487450a5a1d1c58784b3072a132412e8183035a113421884ad00de010a259c4db0c0e20d4404866308da12cc28142e985d20e64306854d01cd2506207868d15761d02346cab501a21ffa207c8710dd22ad4135871d044e103c1d4874101a2)))) (q (q (ReplayFast.packedGroup 6 0x97c467c47d119d054626181510f51257e171851d0a2613442618a77113a1d7c26984d50eb61d5c23e8b230cb620c411f80990146257c12e4a7789ae12fc2618b4f14ed2d66177898c96af0f3c12e4b558cae249a53bc2e30a32135c28980dd167e1f142698a7716a3116c3c04a7792de1f0249fc4d1098212fc590875f127e1d52467c80f1645215e01987d183b6189a3c5c8cf0f750b8e26882e30e36215c13887610f161f243e8852b0f8e120c102885516451f4626887d10f17134442b82710ec20b8c38d85210f8e08140b8878a90af1344171871b0e0229dc0b3876103fe1e2a171c4d709a2130c17187c916a214ac3e3847d1646196c41888d7047e1eac04c80a310ae1b8a5a8c4d10fa31f2426b87d104e21d8425f84c30f7a2b3c3d58b4f808e203c44042e389a21f44138876109860b8c0a887aa85c713443e882710ec2134c3e184d709aa1ed406e8b0105de0b8c3718b4d81462d02171c2ad080213f41c4849305c51f463e88a7789a21c0425f84c30a4a1cec53b87c8929f12fc4a747d189a22d3438084d10f922d3c26887c90ec22d443de408d811a1f4210bc08d042d247e046891e8427023410941db811a076a09bc08d026d0ca6046832891a3023446842b3811a0aca157c08d055d01de046807696a702340ed800896a313443ce87710d4612fc0b68ad595aa24925a7c52b0eea1f1a5a6c4d10ec21c0426885210f8e082c0b6878a969702340ed887282af130425f83df02ad2d2604681db0c812d1e26a8756968b1f0c5a1c4330c5d2cfe26a87b2967b02ac0714a9381c6259c25c49eb886618ea49fc0ab127d267e22d877692df0bbc09a41f583ea08f24afc6cf12130fdc1ff843113d52396290875c919f1dd43dc45b18b62238a410c4331109206622f87788f3f11744e1479b8866190a3cbc7bb07561eca3c9c7af04ba1e923c7c58501fd1e2e261878790320b223bac4bf098629da196c427065a10aa3a9c7b304ba1ea21d3c433074e25bc453470d85b22422379c2751099178620685e08d0b0ebc1cd45cd89ce09fa2c8c00d10490cfe09d868482ef034454a408d811a0cfa002c0050b2205da25ec26b04a1125e23e8b2286ab11cc0e840ad815a09121a9cb170cbe028411f4351845229da1a7c36d081a1cf2046c44f01190c9616385cf100215b44e3415785b211f41bf88e509e10236192835106a6135c04681570f2e0d3c1aa84bd03ee14643cf85210f36136c295878f0b9a1d4c24b82c68b9b14b43cb43258f2e0c942968752864b055c3cb834f06aa0c9425e81f7043a148428c870d0f3623343cf43258f2e0c9437987970a5614643c7879f09b6117c3ba8899101a1e1a24bca930b9d122e14b824e868b02fc41041d583aa045a1a1c18904ad0c8e117899e82af11cc3cb832302ae123c24585190f3e14b44cd8752867f1e4c21985cc864b14843cd431d844e267a0abc157064a0c7424b41578a421e5a081c297116d0316160880b08d9023e133824c811b0e6c3c5408b88662cf40458525089e1d6a045cb3d0866022c22787928117022c21a8b3e81170a6c46784030a4613f41a28343067e055c0aa815905060a24081808b0712135c1da808c81170af45a1800712be031408f8145011e022a5a1c44f08b61df25a0c22700c12cfe14d8329020a05641444b3d886624b622787c0919f0a5445b48cd8582202c45248b784d6223a12fc7a70e621b0456787b884af097c2618256843702ac1ef84f10cb6195c41885ff12590856267872a842722dc0e288cd0532084c467821484270a6446681c5116e086c48f856504252cee400884109222ce64b38506919f247c245421b838a22dc14c821484271bfc467800712c6086c1094b378dfa05b43984b358e62082c37341db8532076c46f4b318df2082c3dc421582aa077a0edc1db000e2cc4098821503da01dc10d843316552cce26d88c89663071414c8288965f1be43968b250eb1076e45b81c5053205540ed48b7919a22da596c75d0e9e11543ad491f8926247a45bc059116d12ce0be84b28af71cc42bd872e965727f4229845d0f7d27f64fe86fc965311742fc47f981461fe2593c3af07760bc2592cadf05812c8e25f84f296431d8428d875880bb046408e808700b9216e190885a815b02b432f48cd853204144664b1f813a270258ec7e90cae229227bc3df09ed234e01a80e689ef121c0b884e111a6204c27b4b1b890a0f8c27c4ad58fc22024122823d15aa2ad258cc3e7081a219a58bc16b02be14ea584c49b07e528a647388fc8b73039c2dc825e8117022c0d4449189a21932245c491091628a21b9c56106e512de1a384b687e7285c1f94aa3899e2a8a425c3df09b613d4206884a86e70d2c1b94ac7841e2b1a1f9c34b07e52a8e2068aa2811b05540464ac3803a2c22521c4cf1485140e26085028727133c1c94aa7869a2b0a3fec3470ff91fee01087fa953f0b4c54f49c789aa2a9a209c34b082522461a589c6861b22441864a3f8f2a28fa4cbc193007113ae338899686df137c1b743c589d60f12130c4d104c106be13a81ae8e73225439c4b15817e18ea28bc0b90c79123e246848e8a2b145c28a42f580560bd2179c02b05e52bb614f8aec961300d40188b08962724a4587c5c10b19192e4a5864a960f05f43174afb952e168c3da4aed84d62bae447862e95d3) (q (ReplayFast.packedGroup 6 0xf8453c876f0f661e04206836d10861164433861f0c52188427184e5108217643f68509058e293c1bf4b6397361b8436c8bb30da52d561dd83af16aa2d8c1f082c30bae1894421840d0ef2220c5394b5f815e1fc2527c20b05ae293a5aac3bb08be1b4a53cc80f130d25c64b885049033007c01082568bc70ed408484d70bc61be43ac87a3075e1eb41b688190f762ee439680b9049e28e4466c1ff119920661dd8bc10df1178e1dd83af0bc61bbc37a86f717662d7a2f1c3bb075e135c40c87550eae1d3c1b6840d14f21d7c1ef85e295b72b6c3104a798776135c5aa881987760ebc5e1881901722ef45e287a9166629e43334bc5978a2ef63d087b309b60f7c12782a709ea1c445dacbbd0cb5206640c8bc5176a1ca25e2c84b12752f0e1dd8bc18a422ca247bc01f0bc223da5dfc7d10dc92ef62ec859c94f317642ce870f054e29e41254ab989b60f7c55c4bbb82560aea5dcc22709b62b842c64b99820a2e625dbc45f0dd52ed63d48ae10cce2cca5d9c40d07be0be45994bb18e0e29965328252975f0db45214bad830e0c6a514c801108228a217ac15b0fe90b9617a82e4975711443bd4ba988fa1ee25d3c84b0ead2e9616185cf0ba221043f088e704792e8e5d087c08e3b1c744ea872a97271c541eac1db12ed02b65c9872e813f02b4116809e865b0cb41ea885c9743203c2f24b9f852e0932510c40b14412b9e23e8ae6973b11443bf40b5802e02d20bdc17b0c75133628284cd094622425cdc3b50dad24ae3f087ed125520760ff881c97330fe408c4b978a0a142426d840d0f6525e61f080af12f12e563128882972710cc43e40ad962e02b25c8cb8d0e852e3e3898b8d83b6190a5c5c427065a0f442ed49cb93962ab62068aac93970d244e543fd970e1c3a1c9c8410ada0b441c98766815b02b411e43f587ea0ff25c4c7b313aa1d225c3c1db0c7517b620685ec970b10341b6884b0dc21e041f085e385b2178c2134b818f522dfe26d8b1896f72ca437a4b75886606025b9c8a50e1d20d63d987a9106a1b825b0c6f70dea1b1c41ac40d10692d7e5a386fe96bb148422d87b896b72d4c3894adb85b22b6a17cc36d0cc219943f685f105f12d563a7852108c21d725a7c6ef168f148422d86fc9687126c4e7481d8582173c2e888410fc2239c40e4b3f8e22076c31a4a738a421ec22f6c4db0bd920d61b6883493c707fc4f1409589b60f7c27a865b10621944420823d048a025411580b10a6e157c2088960933f139c114827f043e1022090c12114e5133e3d584cf0f4108560a882150e6920d6057873c87fb0ff421883288f17084c31a4497883614420abc4d10f9105460a884970a3a1e2c292852d0a5e0af44cf8157075e0ea43608b3f0d85055e5ba88cf12be0eec1da8b5d099e1e8441a81570ef1267e4cf8496967f2dfc35e499f8a3a05443c584d892bf1ef426787ac919f1f2426787b28f1709cc5bd44c184ea168a24bc49702a213043588275122e2d1a260c49716861e2c260851915e2233a06cc0ef01ea036401e8076919f054435a845b0d811e2e26085190a2605442d182750d86233c36044c182a21e2c13a884d133e2d3c5ad8513167e146c260895e969f0544579878b89aa1aea24bc49716861e2c5c08a018a321bf242ac5190a361ee23c5c4971402125c3bac4af165119f642a894e8a1b02ec43244979686125c5b0850d16be1dd428c8b4e8a1b144c5a1449796862dcc5aa849705de0ebc261c44d0a1a0e6a24bcb4316aa14645b98513092e146c3c54497875e229c06485190a2613fc11c84bf0986125c4ed8b37047a1fa432b894f09ea1b7c1e783df0cfa1e9a24bc18308ba1bfc24b86511002095a5c1c7d10d8d2e0628c8b2896ab2e042898b3f0eea14645aa4b8189aa1bda5b9c5130a322dca5bfc6b902ae24f62d186b4898312fc1ef893d09812dce0a886a916e61b0a3ebc45d0d51130626087d696872d0c4adc4d112b52df62688760968713445a1465389a2194a5bdc4d10d892de6219887296ef14ac3604b758d8a133c35d4b738eea1b025b8c45d0f612676354852113392dbe109863c8927124c20184fc96db05942a14b6b8f361eda5b4c2e106512d8626986fa96bb1f243d587c70f7a055c3c141a5834a0c3a59ec9490f05267e26a87a08f171e2c37c494988be1c0249fcb6d16411c3628c87be82a324fc261899f09a205445b7886911ae16d42a584c109b22d8438687830a321dfa49fc949097e130c4cf84d102a22dbc49f499f9292054426880dd047210845678b3d0f56146426a825f0f42168c4cf4b3d82a213445b4851916d6054444c8abb16b924fe49f88689293054426889490a32144c4ed8b3f15f7168c5a8494989a224645b88b6502a21a8c3ce8afb0f921e0c29089bf09aa276c05584d10982130c4a4823f12ae00dc2da87e907a2240c31285d3167a12e41648125082e07f43444b7182a213445b4851315762cfa5b7ca7709b12db6297851d0f792dae55d8b5496d3135455d87b496cf2ca450086fc92332d9c48c87c896cf144c28d87ba96cb1eac28987a896c7117c3bb4b61875a0edc4af4b5f89a61f025abc09916ad2d7622d8b5b89aa1de2285c50b05852d5626a87b0969f134c3df4a7787520ec44afc4d50f5924fe46b82e38fd22d520a8c0dd12be0b8c28c851b0472144c28e893f02a2) (ReplayFast.packedGroup 6 0x12440e82c30b9e21045998b9b0e55012617c815f05f602ec12e83ff07ee2e6c39382c30b9e03b4218872e808b009c5a9402f805e057c17c80450dee012437383c700db27dc0194049881a19c437686f111961b1c161864b0b9e17442eb880110821f8431284911192142406980d509c613940f587f30fe2052c00b853b09d617ac1f2835d0851011605680450dcd00be036815f05f20bec017803313ee213c395402f878e1cac33c87210e4a103446582c30d96173c2ea85d71002210431288e71192142408d825904b6138c27284a10416061406980d50ffa10a41f28aa70bd614ec024802e878f02f452741078506041c144406d82be01b4056c0bd04da13ec12e406d85f201b416185cf015a03b64008a2912ce0d0a036c2f902be011616185cf0ba220043f084910fe2032404c83a1073e09741c683c7083e01b409680ed060e01123fdc8331665159e3fe8419063618e41ae85668c2b055431345f19002210412d896712c112de11987fa87eb0fd41c5439b8cae17921b8cb4b0d9d0c26375868308ae0dc20afc15f0eaa0be425b875f07be0e6c3ab840d06da2ccc5d986610cca1d3c3f685f10c4a0c221cdc15f0eaa12dc17c88d50ebe0f7c3758b63080e18541cd896988be0bbc3a748e58b7625a432646158ebe1d6c30a897e896f057c17c84b711ab2e6c38f44b782be13b44a0815f05f223543758407081a1d5c4728457134612dc3ad49a588a61d6a4d1c4610dd5267e2f0864c91ab1bac3418bb906e323c43ad415f85f2057c37a837116ba235239ec3e110ce131439e437182be1bd41b8887b0dfd23565cd86e690f70f7c53c437182be0be41b88407081a1bdc2908b470dde179c4fe4863954e2aa4282437182be1b1c1b888d50dcd0dc60af83710d8d16fe284850709ca2a9a1b8c15f06e216fc37a4851934612422dfc6fb0a421bf4318886307ba0f4442885bf100216f431285cf0cc627cc16348518dde1bec33886ed0922032447186f701aa21442e785d710821894284842b06ca2a9a428c2c71556214410789ca90c7219c21384e70c3e18a401988011082176418e85090f96060c24c86e5178e1132318c4b90b5b254c314437182be148437e849f106614221abc36d06e2035a0cac0a11381057e17c815f032a0d5c5d087a886af0f845ae8a79103906560ca85ad05f72b7c1614195832a103420383e116ba148417d8b9b0e5e1cac08d8b35058e173c2eb83a30c4a220c39142fb881a101c0c484570e621ec41368631073a00ac1ab803305f60b0a318c0c912960d0a0cac1950a421e9c1058b250b5906560ca85210c622e6c398463187c2082c42982c6832b089c43d8ba5032a192a258c49b0ffa10b21abc29710c5041e098810682bf057c17c835707fb2e6c36543578dae2ae4370852108ba1b7a0afc2f907fa057c3d484db06ae258428284b10b5b2e6c39444b188161ea43c2876515ba2b8432d846d130e11941f185db0c9618c40c384b108310d5e33385d90b3a1c3c5708729017209b4547415f87fa16b4206815f06ae1cac05c826d17790d5e17c815f06ae2e6c203872f08be179c3914357880e20741ef83570c2b2d842dd435792d20d0a0afc40d15721ecc55c84110816101c17c815f0f82117c2f3878082bf089c30a871912fe16f43318b490066139c0af8504861310941bf8aad06ae0c222d6c3fd0b5a0be45b1881d97361cca2d6c5a1044e185438c85ad169200ca2d0cae10cce25821fec2f90b420ff401984e7103a199c28389d5080e1e844c48b39122120762ec87758a4226921fec5a117861ca4113861507f916862d0845d11aa046a2d0c81d081a104420580dd044e1dd401984e715c2199c282815f095216341b88805133d057e27382270c2a16ec40087e10b8a173c40887f304fe09f450a80a102be11a42d04775881a0be43ba8a73080e2f2422985e7179714843df4bc988be14843bf4b3f8e2e076c4424775844e18542068b3f080e0be45e485e70ee92f2622b82270c2a2e4a5e3c1db0c31207640e803309ce141c33385d90b3a2f1c5708bc91702046a5e4c2ab055a1c0a5e3c4e70a0e199c2ec8910903b20745e18bc58a422f14398487d83b621f25e2c45701592f0e05c8a4e903b20740ed852108ba22125e0c349069a1e2455688370a1123de47b868e903b207422e89ba977325fc24f85bd0cc614225cdc26d09b10d4e26d83df09ea196c2ec8a15106215041a98094970302e4136824e91ab02e413688d494b302e41368a5896c70f7c4b0866116c320244c345ad89ce20cc28344b78bce1d3a034c08300d212dc2d68210917705f445d402f805e02125aec0af16812ce62e7880112d212a24bcc4e7167212a21d1c84110020bbc1d180c912f12d564b384a893d70f7418d490785de241c4bcc25b131a239a43bc9eb0f49200e040842c85f30ed417c45e384162a6c25c42f98bc60be43ac86db0f4617ec3dd862387da29e22fdc3bb16ba1dea22cc87700110bee401832285f3178c22c87550d9e0ebc1dd87570e9e10341f082f90bf617fc2b68623155a0bec21242f997661d7c1b6840d07c20be44ea873712f20e0438f8099149f09b424544598bc6116437a86c707c20ebc1dd8b610dee1bbc373840d06da2ecc13688670dfe1cf6273873d0066026424544598bc60ebc1dd8b5516c611645c087a088b3))) (q (ReplayFast.packedGroup 6 0x21042d387e10fda189411e84c7099208ac32f85050b3e04ac27e852108e61b04102849b094206fc0e7412b8d661adc1e7840307f210b41bf83290656118c2f5411d820a0be408e805703b205140958286808f011c12245c392562492034c0690a0916ce26284e307e513962768b6e887713942058506805f00bc21d85a1109e1cd22d0c02f08761d8437982fb0e0113ae2e887e1103512461da838a887700bc3de876108761f243d584910e6a203c2754573960e093229bc0b90e0913ae13683df09ea13843a584c509f20b0c2e887ed127202641278293090e1c6a248c43b005e1f243d587bd07be1d8421fc2c30ba21f8440489730fe610fc27c443b805e10ec57784908997028441585a089231c0429089a088770eec3c1832d8a4201b622d87c6805f00bc379806c85bb121c4cd40f1887611b2036c06d01e21eec3ac802f05ba1cb457887ad0f460db426d86230db62964161874314a6174216ec02f00da03c413a87bb0f46136411384db0d261da43c683af07761eb43bd836d0c7e1634265856b07ae0fa4418854b0cae0f6c16c82dd0bde1fcc2d08b6c832305e40c881a881e300bc0788aee82272e3c36d40f3916e190a078c06d0bf503563e585d10fc225d205acb1d103502ce2d78651110101b603686f3005d02be0b781610a6d01b6057806d0f5200bc059872915e21e845998661101215cc5bf86d7054e2dca059c0af0eaa01b43d487650d1603741138ba101661e845998667106217043f8823d04b202d424840b3815e1d5403683af08121ea426d8b3a815f01b40178275015e1d7c42589170ead02be017806d01660eec05780d5109613043ed872a81ab0eec3ed8732815f21ec03680af01660354017803f077609d43d9899f106a0324078811301e50356260802e816701b406e80d5003202cc39987b306da0cb45218032883f03fc1c9c587139d0cb652c8b8481ab01b4059887b05e20cb2059c3af12fd00665d0884b003102be01782750726035403683930ebe2e9c017806d0726089c3af83df04ea02cc05785b30bca21c44fc865702b61c1c2ff89150e9e00fc455853081670e4c0178275118e0e4c367806d01661d7c1ef82d9083e2d2c39b889f0ca2195c2ff88cb06fd107e3af870702e2121c51388a481671d7c1d78ba680330f7c4c386590c4a207432b85ff1462136c32888410a0a10a432d85d91002206416087fd03ca02cc2af84c9150224e400c837e872701b4017897f10f62c9c1dd83af065a1ccc45b8640865b0e4c3d941cb844e25aa06ac7df0e3d01b620f8755005e09d403684d90f0a1d9434583af07761e843bb840d01aa1ca4155829705521b5c019870f09ce08bc4ea88450cce199410181f90b861894474827f037203e419640d5881a1e143b2868b044e267c06a88d505360ab4019870f13aa199c2ec85c3058223a40e584ea80db107c017897f0eaa15cc39487850eca1a2c1d783bb0f421ddc206899f01aa01b446ac6d70586192c2e785d7108218944648509157a138c0f5832c80db0ebc3d0875500da2624276808b0c75231e2d1874e883f25fc20f83bb089314845bc8b2c883f107c0178275089213645ae83e104ea0ebc1dd89a30e7a0aa420687110ef215bc5394449805e09d420f84d901ba0ebc1dd8b27089225c415588d488931124019829b0db20e4e1c98408883f00bc13a841f116e186446386330e7a101c20686850c69107e0178275083e2d7426c89a387c20ebc1dd872b0e460db456d818a883f00bc20f8aee92ff2bbc017441f8776107c4b8c72311ef14843c5c45b0e61107e06e841f006611265d7865d0811107e59383bb075e107c224878b11ab1484369857188b61b7a224c3930b5e25d21c9c99f01aa10345e0836d044e23dc400856d10820e4c18e8aad119214240c184e309ca12640f58449089a159c3be82d908b627ac2b8478b877613b43c582130a4222f630d845b11091e2e385852108b61c5a20fc3af0db20ebc3c5841f0e211e2e276878a900b21043908679098e239c266840707461cba059c2590166096a32ec4e7044e200410f8841092209fc5068507012e0f0440242dd81620b7445e865c9197131459d481d8822109a034c2c7085a079403447fd858e020c216465d81622a222b9c269111e18ea2b7c20506af2a6c44140b3885202cc1c084c506ae14142ba81eb0ac502ce214809101ae15cc2ba856f0ac602cc0f5801912e116860508a5689d71fd432e89d488530d341a58508883f05c41f2c0470fe50be614d8b9881d703ac128409f8cbe058411e402f85f200bc04f841e877b082c23e80c4813f10a41ba802f0eb21be434987690f1a0f943dd84db15ba1684570865b0cce11b44c3850508ca0ce41de85eb07e2027c3f485d31222285418d4429805e0be421484eb083d13ee53a824c89d71e8c3dd84db0eb21be43b4823915c22b7432d866708da261c282846506720f5c57e87590df2082c5974429805e0be41f2841f97361cb21f2c02f0eb20f9437c43fd88b61dea1f2c52116622c921e3c9a50dd5057e40987f0805f00bc069c6eb009321cc21989a4805f012401786ff01a6046e5d086c681a7012401786ff02be046c3fd86f6816b052c06980b4823702ec37f84db05f209741e78b9b0dce2cec056c65109e9012601782f905f6012440e8ba107f9012617d802f05f2) (q (ReplayFast.packedGroup 6 0x7ac2af81e100060c640de407f89ce219c20581d914620252010c081004213241bd808300fe0bda29eca7d01d11326208881d10ce1884250c7ed1265119645b8a8b10f10dee04085ad00420b0c0a9c42d1442173c2e885d310821fb42bf81ce80430264127826b06aa00740a98209041e280a00ec01f003a00842dc43558822207406688670c3e131c3f141538b5a0264127826b1432054c50486e482a70264127826b015207ec105855f0586173c2e888010fda28c40f04081858e173c2e885d30bae176440088410fda18ac2bf859b0c4a14a4510881d085a054c1b2835d010203a40738099049e28c41358a0303ab027405484290346061412a853b0bd6138c282858d08ca0dec2204153885a28842948429039e026405481d5049e094c518828304d6054c313831101be157a0e7c529085203a41c38933143e0b3c0e741d5944210a404c80a50152093c129826b146207542af81e103b2218a0f0c3111405075604c81e105762eec098828901be1b940ea86c681bf061c0d180df04ad0c4654083d886030a0c27e81b106a9073e18080950621012e0e981cf009601ec0dc81b7145603a21cac2cf08810cde50c842b0a0e0d9c2718b8b0be90c461b385f50be6176c2ae84e314810a6e14d86cb06221cc42d6818a86230f8405284af058617442e985d70b121fb42bf8625021a0cdc1c3429b82120a6c01985210b2a1cc20c5c3e1014a2884421818b103a10b40ec8883080e1cac1b28723075a12942bb89ed0621033e009872d0a421cc439287210cf212c41ee83d1019e187c31488410bb20b1c555820f10c6104430840cf80261cb4026852109620f4426487230e5a1cc439287210cf20b0c2e7856d1082113c39784e50e5610341b68395119210ac28480cf09c612842b344e5908220041d689068993004c47b44b18e6216b4510881d084e10b40ec8883080e10341b287230e560eb420484a58e4a1c8433c8801108220141d1886304b206343974337802a0cda06bc2c7041e035a0dfc72300661c7427383ad0af62d64283404d805e01340df447f852e20fa026c02f0d7a004c356804d07c21a9c3eb838185560e0405844038a2e115c21986be878b1aa422b896f0d7d0136009802f0d7a1ab433486b30d6e013404c845d0d5209ac1c086a70e7a102c208840d0d76168c35a88830c3e18a431088410bb21fb41638aab070e083c16b886287030aac45b8516809b004c01786bd0d5a0134354826b091600cc4fb845b127a1aea058c26b049d013633486b307020aac154829701621a9c35580330b9e17442eb83c508fe139c42085a70c4a1f3402680948703094c1c088b30c790e060c9845716ea1afa058c2a90d1a0b02009c0130eaa02c401787590d622b3c3af435389022a9a058c4ed002602c44a04337870e10b40748081143e0c041b3803b0aa617da058c02f00261d641c086b10eaa02ac05883dd07a205b41a987370452264c2d785b510022104481833686a71bac1a980b1815624ac3108661016216dc301435387c21b3c276835287270b643a7438180261d54276838112810e1607f846907250e06113845d0dd61d6401786b1015618142da86250b5e21042a580b107c21b3c1ee89ef120620042768381066f27543ab8985066d0e0639b8353811621ca19bc6810e9a139c4e98505012a1d6c24c854701d200dc3a740b193de1a043a68381098a141c2828411094212c204ac5050162141a009c02f0026025435c87a30f52136c3c287650d160b0c17cc9310b9e174420588410fc22024282846d130e119419c85eb15ae17ac0b281750423192432f809b00c1079631186da812b004c17c819d012906562e785d3100215fc12c80e9030600b40d4416b894a17aa057c03101d1025601786bd0d860f7c4c386590c4a195c2ff865b0bb2194442084db0cd21acc35b89610a0a10440b58193058206543fe81e5012a157c2ae85ab015e08420b5c3df130e1944420896108221964312865b0bb219a435986b70d5228543fe816b01290cae22786be82d705ac1a942f9802603562578530802713b40098991002600bc06a86b9169a1b5a06ac109002600bc35c80d5006615542ca411381a2267a06ac0d500262e1a06ac01301aa1c3a020c1710ff1004e00989c3005e004c35e82f9022601043a142f996ba1b6a089c10909da044c05582050f96173c2e888410fc21fb446b84c911ce2c244234287971a1b6a122c3e1112507f622d845d1049004e0ce801283b30f741ad842c82572a9c43185bf03fa108c1be40d795560b1c431841113e502c62088aa6802700bc00986af01ae1a9c05881be81af183445f40b1821207640b280b102562042058c6690d661adc05880a10a7a14ec2ba89530cce27545068a0501ae15041078a9c83b31fd4095c1d90b5d004e01786690d661adc29086c102561a9c30683e10586173c2e888410b121f843f6810d048a08fc00984c7099208ac11688e70a0a0e142a1840b09360cdc2f7412b805e139401786ab16ba1a9c095829b050d04ae01786ab16ba04ac143c6af037e1f2c2e781d99082275432e412b805e04ac353860d07c2170a095c6ab0a421b043e585d10fc2081433486b30d6e04ac495823f048a08ac116884702de150c5a1412b8d5605c4058812a837f1484360412b84f219a435982c3174a173c2e885d70816) (ReplayFast.packedGroup 6 0x33c0268003004301ec155866d0da21b5450e82970066139c16185cf0bae200410f88410c4a28342828a21045e12a419180cb11d209fc0f5814f037203fc2c185850b0e14ec2b189cf01520b5a001c04d019e000c010807b814a0f84011c2c305ae049a010c02100660b0c2eb86251442174c2bf852909ce173c420850513aa2834214821f100208bc254832311d209fc0f581b90046032c07f80e90b0a161c2b182d7028e00dc03d89ce80470b0c2e7821f045e23a40dc88010646053c27388410a0a07ac13f85d70c4a28842e9857f0a52275450684290152027407f80830b06161421680230a76158c1b1807b8dda1d9c18187628043008404c807b03c2280c0a38031803a27740ff82c70b9e174c2eb8127100221042bf862507ba10a407480e3121600c406485210eda1ec43bf83d9066e0eb40c4407b804202644ee8205058e17442e985a70afe03a4071802d0192054c1628365028e00dc03d83cf060213f4239837d03a2127c0d8828902620aec0f981ed031a09ac0d6418d8dee1bbc47186fa82a7026404041278bae189426481528043122c135802113ba00740938a0303fe051c16385cf0ba6175c40088410afe189421480e901c6242c01880c9019a054c1ee852109ae1db43d8877f07b20cdc0c4c8a7098e13343df412793ba122c13584af040a0b1c2e9857f01d2038c0648081028e00dc37b86ef075a229c59540818ba615fc07180cd0bae18940ec8a210b9e210421485d10fda00740a983cf09fa11cc50b812a8043122c13580a90042007450181ff058e173c2e885d30bae176440088410c5615fc2cd86251442008c06f83dd0a421db402a805f806a0754469405588520f6418884c70e81008e0ff82c70bae189451085d30b3615fc2e8862b0b9e21042ec801d004600d446981a3085a2b2406480d103120d7417b81d480470d5400e80a903fe0b1c2e785d10ba6200442087ed0b3610a406f855f14620c42010c48b04d6081416385cf0ba6175c4208625085228840ec8055079e0de427e847309ae00841b2837d0856126c24f8407081a140402f86ed0df61bdc2ed83a30bbe1bbc011830480bf166c2bf803511a6068c12a856a8043015416385d70c4a076451085d30afe14a42e788410852200401086ed012a04ac2638a4a80430b1c2eb862503b228842e9857f0a52173c42084290b362004054846108ae075c26388e71192101c208802080ab0b1c2eb862503b228842e9857f0a52173c42084290b362004162881d084e220c203840d00421bb437b86ef012a218c1d684c7074609640c686fa80432104214880101be115c43187670ec602043b54003809a033c0178021079e000c03c805500be049c04c81471406078645b89b4828f271410488fe824f09e427680b10072051409681270739017e273806300be083c16385cf0ba621042bf89d50a0a274c283849b080e020c07480e3138a00dc06481e10dde1bec1d286f681070f441ee80a9013a0de4511882680ab0f3c019852109fa051c04183cf09fa11cc1078365058e0df42e785d30bae127c2bf859b0c4a10ac203840d0a02015407480e3138a00dc06481e10df61bdc3778081875a0e8a02ac3dd07c20264054809d0162015437d86c70dca08845a9405580be00d410688d30346015412a81850ab2158429d4003809a033c01083d107ba0f841e780030102139c1bd839508ca22dc307822f10be007406680cb0586173c400821f10820c8c21485050a0e07ac26685630f1e1fda232c4e704f213b401780390286043c24785cf10821192247ca0309ce0b1c23286670a9a1704074819b064511962838407073b26ec27e83cd091d0e5602680cf00420f3c1ee83d1000602041bd80b11406299c117885f003a033406580c909fa11cc29087b1072a07ec5488904872b1e5427383d107ba0f8451f85630b0a03fc1ca86610c5615a41bb8440872b139c282850708d2128c203828117960e942e3877f0afe242a1bdc4e70586173c2e885d310821fb42bf8429141a1414502849b13d1020601985210102020e59f824481030f3c01984fd08e60f8404182c70b9e174c420857f0a52038c04080c908520f441ee846113ba033422b812b05ef1dac3b388e30ec5020e01983e10416020623280e680070134067802107a20f741f08099015202740588083058e173c2e885d31002087c420862b0afe10a4294808109ce28345118505012a000a040c42907a20f741e780330a4213f4129847301020bdc12d80cd072a04aa17bc4c7072a02520ebc92904b60f6406487670ec6229c3b54083813202c41bc80a907a20f740eb82f71406020c18cc5210f29020e11784e701062c3c18542f789ce082c33886ed045e281c04a41d781620f841e780330a4213f412980810416039e5df86c68103091438b81d70fca123a010c0210066139c433840b0102039c16b88ed0a7a1ff216bc5d30bae15fc312880301d1039e162805f013202c4501803504120b1c2e785d10ba6175c2ec88410c5615fc2cd862501ce10b41ae808303a90b1610783650589003e167800f04162a9c16b803a83c309ac45b8619136218d41d6839c8103008401980810585020e290876c8103139c433841108160d2c2e785d10ba6175c400821f10821fb42bf86250a0a14a40a98099014a02a404e807f0162000e273822f0646))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8433c809509c6008e4e781630a85003e0ec8a21058a00e42134005803a13fc15e8375002600bc43d87330d5a008400c85210e621c943908679000a008c01984e7001e0f441ee80310b9e174c420857f037e28b404a403189ce1c943908679058e2aac10780950cce15342e080e9001a29340fe400f8992003a011c005003a13fc15e837500261c0c00c802f0d5a21ec39980210536148439880310d96124c01183cf09fa123439381050586173c2e888410fda140c21e8382800b007427f82bd06ea004c3818019005e1ab443d87330042148439880310e4a1c8433c8099013a02a4025803309ce01341e883dd06f2001452885d10c42198406b404d858a01342e785d10bae21043f6862500fd0136273886708161044162809d1556157c2c08aff01fe08d40a682810b92171431286610099012e00e84ff057a0dd40098019005e1ab443d873300420a6c290873100621b2c249804b079e13f4246811d0e4d012e43d84ff057a0dd4009801d0e6614842584039903a220c203840d0e461cac1d684a480631c943908679014a0f840c584c90c4212840074021803a13fc15e8375002621ec5e28732803b21ec010826b02d6007437f8031055601ec3634031803a0084135816b006200cc03d887b0dfe16545014031804205ac135801d019e21ec37f801902b6094c04c807b1406039c1028901058e03242e980810afe0b5c1b280e9079e00dc27e818d08e6127c1be400f858a049c555855d0a9e0b1c433840b0062187c3148621108215343f6850501d2003c1c34031858a049c555888303b2035c333854d0b2203a200ec16b10f6006400e8031033200ca018c2970259007600c815b04a605ac0108031006600e4135887b00320af427f802f06ea026400e83cf132e050c087804b0b9e174c400857f0646065c074404b858e1674105848e806300e40b5887b0032056c1298099028e007429082c3010209144da803104261c5a00ec01d0096015407482cf13b215e201cc87b02d61dbc34f803914421e6400c815b04a602640a3805507ba037a02ac1470096049c07482c70aee15e440088410fda015400d838682d70084135887b00320af427f802f0d861aa40e782bd09fe00bc010826b0d5221ec00c815b02d61a9c12986c30a42100c360408d822a0fe4046891f038e077a0b5c2bd09fe00bc010826b10f61b0c00c815b04a61484360809907c20af427f802f105e0d3c35a86bb075a0f12010c01902b6093443d81a10066074415e84ff005e0754010807b09ce1dbc3cc80cf045e05ac3d985a30f020b0c0d885cf07a2200410f8841095223a413f850501960e120eac6c30d520e0435382c313ee0f842eb86bb0c4a168c29089a70d6907460d080330032066616185cf1002066419141cf8552246a0d0c87b0032056c15e84ff005e2e7c12686c3025b0a5409641898c4a2862025c1470342049c163401989fe0af41ba80130006020c43d804b04d60062025c4ff057a0dd4001887b005e004c04186c30f321dbc025803309ce01ec37081890e320b0c2e785d71002087c42086251712283451085a30f0206c411784a904fa09fc06581b9083d06c627382c30b9e210428285d70c4a2884506821f100201ec3cc876f0d3e10b45648359024e0274117832303d613a2025c4ff057a0dd4001887b00961bfc017801301061b0c028812d80f61b82028c2951565012e27f82bd005e0dd40018013010621ec361805100f61b8409683d107ba012c0c48718809700cc3cc876f0d3e012a0c4c2a712c9051615388070499014627f82bd06ea000c009808310f600bc36187990ede1a7c09683e107a20f743708295049e0264320814704261c640ff8051058d04b62d684ff057a0dd4001887b084e10343d985a3127504a60be8626806b2d4c0194019800600643b7869f0dfe00e406780350f65037e02882c2819f1034574864500bf20dc47340398c3e18a440088410bb2153416380af00a900d626b80030a621bfc00c802f1442017c0198035079e00e40678079028a04b4094839e819f05ac03d83dd045e139c3cc869f0ede037c02882c703f6033a0b5ca4d10722832067c62b0b8a158c42e8585046e15a407f837711b60a02028c5cf0ba6033c2bf80ae809708bc27381ff0b3a173c2e885d31002087c2d3857f09520484057804b00a100d625787990d3e1dbc2168355006a08240fd80df0c5615742f9845f06ce0cbc39f40df8b7615e4057830a80bf2884001869f0ede0b0c2e785d3100221042bf80af00aa00d41f083dd00be1b8202ac20903f6015202fcb490f321a7c3b7871903fe0b1c2e785d10ba61764420862b0afe166c05780cf00be051a057c0a9015d033e420880107b2015426382330462141429d816a806b0d542168a21058e173c2e885d30bb22004420862b0afe166c06780a901be015401a88d306ba0752067c5d30afe17443f685cf1082051c0e74019800600bc00980190d85020e43d873280d30b6451384f0809b20740344003809a033c0018189010606c40e882051385074616185cf1082087c400826b032614843dc8aaf052e07420ebc0d1120107463a184e7045e0c8c52688e9126e274c502827f0a0e06dc07e818f05da182c2cb41b184d622a438941a388ba282a0c4c003019e1b6c15580f30006020a0a9c8e30f6d020e3cf86f88007) (q (ReplayFast.packedGroup 6 0x6942d7865b0cce20041ed812d031907ae0a8800309fe0af40f585a0846f00c4106c1d70e5107f61d783b9042a00ba08ec0310d5a07f410686c3023a1afc0a880030d720fd404c8b40823b148402a40ad89b604740e683cf0159083635681fd02a2000c35c820d044e136c3fd86bb041f0734059411d89b6054412e80990239083635e841516ed07f6356820d0d861484360815100061ae40fe89b2841b1ab40a880030d720ec410786bc8063075c106803084272c3c47e420d84da1ae4136820d0d8609ac4ce420d84da09ac354820d0d7a23345d086ab0d4e12cc31e420d84da09ac10686a8806300c427f82bd09a22adc017403183ae1ae426c82130d520ec41d486bd0d7600c4361847f13ee1aba018c3b10d7a0ea435d8b330bda19843538809017e00c4058421389b2084c36185210d820ec41d483b30d7a1aec35a840d0bc5084e10686bd09b2083e1d487fb0d75083629583bd0d8107ae29581ea83fb0ecc22a86b483f70ce453841eb889e1e9a02ac44300a903d61178801043e210419188e90a0a07ac23480f50832166431c41f388ba1b9a0f6c911145e0b220f2c2ab09f90786268880110822a0c49441d789a2000a0eac3e106ad0016002824a83a3131c12d40f5845e139c07a8322839f0b6c1c3406f952e01ba06bc4d101ad07360a88b3a838f13441d141bf89aa2c4a0dec34d0acd06c60a8864a834b054457041a382a219ba046c2ad011901461358050834308b4265419982a22a520cbc293117506360a8864c831708b411f403984d200e2073c0e70dd1061622b87c4818b110c59540038006148c0624177814a24020a9c45b0f7d04ae2278730825309d413586ac823b04ac3f840d79002210409440c5823a000c06281530f8a1cc406b80ab02ee1fc43d885af0fc20eac17488e481af035c00181850d81061e356818587722bba0a9c0c501ae000c0a981630e66113c3e08227030e116c3c083b713ea062c0c28a6f0a121ecc33385c110a106160018421080e06142f387b2831712642808a6f0f660bbc2f38547085e06920c3c2270006116c3c083b7030e199c2e0892910a21eca0c3c2270156000c21085050a0e126c20385e70f660db40688929150e16ec3f683f2830b089c05580d112522a1c2dd87ed0b65058e23e84db02c611b20b5c22711ad054e06b815304ea105436141538006105455b86c2818b035c06287c50c460b7451d88b7110903160a980d70006031401984e701ae09ac001842102d613643cb822f06da2c4a0b5c03309ce249c0b1c6510cb621042ec84b50a09031613589f5151609ac21080c500a21c64370820509b202940eb8796818b2a2c23e845b0e160814062415381ae09ac0018153156e1b020a9c0d704d6000c55b80d704d6000c4fa814788b61ad20a1c5c11251035e001852301ad04b640b85af10020c740c38b250a0e141410481250c6d04ae59d85ae8253260412b412783d60c6a06bc0d7023b14ac00140d781ae1f1422e86fe81af2cac06b8820821f195407fc80f09e503d613e814f031d037e22e86f081af1174067c80f0caa11b205bc48114fd02761ea86dc812b298c1264081901620a203fcb530dc101ee49687c480ab0cac360404d854e02c201ec03d01e9012e2428412807305fc29b4031854e2294355402387ae13d2007c0b904a10016002800d82fe29a2002c1290dc9000e002800d09fe0af41ba80130e5a008c3dd82970e86139c01786bd05561b6c001800f0e261da43c682c30b9e1744400821f1082162428380a509ce08bc526827f125223a407e82ed03720734309810d07d6176a011c00509fe0af41ba80130e5a003401786bd03ca0a543a1810909b61da43c6822f0586173c2e88801043e20242548a4d04fe13d427980cb077e0fa4538400d800a003437c84ff057a0dd400980f30e59007607986f8801b001415e84ff005e1af41ba80130e5a0034007871303fe00743dd8297055600cc36d82bf0b9e174c400857f123a1dec25489370c8e03240a987ac803b13fc15e837500260014396800d001e2334389400f85520a9c0f287ba801b00340b480050346001432182bd09fe00bc00286bd03ca042426d8713001a056c3b486930f1a076c019822f001e0072006c4ff057a0dd400280030f762334002800d0c85003e328800f10020614191400d800a1c4c27f82bd06ea000c3dd800d006600bc35e81e50212136c009872d0ed21a4c3c6814902fa08bc007801d930e13cc1f483d7003a00862e78801043e0484254401d88e60b040fb801982b20772007c22f09b6194432d8801043e21042ec84a9120a2934474827f12c2141451e809708d20f040de400d857a13fc002837500061eec46684ff057a0dd400280030f762e3c0f24005857a13fc01783750026007435687250e4219e443d87330032008414d85210e62001416182050b9e174c2ea85d7108215fc2c786251442076400783cf11b2008c074800d00620d9401b80b709761c8c206849f0e5613943974031812a04ac27184110a6a12e42a7803a80470af427f802f06ea004c00e86ad0152027443d80190e66148439880050586173c2eb8625001e17542c782050e4a1c8433c803106ca12ec24d802280630af427f802f06ea004c00e86ad0152027443d80190e66148439880050586173c2eb8625001e076451088410e4a) (ReplayFast.packedGroup 6 0x2b8c1f1842301d214ec448801104120212067c02d002616c4178404b81da1022009c02d0096033c00983b30062037415e8164819f00c4025802d01ba0af413b89f4809713fc15e80cf0502012c29884af03c1066e2f0825704b6066c263824a83c300c416b82db09b6110c27f86530062078407982450e2220cc5d08b970db2126425982210011078601887ad0ed2078446686db0e2612cc321404b8502012a0cdc19b0649012e018804b05af0c143dd404b85b613fc329803105ae034407986930ed21edc1a185bb100216f440485cf0cc60f6c025846c85af114c3d7428185e2033c14082d70dfd0a062958565088600c4016852b076608e422e87b10eda0a040f0c0d10586266c2e785d1090a11dc40081e11012095c1998bac819f00c427f830109b6194c00187a10dea034417c82ad081a033a17cc4ff0ca614ac08e8003077a1bd2095c12b0e5d08560eb82f8802713fc15e8215002601fe27f807e855b13fc156432b83ae1bd218ec7ad0ed21e3403743118b9e1744400880911ba24a2185c4530db90c1607987b286070f3c53c40838e52020c396430189fe1ea4467800285ef2d3436f42f18a562caa158c44f0db9094e0a882528533069420a873284f30b0c51b85d083cf079c36582990e05079e14a82930d91040e27380f90822239c13f408b81a2017e2f0892900be271a016c03101ba079c13c8103005a00c4158852101150ba63958b4d0db1022e174845b0f621ee4045873085d31c8c3bc808b0ef50ac6291802c8207079c17b826b157600b4290802d05ee148c158810305d200ca081c10311090ac601682f70a4600c4158803308b61de4533877a8563148c1358103173e279c54c82b10c35079e016852105e2075c0f342f98f4a2b643d342f785ee2d3c01642bb8e52054415d42f79652148401642f183ae1dda174c7b113ee1ee215dc4ff00261ca2158c361081a142a156c95f00061e8a08ec11d00061e9a13cc3a9026a25741794041840a0102116c12f07990846244847b0bdd008611784db13360b0c2428020808f08b4023412789fe194c26d812705861d9c34782f8839b13fc32984db0e5603442068aa483130734114815109b6173c2b0818883f70ec409a41cd814622fa0c4c22902a2136c2e785d1043e21043f0880904fe2584408846d113e048c1e0809b03f5035e06888010ada035a0a1c151002504b656b8b170136265203fc729042a000a016c031025a00b40a1807f0f76089c04587b30752018404c886481170544089407f82860624016803100fe00cc5a6852b0b2a1f1203fc143005a04b40c486ff011605c438c80310d422d3403f408b876200c4045803309ce08a43fa85af100224a40e687b281171a8402386e10a561f1404580088313050c49d416584ee13620a1c12d02860ea4013803101ba26645804143805a00c40a184db02a206240b282bb04f105963b381650559050e26d815104220aec1588a0f0cce089c0a142bb85a6089c0df42b1884201ba108c52b082a1ec20b2c16502ea136c0a887670d1e1eb416189310ba2102c404846d156a0f6c108418989b6283c3c681890cc90ab626d868f15aa1eb2116c16502ea028c16185d10fc2202411f846d07b60ccc116864884f301bc093c15104f1011e0518046805b00c406e812d024e00b458089af05e50a6e420880112f1049e0168733025a00c43d981270dfe09ac0688acb15461eea093c02d1275035e5818928819f092c2f083250336095a022c3a9008900b626d812d0062037427f82bd055a00b41d48b0105e6110c06784d901ae09ac390872d0a62134425789310586266c203840b0b9e121423b839f100221040648505024e095a06bc6e70df22e8414d86c6819f0ea429580cf09b21f7413580d588b61c8a016c2ad025a00c417882bb01ae0b6c15882bd09fe035401642db89fe194c37c82790ded035e26d82d705b61cac39780d10a56035c3988651124d0b6e1d887da85af14ac06742bb889e0aec22886ef005a1c8a158c72b0e5a03ce0688aa2805b00c401684ff0ca60ac413c80f2857f0a5449040f385ba28e407942b18db20b7405f804d0e2100b613582b1057e17b416e80d10ffe1c4c01688ac857f2e843d642bb889e1144295877e85631ee42f687b0855b04b422f8723077a1dfc295877b10662e8459986d30ef202fc1d48864853702fc43242818e622bdc36f404b947a2854025896084f31034498412d89fe0af409681510026094e00187a9082a14ac3d3412d841a1344129826b025a000c3d487a317421b5c16e892f0e1d094e268825284ab1c8c22f86e684a7000c3bb845f0de9092e0688b04848b121c52d412d8a5604b4122811d07561f6c1064245800608de3bb81e788b61e9a096c52b0259061e0ed8b14825b13440018b7a823b13fc0eb84ce818b053c0f382b08063047409686f3006204740c380c502a213fc15e85a1115e11740a884ff057a168429585230f89031608e812d0de600c408e818702a213fc15e85a1018a14ac067845d03d720843df40c5806204740c3815109fe0af42d0852b0189061e15e84ff09a200bc0c385230e65061e0c386e7077a06962958730825b00c408e823702a2000c15e84ff03fa04b43d481a502a2000c40b87e90ba61dd2096c15100061e1434581eb025a069657786f4825b136c0a88817077a))) (q (ReplayFast.packedGroup 6 0x246400e800304d6033c3da806f0f8e0074001816303521d2c542871a819f049c00e80030e6a01bc06785230f91033e0b587e90332033400e80030f8e1dc43ce86a3019d049e00e800300de1f1c33f812680df000c00e852b0f7a01bc04fc5210f9102062e785d11002202412d84c7124d0076040801d014a07c2040c19d030a00740528003013e146404081cf03060eb428989db114e05cc064820b02ed060e1f081830efe1bbc3b982c50586173c2e885d310021fb42bf89d7015e2a7a0c1c3e10312277c37e409f8722146c0018519037e24642d18183013d061600e80a5030a07c6040851303c31ecc0e3ca1b05fd06160c2819d8a2606720c2c51b030a144c0e341cd880e07320c2c1cf0a32007428980a5010206140b941cf8a3209ac2d181be839b214c16141bf8a36007405280030a260b0c04081cd0f76175c4ed83e11729067628d819d037d07363bd806f0f01071e3db806f0f8106fe396806f0e6506de2bc87ed033f029433b41738dfe02061f682c3010212842e8408181020b0a00ec5130039055e26a80d6803b00740ab819d0e65055e00e851b06ea0374037872d0ed21e34349819902d603343f48519019e097a037c15702e5007600e876f0f32146c3dd806f0a321f14105846105861e042e785d3100215b42bf80af08ae1f040d887b3075a0bbc1d080c904ae067c4a241b181a224a43e7825711a612da037c01d0dc21bfc028826b0a321d243e2822f0586173c400892915f61eca00ec01d00de06c4368866d0daa146436f89110b9e17442e98801101215fc4948ac50096008c11982310bd602bc29d41b180de146c28c815702c61a543dc803303522d6a0cdc47d11f101be00e851b00de14640c1c19302e61ee4598819b0582173c40084610ef629741d683a10192095c0c184c283371ee422b87b680df1e2403787ac831316b4441401d803a1b1c28c86df031206a43648a8b0066058e27081628313007436a851b00de1b6a00ec1890a32007414a803309c220340cd416386da058a00ec51b02ae00720d4c20509060b042e785d1100220240d2caf5125106260c482950066138440685190337146c51c88fb0f71062628d801d02e70b0c2eb8625143201ba0b2c88f1109058e11781be825704ac07f4157901a04ae16184c7126901be00183df101a0b0c26384bf09be173c2e885d7100201bc312825b0c2e2c2c0668416824f1174380411d94aa2e7a01bc4b9006e1a2420b411b88ba1b1a089c47103e212aa085c3e1021503ce102848314fd03b622986f8819f174c32b80ce81531e2405440cf8046012c56382c8815b09ac49740a98ece1a3c42e409f84d61be2045c173088101fe05481ce80df202401187ed09ea13e44b98a3109ba0cd429f404b87d22b92011c4df004500d650784db0f3100b611a81b711d1008621a83288027027c29d4011845e23a2001c02d000600c406e8011075a004c0108b0105de14843ed812b1682026405188b905621b7a010c021000600b401880dd00220eb400980ad0096089c27f82bd0a622c041f280610362056c0b8809903061c641c6821d060e06a2010c4ff005a004400183ad002600c406e804b16020bbc4ad87db0e661c94390872d17421b2c16e8703005a2e8400183ad004e24c420580210069012e01680110006004c1d687db006203740fd852b05de012c056807a80971cbc22781a480270044001802d075a1f6c15e801303ae148c15d401380260044001802d075a1f6c02540138022000c01683ad0fb6094c1064003805a000c009852300220ecc3ed84ff0ca600c4037808505d21cac113840115620182037c7ad0e5a017e068804792960632009c031005a004400183b30fb6017c023852b002613fc329806f044e058c4a687b280df00c4008802d00060ecc3ed805f0532011a02fc4ff0ca6017c3d981130e65017e27f8653039a049c1a58930808f1eec18e872c80271f143d887310eda1e54037400389fe194c00180310f4203440098523055a103402f401389fe194c00187a100620c0400980f30559004e27f865300061e843b28785002200b40188421076e01bc3ed807e802300c40088047005a004c29080dd16020bbc595408382aa25da009c013002200c427f8653011614840418b71081a03440cd40838062004c045879b0105022e27f86530df21bdc042c40d0115020e0088521006213fc3298013135611743d887bf01a217841a14047805a00440238521075a0cac27681d7042a2644268820b058e173c4008841120d011e01880110656004c27f82ad0ca6000c3d0840d064a082c290811c8027148c008c03100221bfc0168013075a037427f815700060b0c3d485cf160203b417787c0802300b400980cf0022012c1d380310022004c067804b008e020c37886e705860b740c488570dc9020e16185d10fc220244c383cf04ba026444b89e0808f00c400880830de219c437686e7008e1b1a041c0cf061608042298ba280970af415d800302a2020a008c02d002600c406e83ad019e004458082ef010a012c08d86f8810b004c00880bf06060972025c08500961b72042c2c31742173c07687b6802300c40168013075a033c26d81d70dea1e1434587650f46134416189310b9e17442e985d5080e10444008841101215fc0e385050f4a129c251834311fa032c11888dd1586) (q (ReplayFast.packedGroup 6 0x1954065401d8ce603741d487d1052600240e288df020e0ae406d801c803f01bc02280610066007c02f87b2803f011c00f80d10f121d9c0b7406180de0184022807b0146017c36c4061806e009c0ed80610766146445e4061804e146428d806103b61864004802500d60c32030c03700de011401381db00c2219203dc22702ee0b9c2be4061813202bc31a404580de00dc27f851b008a00cc113807b0752018404c825d079e011c06481cd073d02b620d822d003901ee48c87690f1a1a4c0b7404581ba00dc28d83a90a3201bc0138045015a04ac0a4813503060bbc03d4149875209741c6885b0682101420d801d07920524546418381ba026409a82ef05ee0ac41f381758fe21fa453d414982ea0ae406d412b80de00dc1d485190a36009c02280ad02561f14370878101461fc42da89030c4a2a4a095c1491682028c0954175830a125a0a4c6df01460f9c1e187f0815b2d3436d406f806e009c03780ad006605240d280990305052628c840f0e661cc406bc4e104f102b601b802715161ccc056887d0d961cac28d872d07ce0c4416140ad81ba06340ba406f806e009c0c48149015a009c06e8a8b056e0ae433c87250cf601dc03c818d0e5601bc06884d51202038c2bb88010ada035c49487cf04ae08c40f185410b26111c0c7418d85720ea428780db073d0626399826b157607820a4c037004e0624056c033031a146c0d2826b0a3205fc056889909b2052411782c30b9e175c400862512521b643d8877907ce220a0a4c00b029229dc1178937058607dc0ca41a58e560676117894c831b146428d818d081e1cb40b086ca831b13840ce804d0319067627080bf031b09e43984189806e009c5458175038e1caa0baca8b0752146428d817504ba0e341a0887d10b6101420d849707922a340c2c28b0896070c25541759516037443e80c0806f00dc04c800b0f521bd43b2868b0f0a009c06e81850c1a1b5c0ba800b170d06160058729030709ac43f417582de00ca074c3e7139900de00587a9004e002c37a8b41001613fc394826b0a322a2c3d3803309c2002c11780370f4205d44944037845e138400587650d161e141c885a30eee21a41b086310586173c2e985d7043e15fc312827f04fa03a4509842d1186105c1f180370c2606ec2ed417b852620f41444177937a1fc20b9c4e105c620420b7c22909c20b0c2e785d1043e1f84404827d04fe20443fa889f09e605342338093077e029c324416381461fc20b0c80f12a1055e1f380f2824f227c40988108083038c4b3881e804f010401385130dfd009e01380410d8e1b94500848303da174440484f907ce055a020c513004e0584093816302de1c640b980410e6505ce00587a904d622645a8416f87ce03cc0b78b4d0e0505be1f380f300161c3c13588990e1605ae23e804282c7002c36b86e10da219b436a86c900261b2c13588990257116c369412789fe24640b9812704d6058c241851b157604ac3d6416389fe058a0b0c9b902c2146438b416190aa05841f384870199058601385190dbd05263d183a90f5904fe1f380cd901e13e2065c2c30b9e1744400880916460744279408b8bd6137c571405185fa0d9a009c483040a004c3e540278a26009a009c5d114fe23d44d687e107c60f4c26384dd0bd608fc04d8012804f04fc0058051004e1c3c38c8703044e0b0c02385d1019203443f088090e220ea4040839f110213bc0e640818fc220243f88b5709f1009e09f8051004e1ccc0b887f30fd2174c3e589b8804f0b0c2e785d110021f8440480cd004e25d439584870349009e2e887e112ea0ea401385d1101203942e78801103218ac39287210a32121c39884f916460f3c1f183d301020e2400485ef01960b540a4808b0a85033616185cf100220642e887e100161e143b28729031a1fcc0b780cd02c2080c0fc816a80a3002c02887190dca033c28c82c300661c5c52385d080a3002c0bb87a90dfe014405f826b0a3200cc44c87c50f0208142b78937079e1d4a0bbc00b0586173c2e88801101205dc0bd88a3006505ee05f80cf090e13e427983cf098e097449486f682ef1bd40678519006629143d3416f859217443f088090fe61fc4072816102de026c29d854315c6137c10887eb07c629fa0bac8f3124d05ce28d871282d71fcc0b78ad2827f04fc01988550a361eec47d871282c7002c434413f90aa04fc0abc51b0df104fe00580cf024f049c28d87bb0e5a1c4c241820514fe0b241e785d10fc21fc404c825d03521eb2093c00b057a1c3c3948959044e13ac16440cf852a09ac126892102f502be4e487f080df146c396404b82ea04fa00ec41b073d002e001801d00961ef403787c700161c0423087830586174c2bf80af0b9e15b440087710f3a037422b81b10f861ed401dc3ad12dd002e001801d00961ef403787c7058617443f08193019e1f2400586e3024e05ac39a400b8586175c31281d90ba615fc2e887ed0b12173c001801d0ee21e7405283e10216043442180e914260b1444189330782002c01d88250aa2155c2ed805308f206d424e846a824f09ac1558aea819f007415e84ed0a61012e001801d019e1ed40258a970e69012e001842112320074001806f0f8e049c38080cf0f6a1dc43ce89110b9e1744404802300962b142ed85df100203440ab846106860baa093c0030842) (ReplayFast.packedGroup 6 0x3040a187c107ce026402787bf003605d4397404f81f214b43ad4027820a017200dc01b0eb6000c3e1870d004e006c3ad804f0f4a002c35f826d01d2093c14980030f86146c3db869902061f0452c86dd12aa052a074c01b0eb6013c3d2800b0d7e1a64013826d01d2093414987150d32006c3ad802700061f0c02787a500161afc08187c10a361edc52c86dd07c214643df895501e503a612480e8820709b414b8b9f01d31f54087404f80361d6c00187c30a261f0400d875b00061f0c07481030dba0f9c0274103804e1a642f4834481d3006c3ad80e90f5e1a6400481550206026405e81c70d7d040e00d875b00061f0c0138251128e09b438a812301f7121c0ff8a7e81e7120c00d8a7f0eb503a600d875b00061f0c28c840f1655009e07d884f00361d6c00187c3004e013e28d87b6804f03cc38a801b0eb6000c3e1874501d21f04270822f0f221dac16185cf0ba2200410f880904fa09fc28c87bf009e009c36e404f809e03ea079c01b0eb61afc00187c302461d1407487c101f607fc08187b7126e1ebc28c87bf02ae03cc36e83cf02920972081c01b02ed03ee07d801b0eb6000c3e180fd8a261f0207dc7a501fa006c3ad80030f86002c35f874509c213cc07d865b0f7e17640a689110df503f607487c101f611f43df40fb80361d6c07cc003025d03a600d80838eb6000c28987c280df139c283404f817e043200dc26701060a843e0851d0f860a343a2801b09aa138414f86dd0a5e2c643db401b803600b628e87c28037020c14e871505421f0429687bf051a1d14270822f053e1b743b5869709a2006c0678651043e210408188e900de09fc28281b901fa06f406780e90cb1006e3c8876b0d2e120c270822f08da23040a286510cb6196407c80fb01fa087c42085a905da23a4016806f0c26185c30e81b90a86176c2b1804f07de081c1af833b0036074a041c083049905ee3db852f02ef146c3e180030eb505be44c877c829b223428c81530ef9052e1f38b0c821b0a9c0864149817e02e43d2800b0d7d051613f882d09e5050e2928523005d04d600180370f8504be28c87c2824700dc35f410d8d322382085c04b15ad040604d818a81eb034405585fc819f0f9c56840b3816614b406740e18d9a2cca067c7a7019e09cc44c40cf8a4a1f1428e87c7076a0af439c850d0dbe0f9c43280bd0e622cdc062c22703e902ce37980938a5a1e9a00bc06f002e23a413f850508d2053404981b2812301bc00b84a9064623a428280910296151203fcb69071900861c482e100410186291851300c100be289802e80c3050c3b04053836e031201dc9410e7222543ae851900a61ac401d80610eaa22740a1871f016601fc53240b3854e000600086ce80ff227444a875d0a32014c03081430e3e00ec03f84d701861a0c0a2407f92821ce444e88950eba146402986b100c21d5403e875702861c7c09a807f0fb60bbc1e3407f8e9e13641358bb680c322543ae851900a61ac45be803b113a1ce44a080610e3e01fc39b8a670eae0ea4580840f0dd602cc05f86cf12a20a6c32840b38752219417789a480ff21cc28c8053052605f412684d716fa1ac4341817b11d604bc1cf80850ead01863ae8941112a1ce444e851900a61ac45be807f0e6e00ec3ae8519128201841b8407f844e136c5338757075217c4059407d87be1034304403b81c222543ae851900fe1c1c44e89410e7203d43678295019e1d5403e8757007622dc439403b8a32014c375845308be1d6c01d874e819f0a541ba80bf1242033c26b86eb08a60e2c484875a81eb229432c862500a61ac400083e70eaa20ec3ab8b01081e1bac22989690eb50386383889d12821c7c04bc227016901fe3ae8737113a250426d85190e722254029822f0d62299c3ab807f01c21c7c0a183a9041d01fe39c889d0e6e1d7428c889500a61ac45be8707128201fc04b875480ff1a043a6800100fd025e39b8b7d012d01fe11784db07be261c32886571002087c42085ff149a241447e827f04fa00b42828961163e0f040dc853900fe0c6a070c739113a01443588a670eae1d7428c8b7d1282136c375840f0eaa0f7c4c386511002210407a84450645025e38388a5056a19443ab880110820ea45aa896080fb1ce4425889c80a30144427875480a32a843a7805108b62252028c74f05b21d6402984490ebe0f7c5cd83af0eae0db41bf85ff0cae014423e889a80a72df4017405188da2c8427984f909c20f9c39b8a590d9d008e26e847709e100061f680a50ea21d3409586070af21884216881f0292180c2ff858b0cae042c08688a10bca008c27c84f5024601f419884bf098a13742f785db0ab6161c2fa86130202105c000809700a603841cb848300a1052605283ed070e04ac0cf8621103e101c2bc80a513e21d5c1cf83ad072504ae3f688090871043e136824d1702041c193843681e316bc32880f10479036e13f81230a0d01a62438068818b029417f407b80061eac00586c480df09f40f4850480c305443b084af0e7222542f2802f0cb61ac4418816280bf000c4d4404582d2121c2ce85d10c56110201bc513003b007c37f801d0066138428c810e804f03f41f3894f09f2096424084750189007600f8037004e0af406e801d0dce09dc55d86f701a205dc0518b82803b007c37f8037004e007437b80d10a32)))) (q (q (ReplayFast.packedGroup 6 0x943ac82a3043211cc027864302f20702018c0f3005a1af404c8811024e1fa432b80310fcd00e613882cc80630ce411480f309c204243c6876904fa09fc23383bf07e204840cc402d825600943ac82a302120864079813d00720cfc39682870e86138411480290132190c40881790b5e1fa410f865704fa263c3f34029845203cc270812b054607243b486930062015c01687bd01220f3c08c80f70262051413f802908e6171c0f787e905ea0772048c22909c2054444f812703ea1944400821f10820242018c22909c2047c08b83cf0b95009601281050de61af2012c10f0e5a03cc3d180d700621b6c012865b10622d7a018c1350061035e0798ba9025e041435e8151057a14642d04031820a00c43de85190e8603cc06b87b8826b2e34095c12b025f043c396403d828200f2095c12b021b12bc086412b844e03cc38987b9090604ac35e881b0fd2195c23687bd08ba00dc28e8758825704ac4d586f8825709d43dc84d907760ff2013c31f07ee009a091c26d1245043e32180c702461be408786bd111a2eaa091c457021b1ce442a810c821f2dac227810f0f7a044e0018738821f2dac28e8759020603b2086c0030f79041600187bd0207064c01b40fd97221b6a079c91900061d1a074cabb01b3064c13882750eba1b0400180370f8d030606083b50d8209c455d80d10f61030613884d88167289429940a78432258a04ec1c503b6041a03bc0b30d81001e003845880e7001c5a94071800e03a2035c00701b101760038216809f001c09b402f800e2342016c007056500ae00382ae8053001c03b402587da13e2004c009000f00a407e80f3000e009422a861a804b00bc027802d00d603f402e836b005600941dd830e805f001c038802f0c3501c600380fd013a09c429286410c7a1474317805d005a190c039807100d6029c44c863500fa21d204ec0fd00ba064c003809c805303f402e8193000e01cc0158029018211bc256851d013903f6003862708ba001c44287d90a32000c31740f380ba1a72077c4430225004e0c8801281d323c400940c985de004a063c4330025030622680128177110c21b409b8862004a041c44305e500be22d869d00ba00ba027c007009e026c3398083013b21cc04e866b04ea001c439807300d600a401281ad035608940ad817f07ca19ea04ec007000600dc3174083800e00b4321804f00d600ac012809d0d2202ec343830d07660eec31d863d0a3a1a9403e80828177013c190851d0d3a01cc0158029095a11542268698813b00b402780a7013a1a1a053c06b005600941d6830c813b013c22d869c805b00b42978682805b001c016409b809e117434e40838a4a1a82027c007095e0174339845f0d0e0da402783bb076618f431d800b0fb10176003805d0a3221cc00186a480bb00a4012827110d9013e0158025061d00be22f8672805b000c28d862e802f087c42088311022005c3fa401382f6004c017401b89ce0242009c0130d7e2bcc0634013805a1d6c00983cf009e1efc00d872f0f221dac34b8003026a03043e185d10a261f8440487c109f204b4240847509ea137c2f5402d81d21e9400983cf00361cbc02e80a3014e026c01686dd0f820ffc1fb832908c614743e184db130e194432c86250f86004c1e7804f0f7e006c39781510f221dac34b842d084e0d6c20587eb04560dca02ec013079e006c39785250a3a1f043e1815f130d00b600d872f014602ac016402f809e2caa016c7a508021b72009c04f165600bc3e0802d0d7e006c39780130a3a1f0c02e804f0f7e2b3c3c987a509b609c423e84f302de1964312840d0971004e02787bf005e1f0400d872f005a1afc3c8876b0d2e1d6c09a801301821c542e887e1101204b45628ae3098e138411f874501460272017c525010500b602e802d09221e92016c01b0e5e00b43e08151084202ea016c01b0e5e089c1ef802f00ba25ec30086dd01fa00b44c3884b0ca21ebc10f85bb03ea09cc09d83af01de03242548745052203cc08c40fd87be013c3df880901f213e43a28483172500be00d872f0eb600bc3e083df087d00be00d872f02a2108401740f987be227a079c0f700361cbc0b8823b172617343a2404b809617aa063c77d009e054a02ec05d0f4a03cc07c83bb018e00fc26082e4818f1e9400d872f02a2108405d87c107be026406387450452227c32d883101f9031e37d801b0e5e054421080bb0f821e941ef8099009e1efc06383d50e2a120c0b3898b09f1031e00d80c681fb006c11f872e81f3006c3978151084202ec3e083df013203e426384c512ad03e61ef877d009e1efc1b0812b0c42109420382f315821a143d740f380ba1e9435f80e98036002c3ad85250f822b3c39740bb8a4a00ba02ec05d0e8a03a43ad80030f8603f404c801b0e5e03cc05d86dd07ce049a079c04f0f7e006c39789e5024503a602e87450132013c3df801b0e5e14940b987c08183013c3df89110269017600d872f00ba1c5407487c1009e1efc24180c10d7e02643c8876b0d2e1fc400987e90eb6195c236802c81d3017406080990e2a1afc00d872f0a4a1d6c4f181348183017438a8099009e1efc00d872f01761b7407480c10f8103a60af80ce8183006c39782270842054428985a10e2a006c39786dd009e1efc29287c1019e27ec32d405d87aa1b7400d872f02a2) (q (ReplayFast.packedGroup 6 0x18c51a8879116e0412031c0630222017c38c83e7003e03dc07882670e361c5c32c8625110620ec08b870a80c7044402f871907ce03dc38d84db13061c5a00fc70301ea03fc02f871901ee1c5c08887090cea1c1c0788063006e0b242e887e1101204b4562801f07c602da07ac0f504e2043a07ac703021a017c38c80ff0222226438780f5022f168c388410d81ee043438b40f581ea2afa08ac0ff01fa1184372405f89da017a088c0c90e0e000c043871a81ff1aac07f810f8dca03dc22e8716821b116c385410588ba1b9202fc71900be25f207fc27501fe0cf438540ff88b603dc38b40fd8006040c38d40f78a3214b438d80030e0d012e242804a81e7287437040eb94be03e2071c3bb1029035e3d386d70f5211f41f384f8819f0cb43e440a983fa136204dc3df0156086c26388b512650236259800880a715cc38d400f80a61eac046800f0ec2098c5768aeb0dc60a7438d893f0e76226424180430f05003e00786c500a61eac135840f0f6a06743a582bf15161b8c38d82c3001e1b1402987ab081e1ed4068826b113202342e885d3101215fc071809910ca029c1f388c4811b1f24135800f0d8a014c3d5808d0ec204743a5822f0586173c4008929081e1ed2046c26305422baa029c08d05b21e0c00786c500161d84131852515da168c3e486e300a61ed2046c00f0d8a002c04689bf0f91023604d85ff0cae023437180a9001e1b14005876110de1d2c39d8a8b019e1c6a054c00f0d8a002c06487608137003c362800b011a1b8c052838707da0f8428a87c8811b003c362800b15da1d82007c269111a1e0c52a800f0e36116c3e388ab01d61362007c88d04d2003a045c0d709b1020611781a680db0f9c0fa400f8f0601b4007874b14b21b8c040808a80db01b43c14017802e0e2a007c5210f92121c27084f30cae003c045c84f0f55003e24382d9001e056c316400f8102003c371408180da0b6406f852107c21f2424384f90cae17fc26c837f075e2432033c0030dd5019616f85dd00b1018e001820b040a00dc38d401f803e022a025c01f0095018600f8ab480b7007c0904059803e17aa02bc52500c1006600c80d30172006401a8873054e22da00cc0b9006a002c00186c500ae006423980b9001618f40ed86af0073138407f40198172002c31e81db0d5e006402c86c30072087436081f7033501660be808d03c900e605c800b0c7a05f400186c5054e00e402bc5130d8500e600580030d8a05640ef811503b61abc270822f0d52044402c80c7086a03cc194836d079a106c35d40198172002c31e817d054e006201ac6ab00161c1a00fc0f70f32016c3c2803907be28cc310880912da007c02d878501ee1e6401a80570d6d007e00f872500b61e14133826d0135016e032805b00c61e2403386b680c7018c00f8725017a0ed4432405b803e1c9402d840f0de1016e031805a80cb018c3b9845b0f2a1464268879c80c7007c392806315421ada031c0650f12018c033c34b06920202032c0dd0766007c39287db0de2114c02740638766007c392803901ee1e6418b83150626019c03280630fb61bc426a80a901fa1d44001879d0a321e54105867d0daa02fc12e83f709a601fa07ec01f0e4a099c2d140398192021c01c40f7804a0c6204dc75100161ada03fc09b00fd03ce269821281b7139c06d408589aa021201ec26f007901be268806e81e3108429840ed8842107200bc3fb002d037e295801681af0ee400b40c98a5e005a053c3b1002d021e28d801680b7117c3b9404f81922c0200fc04f00b6007c3ca4079876e005a00fc0df003e1e64016c5130a4a148c016401f832613b403c827504e21adc3a88003003e1e7203cc15100f21adc04380350f09021e1a5834915761e24040c08101a20e62040c04f002e15b430f8a18806b013c00b84ed00160f7c3a88a330a3a187c3ce8841006901e60a8805780ae136202dc52d0a3200b202bc34b06920d1c1da83af07721e143c4801707be0db42a4404f8a3614bc01cc79d00061d42018c101021500b6014802d00062d12016c0290006113c3e385210f9200c423b8485005200b449240318052000c22787c70a4200c43e4402d8fc220240164031805205442d080030d8a01ec01880d10f6a02044924031808e00a2016c1510b4200a400186c502021dc4351879d002e042c045402980760096004844f018d005e5b5801701d9006e2708350802f005c27f8025127d005e08687bd01e6006c3a1812b03921da434987b900521cb400b89d101e5005e114815109c2194400b865a805304ac01287590c86098c14e815c803704ac0128759051e190c053801b02f208640e2805b010e043c39680250eb204ac147801b0db6086407987690d2609c429682cd0f7224fc01584db00f2072c3d180290132028c35e83b5007900a626d81510fe2068c2d787e91082195c2838505066613cc0928352803704ac08480fd025600943ac82a300361cb413184fa803700b435e80f30452006c2e3821f0fd2194446b804f0fcd006e09580250eb20864018801b059600a200dc0f300721f9c328865b1002210441888110fea08a40a8812b004a07243b48693003624fa027c22901e6042409580250eb207243c687690d2611f424284770f72147c3de80f1108205440488b1100dd00e609580250eb20a8c10c80390256) (ReplayFast.packedGroup 6 0x9b41338001014e0282006c0e309b10016002803300ba0082002c0050002001c046800d01da005c289801d0d721b0c00c804a803b001400680ed002e144c00385190002023405c801d15421b5c3d483e7004600ac310880901ad00ae4418776803b001400680ed002e144c00385190046007404680f90cb6176448884e100020264560845b1542038c3ed86ee803b000405c8099011a1b841f0833d0f02220c4248912801b00140008099000e0234015851d0a4a025428b800d0c7618bc27386410c3218cc4508ac10ca218d442083af131a01ba006c02b1491001606e8001000e030c01e80208003000413380b2800300040038005003a003437a401d8006001c3d5851916ca144c0118a610066017400e402788ba008a002c001001600bc002805d0122012436186ff04da009a024c001001600bc002803d011a00cc0248aa1009705843534049800200bc00b800b00921aa435a851908b60042024c001005e09b401380030dde116c07a400581621aa41368004805f007400b8007011a024401e802f01e6002c3618aa10a321e04011820b03a900be02e8033002e02340b085190169005e0018007011a01ec136805300ba024401e80330f9205843714001800e023407687551762024401e80010ebd001e00b804b005e001c4df826b0092019a003c007005d012e292802f814a002400b808d00ee00bc3af803b0d9e0124375826b113203da017c02b011d008604a8008802f005c001862f001e1c0422980c6803b024c004401780e20234289801d017602f4004801707522c0404180ad0041005e038808d0a26007405d800902b2012c05e80bf0a3201541358247006e020402f8107005e125400b808900d1020601980d501021b0202ac08d012a017401980d500a902ee1c5838f0766135c1288acd017502d601e80f314c228ea046c087011902ce015824e814f0064061408d81be0324012808c801b003425e40a580960022050c07b0ea902764ed87c5110a08e40eb827b09fe02341508860803f061c00f409582ba007a009c013003d001e003801e812722c400f40778966007a03ac219003d01ae0e4818080d3077c00f405d8526007a025c17d003d00f6153801e80570a7400f40238f4e1f14015803d0f8e023413380110dfa012c3608023003e01a4070877f0b461ec2025c0110dfa01f43d884d9075a17e201ec51d0f4e1d7400586c100221bf422f8aa10efd00ae04380c90119008e14e82650129005e0cb801e802300443ae808d02061b0406c8017109a1e9a00bc0d9002202343ae81030d820cf43bf808709b20ebc3d8836d002e0f7c3b6869b05b20dfc30185ff1062195c011802b0e621fcc1b784f90342012a015c3df06fe17fc32b84f901d6121c0198a8b003d005e008875d0006276a008c01700561b0415e80110dbe01d4398888d173a07aa015c02b0e62005c06e80a5013a1b7a015c0c9002e02ac15e894107be180200bc2bd01b2024c07487b1002e00cc0598731044e250439d80c90bda1b7c05a8072802f0af444e80170dbe024c07487b1128617b40644017812603a406082bd014a1cc439d84a90b7616f43f086631282204404c87b11666005a008c07700560a4401982a50f8a02943988109057a1cec00880c880570af406489410a3a1f1c26d80a50e6201dc36082270276042415e80d907be00440198b3f109613d43d8865b075e20c44fc809900d600f402e802b059900461ef84db044e1b040a8876d0d3603e442586510cb6195c400821f108220c42ff827f0022036c21d888704c2053c05084f70486243c111815b035e1dfa050c0a10b49029606c829f02c90276360800b12821d74064873b013a17fc1cd409d8d82029406c800b0eba03244a0819f0f62168c489877e80eb1d744a0873b09b6072a035c26f00ea04e4035405f850a0a0c07783cb00be1442048c2a9003d016e036805a80e701cc00f408d8f8e000c01d405b8fea02441e9805a80db089c036405b8fd2195c2d7821f1002089c26d889f0fce12a41f1805a803b007400f4017814e005a026c04d0a5a1b02026c84b0d7609c42d18146803b033c0018519013a00cc00e808d08ba276c0b086de806f00dc354401d81fa033c026801d0d5209b4477404d81fa033c04e80330206013407f86a702c21b0a07fc26b11dd033e067875f01fe1bac13581050d9e013605f804c820b22643a7816b007502761498009038a193c04e40ff819e012207ec17d001103de0b5874e81eb280438040ed80a21ac206ac19d0db205843d940cf853a099c0ae800880f302dc03c407f87be13c203cc0cf0e6a000c435807f0e460eb439583b30e5203543568079019e1cd4001871f09b629b423e852d0e61035639183bb00fd033e06786ad0a321cc403f83bb01a9033e28e871f0016040c394807f0766095205bc78b0a5a146438f80030e6901fe03f871f00061cd428c873103e6040c09484d880ff14b426c873104e207ca034c4db07be05a403440639282000c4ed8519019d017e09980ec80b3114c038403589ba137c02c4027801a094200fc0ff01ba017c38c80f70e2e007c11c80630a3a1c1c01a80fd0e1e1b9405b86c9017e0454530870b00660ecc0f3802708a601fa05bc0ff00c6147438380fd0dca03dc38b811100be1c641f3891115ce1742031c05f01ee1c5c00f811101e2))) (q (q (ReplayFast.packedGroup 5 0x1cc0194013800e0012005c00b04da00d2005c0370dea004c375800b0d52006455086ee8027004c430803f00d6000201fc013011d00de0098123006a1854126403584ce00da009c03f00261bd44268035006f1bac0018037004100fe01a86eb000600841368036806b004c37a8267006a226437740358002001c00282a10dfe120c14f800f00860322009c013006a03243754035800600c604380208027006437780130dd6002c55086a880270064377800700621bfc000800509060f7c27c86570bfe099c14f800f00261aa40cf89fe80271474009403185421bac001802f8a260082009c007002600c41ba802309da0272009c03106ea0084001801300ae149402880788027008401a804108fa00c426d807f0cb2189422d83df002620ec0714013805e00d2004c03f00260022020c44f136d00d6010808b000609d41398308806300d4018802108ba00f60018940806b00c4010800310460084001803d0a4a00c437986fe8063001c01883bb076a08da018c021000600c408980350eaa008422e8003007b1bcc3754035819200c6276802f800e2224078402b84e62132010c007004a1f1a00fc007003b113c0024019800e116c002400f800e1b7c08d800f04ea09c435386cf0206000c371400f800e1b7c00786cf00061b8c08186a708b60cf4369400f8192003c36980070ae1003e3f788990dae168c28e833d0dc6007435340078a3212bc296803b00060064371800f000e1b1400f870104d601e40b185b50c4a240c05180df00f602bc3da83a90a4201043e4401f800e14b40c9800f04ee1464257852d0076000c00c86e301be027c00083e701f5006606f84af0a5a00ec28c80030a421f2400386c50ee21a8c007801f00421c041358079124a1f840808018804301ec00187b507521f24362802b004201e400080bf10b20112010c7c90ee21a8c010402b832617442ce800104ed00863f082410031007e01d80030d8a1f24068804700f2000424380ca80331f84404810b0031007603e86d8801f12bc00e800f01be1464001800700f622643c18771095e018c16185d1101200660308b1b0069003e16185190006001c03d88990f0617443f089490a32000c003807b11321e0c36287710d46003c01880b6800f14642578007003201e400f800e803312bc00c801f80060076296803a803312bc44e8519000e09d411c82bd0151001e28c84af000e14b401d80030e022a8400bc2fb00f1001e2968519095e00ec0018b3c800b004437e4001800e00040028267002e144c28c802300321ea413586f50eaa09b450886d7003e29840194019800e00141368267014e000200bc007000a) (ReplayFast.packedGroup 4 0x5b404683df018900161ba80050119000e0018028800b0054002800909b60044009800b0dea1aa423e800d00f10046009845b002600540038001000a000c014800900f2004435c82710eee168c00a80850f41004623e801509b60134006c0ab013610f45354009800e000403c801f005a26da002c015000a000c01482730026007c43b847d002a136c1ef845b00fe1964312801510760032002c015000600a40038005095e000403c80dd089e005c03a80090021005e0228b66800b001429380168023116c0168780800f01c42278019002a000c01d80070022099c00e84ed004622645b3401980f2006400ec03d0029006604b8014802f001c3e2401580e200740108015004a010200ac02f002a002c00a80d300621bfc0038655027e005400986e701a6005c0b8803f0dcd005e00a86ff01a6001c32a803901cd005601a801701a60064018800106ea2ed4243816903fe039457c8b1b058617442d3862b03a6117c22080150085006601380310032034c00380170dfe19541ef80cc802f005c069401d88a60072022c88b0d51009e00380270015008628f802080870b3c0324041800e004200cc0190ea900fe11382050f0d00de003869a806b001c2b24033800e1db200cc0070f4e000c010845d0dea040c35c827508b60cf43bb400f801e)) (q (ReplayFast.packedGroup 2 0x243b2803300561494003800100f2089c0a886b3002a00143b282d305a21dbc26d856908b6181c22787630fa6013c3b340098a4a002400f8070801300d400480790017001c0004009811a0054003816d001200dc005400980360022005c05b0013001c0074005800a01640044005802a0014003800100f2) (ReplayFast.packedGroup 1 0xe2002c03c80150006007c2928001002a02340b6806d0069000600a8003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294913 : (runProg 6 (evenMask 217) (s2294913,get4 s2294913 0) p2294913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h16 h27 h28 h30 h31 h44 h50 h52 h58 h64 h66 h73 h113 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2294913 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1194,Z2374,Z3713⟩,⟨(R u7 Z341 7),(R Z1473 u31 31),Z2767,Z3909⟩,⟨(R Z625 u5 5),Z1831,Z3225,Z3998⟩,⟨(R (R Z913 u66 66) u114 114),(R (R Z2140 u44 44) u58 58),Z3443,Z4112⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1225,Z2435,Z3759⟩,⟨Z450,Z1539,Z2815,Z3936⟩,⟨(R u7 Z716 7),(R u101 Z1892 101),(R u128 (R u124 Z3301 124) 128),Z4020⟩,⟨Z982,(R (R Z2220 u105 105) u123 123),Z3522,Z4132⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1312 u28 28) u58 58),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3835⟩,⟨(R (R Z487 u66 66) u73 73),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u57 Z2921 57),Z3956⟩,⟨Z801,(R u101 Z1936 101),Z3325,Z4057⟩,⟨Z1050,(R u37 Z2291 37),Z3579,Z4160⟩⟩,⟨⟨(R u7 Z304 7),(R (R u27 Z1367 27) u31 31),(R u52 Z2666 52),Z3882⟩,⟨(R (R Z568 u16 16) u44 44),Z1749,(R u57 Z3112 57),Z3978⟩,⟨Z869,Z2028,Z3385,Z4078⟩,⟨Z1129,Z2342,Z3645,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1199,Z2383,Z3719⟩,⟨(R u71 Z363 71),(R (R Z1498 u89 89) u125 125),Z2773,Z3920⟩,⟨Z652,(R Z1865 u116 116),(R (R Z3235 u31 31) u64 64),Z4003⟩,⟨(R u27 Z926 27),(R (R Z2164 u105 105) u122 122),Z3452,Z4116⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1242 57),(R (R Z2459 u16 16) u64 64),Z3764⟩,⟨Z455,Z1544,Z2829,Z3940⟩,⟨(R u71 Z736 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 Z3306 128),Z4025⟩,⟨(R Z1019 u116 116),(R u124 Z2252 124),Z3534,Z4138⟩⟩,⟨⟨Z258,Z1331,Z2613,Z3854⟩,⟨Z493,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u57 Z2928 57),Z3961⟩,⟨Z811,(R u37 (R u7 Z1971 7) 37),Z3333,Z4063⟩,⟨Z1076,(R u101 Z2311 101),Z3595,Z4167⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1434,(R u37 Z2716 37),Z3895⟩,⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z1773,(R u57 Z3123 57),Z3983⟩,⟨(R u50 Z877 50),Z2049,Z3395,Z4089⟩,⟨(R u7 Z1145 7),Z2346,Z3663,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1205,Z2392,Z3746⟩,⟨(R u1 Z389 1),Z1529,Z2795,Z3924⟩,⟨Z683,(R Z1870 u116 116),(R (R Z3263 u123 123) u125 125),Z4009⟩,⟨Z947,Z2170,Z3495,Z4122⟩⟩,⟨⟨Z155,(R u57 (R u27 Z1250 27) 57),(R u121 (R u113 Z2525 113) 121),Z3820⟩,⟨Z460,Z1582,(R u52 Z2860 52),Z3945⟩,⟨(R u71 Z745 71),(R u37 Z1909 37),(R u128 Z3314 128),Z4030⟩,⟨Z1023,(R u124 Z2261 124),Z3564,Z4143⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1338 u89 89) u122 122),(R u52 (R u50 Z2650 50) 52),Z3873⟩,⟨(R u27 Z503 27),(R u37 (R u1 Z1672 1) 37),(R u57 (R u27 Z3012 27) 57),Z3966⟩,⟨(R Z833 u49 49),(R u101 (R u71 Z1997 71) 101),Z3352,Z4068⟩,⟨Z1099,Z2330,Z3615,Z1099⟩⟩,⟨⟨(R u71 Z327 71),(R u124 Z1438 124),(R u101 Z2742 101),Z3899⟩,⟨Z596,(R Z1813 u97 97),(R (R Z3179 u58 58) u64 64),Z3988⟩,⟨(R u50 Z882 50),(R u57 Z2074 57),Z3415,Z4101⟩,⟨(R u71 Z1171 71),Z2351,Z3677,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1219,Z2408,Z3755⟩,⟨Z440,Z1534,Z2806,Z3930⟩,⟨Z701,(R u37 Z1883 37),(R u128 (R u124 Z3295 124) 128),Z4015⟩,⟨(R u52 Z974 52),(R Z2195 u44 44),Z3506,Z4128⟩⟩,⟨⟨Z161,Z1288,(R u52 (R u50 Z2553 50) 52),Z3825⟩,⟨Z478,Z1595,(R u52 Z2878 52),Z3951⟩,⟨Z790,(R u37 Z1913 37),Z3321,Z4051⟩,⟨Z1032,(R u124 Z2268 124),Z3572,Z4149⟩⟩,⟨⟨Z293,(R (R (R u27 Z1363 27) u28 28) u31 31),(R u52 Z2657 52),Z3878⟩,⟨Z526,(R u50 Z1726 50),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z3972⟩,⟨(R u113 (R u65 Z856 65) 113),Z2022,Z3375,Z4072⟩,⟨Z1112,Z2336,Z3619,Z1112⟩⟩,⟨⟨Z334,Z1447,(R u50 Z2760 50),Z3903⟩,⟨Z602,Z1819,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3992⟩,⟨Z891,Z2124,Z3433,Z4106⟩,⟨Z1184,Z2365,Z3703,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1196,Z2375,Z3715⟩,⟨(R u7 Z344 7),(R (R Z1495 u89 89) u125 125),Z2768,Z3910⟩,⟨Z628,(R u52 Z1834 52),(R Z3232 u64 64),Z3999⟩,⟨Z917,(R (R Z2141 u44 44) u58 58),Z3445,Z4113⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1226,Z2437,Z3760⟩,⟨Z452,Z1540,Z2817,Z3937⟩,⟨(R u7 Z720 7),(R u101 Z1895 101),(R u128 (R u124 Z3302 124) 128),Z4022⟩,⟨(R Z991 u28 28),(R Z2221 u123 123),Z3524,Z4133⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1313 u30 30) u58 58),Z2594,Z3837⟩,⟨(R (R Z488 u66 66) u73 73),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),(R u57 Z2922 57),Z3958⟩,⟨Z807,(R u101 Z1937 101),Z3327,Z4058⟩,⟨Z1051,(R u37 Z2296 37),Z3589,Z4161⟩⟩,⟨⟨(R u7 Z306 7),Z1431,Z2700,Z3883⟩,⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z3116 57),Z3979⟩,⟨(R u50 Z871 50),Z2029,Z3386,Z4079⟩,⟨(R u7 Z1135 7),Z2343,Z3651,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1200,Z2385,Z3722⟩,⟨(R u71 Z365 71),(R (R Z1499 u89 89) u125 125),Z2783,Z3921⟩,⟨(R (R Z675 u16 16) u30 30),Z1866,(R (R Z3236 u31 31) u64 64),Z4005⟩,⟨(R u27 Z928 27),(R (R Z2166 u105 105) u122 122),Z3458,Z4117⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1244 57),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3776⟩,⟨Z456,Z1545,Z2855,Z3941⟩,⟨(R u71 Z739 71),(R u37 Z1906 37),(R u128 (R u124 Z3307 124) 128),Z4026⟩,⟨(R Z1020 u116 116),(R u124 Z2255 124),Z3545,Z4139⟩⟩,⟨⟨Z259,(R Z1335 u89 89),(R u113 Z2632 113),Z3861⟩,⟨(R u27 Z496 27),(R u128 Z1642 128),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3962⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1973 7) 37),Z3337,Z4064⟩,⟨Z1077,(R u101 Z2317 101),Z3596,Z1077⟩⟩,⟨⟨(R u71 Z319 71),(R u124 Z1435 124),(R Z2722 u49 49),Z3896⟩,⟨Z587,Z1788,(R u57 Z3124 57),Z3984⟩,⟨Z878,Z2061,Z3397,Z4093⟩,⟨(R u7 Z1148 7),Z2347,Z3665,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1209,Z2394,Z3752⟩,⟨(R u1 Z392 1),Z1531,Z2799,Z3925⟩,⟨Z690,(R u37 Z1873 37),(R u128 (R u124 Z3291 124) 128),Z4010⟩,⟨Z970,(R Z2191 u44 44),Z3501,Z4123⟩⟩,⟨⟨Z156,(R u57 (R u27 Z1251 27) 57),(R u121 (R u113 Z2529 113) 121),Z3822⟩,⟨Z461,Z1588,Z2863,Z3946⟩,⟨(R u71 Z746 71),(R u37 Z1910 37),Z3317,Z4032⟩,⟨Z1025,(R u124 Z2263 124),Z3566,Z4145⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1339 u89 89) u122 122),(R u52 (R u50 Z2651 50) 52),Z3874⟩,⟨(R u27 Z509 27),(R u37 (R u1 Z1677 1) 37),(R u57 (R u27 Z3014 27) 57),Z3968⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1999 71) 101),Z3359,Z4069⟩,⟨(R Z1102 u30 30),Z2332,Z3616,(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 Z328 71),(R u124 Z1439 124),Z2753,Z3900⟩,⟨Z597,(R Z1814 u97 97),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3989⟩,⟨(R u50 Z883 50),Z2086,Z3424,Z4103⟩,⟨(R u71 Z1172 71),Z2353,Z3689,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1220,Z2420,Z3756⟩,⟨Z443,Z1536,Z2808,Z3931⟩,⟨Z702,(R u37 (R Z1888 u5 5) 37),(R u128 (R u124 Z3296 124) 128),Z4016⟩,⟨Z976,(R (R Z2217 u105 105) u123 123),Z3510,Z4129⟩⟩,⟨⟨Z164,Z1296,(R u52 (R u50 Z2554 50) 52),Z3829⟩,⟨Z479,(R Z1604 u91 91),(R Z2883 u64 64),Z3952⟩,⟨Z796,Z1931,Z3322,Z4053⟩,⟨Z1038,(R u124 Z2269 124),Z3574,Z4151⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R u27 Z1364 27) u28 28) u31 31),(R u52 (R u50 Z2659 50) 52),Z3879⟩,⟨(R (R Z540 u73 73) u91 91),Z1730,(R u57 Z3106 57),Z3973⟩,⟨Z864,Z2025,Z3380,Z4074⟩,⟨Z1123,Z2339,Z3620,Z1123⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1468 u30 30) u31 31),Z2762,Z3904⟩,⟨Z605,(R u52 Z1824 52),(R u128 Z3200 128),Z3994⟩,⟨Z892,Z2126,Z3434,Z4107⟩,⟨Z1187,Z2368,Z3707,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1197,Z2379,Z3716⟩,⟨(R Z360 u16 16),(R (R Z1496 u89 89) u125 125),(R u50 Z2770 50),Z3913⟩,⟨Z635,(R Z1840 u44 44),(R (R Z3233 u31 31) u64 64),Z4001⟩,⟨(R u27 Z919 27),(R Z2142 u58 58),Z3446,Z4114⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1232,(R (R Z2456 u44 44) u64 64),Z3762⟩,⟨Z453,Z1542,Z2821,Z3938⟩,⟨(R u7 Z723 7),(R u101 Z1896 101),(R u128 (R u124 Z3303 124) 128),Z4023⟩,⟨Z1004,(R (R Z2222 u105 105) u123 123),Z3525,Z4135⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u52 Z2601 52),Z3840⟩,⟨(R (R Z490 u66 66) u73 73),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R u57 Z2924 57),Z3959⟩,⟨Z809,(R u101 Z1941 101),Z3328,Z4060⟩,⟨Z1054,Z2299,Z3591,Z4163⟩⟩,⟨⟨(R u7 Z315 7),Z1432,(R u37 Z2703 37),Z3885⟩,⟨(R (R Z570 u28 28) u44 44),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z3117 57),Z3980⟩,⟨(R u50 Z873 50),Z2031,Z3388,Z4085⟩,⟨(R u7 Z1139 7),Z2344,Z3654,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1201,Z2388,Z3724⟩,⟨(R u71 Z366 71),Z1527,Z2788,Z3922⟩,⟨(R (R Z678 u16 16) u30 30),(R Z1868 u116 116),(R u128 Z3245 128),Z4007⟩,⟨(R u27 Z935 27),(R (R Z2167 u105 105) u122 122),Z3479,Z4118⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3778⟩,⟨Z457,Z1546,Z2856,Z3942⟩,⟨(R u71 Z740 71),(R u37 Z1907 37),(R u128 (R u124 Z3308 124) 128),Z4027⟩,⟨(R Z1021 u116 116),(R u124 Z2257 124),Z3550,Z4140⟩⟩,⟨⟨Z261,(R (R Z1336 u89 89) u122 122),(R (R Z2645 u116 116) u123 123),Z3866⟩,⟨(R u27 Z499 27),Z1653,(R u57 Z3010 57),Z3964⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1974 7) 37),Z3339,Z4065⟩,⟨Z1082,(R (R Z2325 u105 105) u125 125),Z3613,Z1082⟩⟩,⟨⟨(R u71 Z320 71),(R u124 Z1436 124),(R u101 Z2729 101),Z3897⟩,⟨Z594,Z1791,Z3158,Z3985⟩,⟨(R u50 Z879 50),(R u57 Z2067 57),Z3412,Z4095⟩,⟨(R u71 Z1163 71),Z2348,Z3666,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1212,Z2401,Z3753⟩,⟨(R u1 Z395 1),Z1532,(R Z2800 u114 114),Z3926⟩,⟨Z696,(R u37 Z1879 37),(R u128 Z3293 128),Z4012⟩,⟨Z971,(R Z2193 u44 44),Z3503,Z4124⟩⟩,⟨⟨Z158,(R u57 Z1253 57),(R u121 (R u113 Z2532 113) 121),Z3823⟩,⟨Z462,Z1589,(R u52 Z2866 52),Z3948⟩,⟨(R u71 Z749 71),(R u37 Z1911 37),Z3318,Z4033⟩,⟨Z1027,(R u124 Z2265 124),Z3569,Z4146⟩⟩,⟨⟨(R Z272 u5 5),(R u27 Z1355 27),(R u52 Z2653 52),Z3875⟩,⟨(R u27 Z512 27),Z1712,(R u57 (R u27 Z3015 27) 57),Z3969⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 (R u71 Z2000 71) 101),Z3372,Z4070⟩,⟨Z1108,Z2333,Z3617,Z1108⟩⟩,⟨⟨(R u71 Z330 71),(R u124 Z1440 124),Z2755,Z3901⟩,⟨Z598,(R Z1817 u97 97),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3990⟩,⟨(R u50 Z884 50),Z2117,Z3427,Z4104⟩,⟨(R u71 Z1175 71),Z2361,Z3690,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1221,Z2430,Z3757⟩,⟨Z444,Z1537,Z2810,Z3932⟩,⟨Z703,(R u101 Z1889 101),(R u128 (R u124 Z3297 124) 128),Z4018⟩,⟨(R u52 Z977 52),(R Z2218 u105 105),Z3519,Z4130⟩⟩,⟨⟨Z184,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u52 (R u50 Z2557 50) 52),Z3830⟩,⟨Z482,Z1606,(R Z2908 u116 116),Z3953⟩,⟨Z797,(R u101 Z1932 101),Z3323,Z4054⟩,⟨(R Z1046 u5 5),(R u37 Z2278 37),Z3575,Z4152⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R u27 Z1365 27) u28 28),(R u52 (R u50 Z2660 50) 52),Z3880⟩,⟨Z546,(R u50 Z1732 50),(R u57 Z3110 57),Z3975⟩,⟨Z865,Z2026,Z3382,Z4075⟩,⟨Z1124,Z2340,Z3635,Z1124⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1469 u30 30) u31 31),(R u50 Z2764 50),Z3907⟩,⟨Z609,Z1825,(R (R Z3209 u122 122) u125 125),Z3995⟩,⟨Z895,Z2135,Z3437,Z4109⟩,⟨Z1191,Z2372,Z3708,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1198,Z2382,Z3718⟩,⟨(R u71 Z362 71),(R Z1497 u125 125),(R u50 Z2771 50),Z3916⟩,⟨(R (R Z647 u69 69) u73 73),Z1848,(R (R Z3234 u31 31) u64 64),Z4002⟩,⟨(R u27 Z922 27),(R (R Z2143 u44 44) u58 58),Z3449,Z4115⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 (R u27 Z1239 27) 57),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3763⟩,⟨Z454,Z1543,Z2824,Z3939⟩,⟨(R u71 Z733 71),(R u101 Z1901 101),(R u128 Z3305 128),Z4024⟩,⟨(R Z1018 u116 116),Z2251,Z3528,Z4136⟩⟩,⟨⟨Z247,Z1326,(R u52 Z2604 52),Z3841⟩,⟨(R (R Z491 u66 66) u73 73),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R u57 Z2925 57),Z3960⟩,⟨Z810,(R u37 (R u7 Z1962 7) 37),Z3331,Z4061⟩,⟨Z1056,(R u101 Z2304 101),Z3593,Z4164⟩⟩,⟨⟨(R u7 Z316 7),(R u124 Z1433 124),(R u37 Z2710 37),Z3886⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z1765,(R u57 Z3118 57),Z3981⟩,⟨Z875,Z2034,Z3390,Z4087⟩,⟨(R u7 Z1141 7),Z2345,Z3661,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1202,Z2389,Z3733⟩,⟨(R u71 Z368 71),Z1528,Z2794,Z3923⟩,⟨Z679,(R Z1869 u116 116),(R u128 Z3247 128),Z4008⟩,⟨Z940,(R (R Z2168 u105 105) u122 122),Z3481,Z4119⟩⟩,⟨⟨Z153,(R u57 (R u27 Z1248 27) 57),(R u128 Z2469 128),Z3801⟩,⟨Z459,Z1581,Z2859,Z3944⟩,⟨(R u71 Z742 71),(R u37 Z1908 37),(R u128 (R u124 Z3309 124) 128),Z4029⟩,⟨(R Z1022 u116 116),(R u124 Z2259 124),Z3563,Z4142⟩⟩,⟨⟨Z264,(R (R Z1337 u89 89) u122 122),(R u52 (R u50 Z2648 50) 52),Z3868⟩,⟨Z500,(R u37 (R u1 Z1666 1) 37),(R u57 Z3011 57),Z3965⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1988 71) 101),Z3351,Z4067⟩,⟨(R Z1098 u30 30),Z2329,Z3614,(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z321 71),Z1437,(R u113 (R u101 Z2738 101) 113),Z3898⟩,⟨Z595,Z1799,Z3166,Z3987⟩,⟨Z881,(R u57 Z2070 57),Z3413,Z4099⟩,⟨(R u71 Z1169 71),Z2349,Z3670,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1213,Z2404,Z3754⟩,⟨(R u1 Z398 1),Z1533,(R Z2804 u114 114),Z3929⟩,⟨Z699,(R u37 Z1880 37),(R u128 Z3294 128),Z4013⟩,⟨Z973,(R Z2194 u44 44),Z3505,Z4125⟩⟩,⟨⟨Z159,(R u57 Z1254 57),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3824⟩,⟨Z465,Z1594,Z2869,Z3949⟩,⟨Z787,(R u37 Z1912 37),Z3319,Z4050⟩,⟨Z1028,(R u124 Z2266 124),Z3570,Z4148⟩⟩,⟨⟨Z287,(R (R (R u27 Z1362 27) u28 28) u31 31),(R u52 Z2654 52),Z3876⟩,⟨Z515,Z1723,(R u128 (R u124 Z3097 124) 128),Z3971⟩,⟨(R u113 (R u65 Z853 65) 113),Z2011,Z3373,Z4071⟩,⟨Z1109,Z2335,Z3618,Z1109⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1441 u91 91),(R u50 Z2758 50),Z3902⟩,⟨Z599,Z1818,(R (R Z3183 u30 30) u58 58),Z3991⟩,⟨Z885,Z2122,Z3432,Z4105⟩,⟨Z1182,Z2362,Z3696,Z1182⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1224,Z2432,Z3758⟩,⟨Z446,Z1538,Z2811,Z3935⟩,⟨Z704,(R u101 Z1891 101),(R u128 Z3299 128),Z4019⟩,⟨(R u52 Z980 52),(R (R Z2219 u105 105) u123 123),Z3521,Z4131⟩⟩,⟨⟨Z187,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u50 Z2560 50),Z3833⟩,⟨Z485,(R (R (R (R Z1627 u16 16) u28 28) u30 30) u31 31),(R u57 Z2919 57),Z3955⟩,⟨Z798,(R u101 Z1934 101),Z3324,Z4056⟩,⟨(R Z1049 u5 5),(R u37 Z2285 37),Z3578,Z4158⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R u27 Z1366 27) u28 28) u31 31),(R u52 (R u50 Z2663 50) 52),Z3881⟩,⟨Z548,Z1734,(R u57 Z3111 57),Z3976⟩,⟨Z866,Z2027,Z3384,Z4077⟩,⟨Z1127,Z2341,Z3644,Z1127⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1470 u30 30) u31 31),(R u50 Z2766 50),Z3908⟩,⟨(R Z621 u5 5),(R u52 Z1830 52),Z3211,Z3997⟩,⟨Z901,(R (R Z2138 u44 44) u58 58),Z3439,Z4110⟩,⟨Z1193,Z2373,Z3710,Z1193⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294913 ok2294913)
