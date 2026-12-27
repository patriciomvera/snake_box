import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2459260 : Store4 := (node (node (node (node (node (lf 286725) (lf 11879686289) (lf 9445746397716005191840) (lf 3244397)) (node (lf 46732801187861) (lf 17114325167) (lf 7449960491) (lf 46732801187861)) (node (lf 11476983971) (lf 7315497029) (lf 974899) (lf 11476983971)) (node (lf 32438747504683) (lf 14832853203) (lf 1153061708313116862) (lf 32438747504683))) (node (node (lf 11074117765) (lf 1482805) (lf 1876069) (lf 1736788)) (node (lf 14631256219) (lf 1613893) (lf 13429720636300764741676) (lf 14631256219)) (node (lf 55528357404677) (lf 53331750363153) (lf 8523800679) (lf 55528357404677)) (node (lf 26941055082509) (lf 53332555702301) (lf 3293443) (lf 26941055082509))) (node (node (lf 112711552868493) (lf 12953526441) (lf 4353927054535982596134) (lf 116559507521576)) (node (lf 990879889489035404) (lf 125908377247941) (lf 130307497500845) (lf 990879889489035404)) (node (lf 125906229502117) (lf 1794259) (lf 16846250171) (lf 125906229502117)) (node (lf 3288719403) (lf 139103322218701) (lf 3277083) (lf 3288719403))) (node (node (lf 2951695242168969035784) (lf 35738356244511) (lf 128108608659657) (lf 125357211287616)) (node (lf 123708011454621) (lf 468418346611146760) (lf 1144045712696983726) (lf 123708011454621)) (node (lf 1035923583082487970) (lf 1827033) (lf 69827243663423) (lf 1035923583082487970)) (node (lf 35737416622121) (lf 1576312652513886238) (lf 3227975) (lf 35737416622121)))) (node (node (node (lf 1327236) (lf 12953460881) (lf 1859683) (lf 3285391)) (node (lf 117108525670533) (lf 4362584096) (lf 16040943843) (lf 117108525670533)) (node (lf 29139809902627) (lf 14027432133) (lf 811091) (lf 29139809902627)) (node (lf 96218878664867) (lf 14698569883) (lf 17249067233) (lf 96218878664867))) (node (node (lf 13221798021) (lf 29140413874196) (lf 486445941139456036) (lf 2064508)) (node (lf 3394345040695296950284) (lf 55530236715013) (lf 15906726061) (lf 3394345040695296950284)) (node (lf 99517145063587) (lf 14027432081) (lf 8389615707) (lf 99517145063587)) (node (lf 486415151055273996) (lf 68725718491165) (lf 3178765) (lf 486415151055273996))) (node (node (lf 385041) (lf 549473243359494186) (lf 1044962122311188646) (lf 105564659515436)) (node (lf 4228112411) (lf 954875284611965060) (lf 69826438324327) (lf 4228112411)) (node (lf 8412490009117514285188) (lf 51132995510293) (lf 8389607532) (lf 8412490009117514285188)) (node (lf 7449468971) (lf 121510330736797) (lf 3227943) (lf 7449468971))) (node (node (lf 14026940553) (lf 69823216705583) (lf 128108608430249) (lf 138552693194836)) (node (lf 123158188531856) (lf 8560262138234951729288) (lf 17248919761) (lf 123158188531856)) (node (lf 468400752277372936) (lf 14564368585) (lf 572024230804963390) (lf 468400752277372936)) (node (lf 11215841098488869093392) (lf 17114603743) (lf 3260747) (lf 11215841098488869093392)))) (node (node (node (lf 1409392645) (lf 3557187603) (lf 7181492323) (lf 3219847)) (node (lf 116560313360516) (lf 141300197744801) (lf 1941613) (lf 116560313360516)) (node (lf 55528894275619) (lf 15906480325) (lf 2056419) (lf 55528894275619)) (node (lf 129205167055019) (lf 68725987057755) (lf 17249050817) (lf 129205167055019))) (node (node (lf 92918464454789) (lf 101167217918100) (lf 1062977070778040516) (lf 105563585773596)) (node (lf 121506840682651) (lf 11953868503918762827780) (lf 16980484325) (lf 121506840682651)) (node (lf 125906229436579) (lf 1008921229187940496) (lf 8523833403) (lf 125906229436579)) (node (lf 130303739125901) (lf 139103322218715) (lf 3211535) (lf 130303739125901))) (node (node (lf 1187857) (lf 138001260044443) (lf 57731273498697) (lf 105565196386356)) (node (lf 53330676293663) (lf 21878079559) (lf 1648386740300103726) (lf 53330676293663)) (node (lf 56628003282983) (lf 50583239688212) (lf 141304224653533) (lf 56628003282983)) (node (lf 11879702699) (lf 9298167940976811344028) (lf 3309867) (lf 11879702699))) (node (node (lf 7674638256168252833928) (lf 106115691405487) (lf 15638012073) (lf 7674638256168252833928)) (node (lf 6644080675) (lf 1925325) (lf 1153052362330144944) (lf 6644080675)) (node (lf 128105521160329) (lf 1794139) (lf 141304358887615) (lf 128105521160329)) (node (lf 106114751783081) (lf 53332690051105) (lf 3195219) (lf 106114751783081)))) (node (node (node (lf 9463472261) (lf 12148170915) (lf 15772475619) (lf 1474612)) (node (lf 10404368998033204142098) (lf 1153027620231119008) (lf 68726792429645) (lf 10404368998033204142098)) (node (lf 29139809902597) (lf 15906480269) (lf 1859763) (lf 29139809902597)) (node (lf 1053944579064422562) (lf 53332555767885) (lf 3195139) (lf 1053944579064422562))) (node (node (lf 9887797112474236461060) (lf 1564839) (lf 1062977070777794724) (lf 98967321215016)) (node (lf 8117288054694580748428) (lf 112713432342661) (lf 16980484269) (lf 8117288054694580748428)) (node (lf 99517145063557) (lf 6107586579) (lf 16980598971) (lf 99517145063557)) (node (lf 1062946280693907596) (lf 139103053766813) (lf 3326223) (lf 1062946280693907596))) (node (node (lf 5435957257) (lf 1126004372998013082) (lf 7047258153) (lf 105565599039546)) (node (lf 10625612834976808796176) (lf 44535120453701) (lf 16040911023) (lf 10625612834976808796176)) (node (lf 11745435815) (lf 990910679573217428) (lf 139105000063196) (lf 11745435815)) (node (lf 11745452199) (lf 1826911) (lf 3309887) (lf 11745452199))) (node (node (lf 1220629) (lf 140200686117039) (lf 7315742819) (lf 1220629)) (node (lf 11208532131) (lf 5436448837) (lf 1153051262549885104) (lf 11208532131)) (node (lf 8560118005452542083208) (lf 6376087635) (lf 1153061709118554334) (lf 8560118005452542083208)) (node (lf 97318390276241) (lf 53332488618016) (lf 3277149) (lf 97318390276241))))) (node (node (node (node (lf 286739) (lf 106114751733905) (lf 9445746397716005126304) (lf 3309933)) (node (lf 46732801122309) (lf 1581121) (lf 16040960235) (lf 46732801122309)) (node (lf 15235113123) (lf 5167947789) (lf 1007715) (lf 15235113123)) (node (lf 32438613270563) (lf 16846135515) (lf 1148555359906676926) (lf 32438613270563))) (node (node (lf 13221601413) (lf 3557179428) (lf 59930162520101) (lf 1835104)) (node (lf 1286173) (lf 46734412161093) (lf 13429788191944845393964) (lf 1286173)) (node (lf 55528894275589) (lf 1513254010118275088) (lf 2056315) (lf 55528894275589)) (node (lf 59926672416805) (lf 68725987057693) (lf 3326211) (lf 59926672416805))) (node (node (lf 95118293049477) (lf 106115288703145) (lf 4353900032388126785574) (lf 125355600674856)) (node (lf 2214846491) (lf 117111747289221) (lf 139104127393965) (lf 2214846491)) (node (lf 125905692565637) (lf 1744981) (lf 16846119099) (lf 125905692565637)) (node (lf 4228259887) (lf 123709890863261) (lf 3178785) (lf 4228259887))) (node (node (lf 9731940489) (lf 69823350956091) (lf 128108608659625) (lf 138551351017536)) (node (lf 123708011454609) (lf 119310502125765) (lf 17248936173) (lf 123708011454609)) (node (lf 1384489) (lf 1827015) (lf 69826438225983) (lf 1384489)) (node (lf 35737416605737) (lf 1576329145188302878) (lf 3162443) (lf 35737416605737)))) (node (node (node (lf 1089541) (lf 1466419) (lf 6913040483) (lf 3309935)) (node (lf 117110136348821) (lf 35738289045536) (lf 16040943787) (lf 117110136348821)) (node (lf 55528088969251) (lf 14832771277) (lf 811059) (lf 55528088969251)) (node (lf 102816082665643) (lf 16846119067) (lf 17249067201) (lf 102816082665643))) (node (node (lf 7231862348606289805445) (lf 3557064724) (lf 468429893160960036) (lf 2080894)) (node (lf 414348759850500116) (lf 55531042086981) (lf 139104127639781) (lf 414348759850500116)) (node (lf 125905424130211) (lf 15101206729) (lf 8389615675) (lf 125905424130211)) (node (lf 97318390292645) (lf 105180088500219139439820828) (lf 3195149) (lf 97318390292645))) (node (node (lf 148437157003280) (lf 549473243359494170) (lf 1071984270166769830) (lf 116559775957036)) (node (lf 6375858207) (lf 1026932878649892996) (lf 69826438324271) (lf 6375858207)) (node (lf 8412526037914533249156) (lf 50583239802948) (lf 8389607516) (lf 8412526037914533249156)) (node (lf 4228243495) (lf 139103053717661) (lf 3309863) (lf 4228243495))) (node (node (lf 11879587985) (lf 69823216705567) (lf 15638241481) (lf 11879587985)) (node (lf 1335331) (lf 876635) (lf 15638077617) (lf 1335331)) (node (lf 468400752277356552) (lf 15101272265) (lf 572024230268092478) (lf 468400752277356552)) (node (lf 97318524526761) (lf 17114587355) (lf 3293515) (lf 97318524526761)))) (node (node (node (lf 2483200005) (lf 3959840803) (lf 15504023779) (lf 1277980)) (node (lf 1269787) (lf 141300197695649) (lf 68726792478821) (lf 1269787)) (node (lf 29140078370853) (lf 13758931085) (lf 2056403) (lf 29140078370853)) (node (lf 129205167022243) (lf 53332555816989) (lf 17248821441) (lf 129205167022243))) (node (node (lf 110512261111941) (lf 828761849185206420) (lf 1062977070778040484) (lf 116558702215196)) (node (lf 121506572230805) (lf 11953940561512800755716) (lf 15906676941) (lf 121506572230805)) (node (lf 99517413531813) (lf 1728595) (lf 17114833147) (lf 99517413531813)) (node (lf 792728653582860428) (lf 123709890977949) (lf 3244303) (lf 792728653582860428))) (node (node (lf 2214731789) (lf 855786745484361882) (lf 7047274569) (lf 116560312827956)) (node (lf 35736342732817) (lf 15503794375) (lf 16040943847) (lf 35736342732817)) (node (lf 1324083581899038754) (lf 121510330785941) (lf 1153060609606910172) (lf 1324083581899038754)) (node (lf 11879702695) (lf 9298167940976811278492) (lf 3326251) (lf 11879702695))) (node (node (lf 1812111379) (lf 140200686117051) (lf 1049465172316979368) (lf 1812111379)) (node (lf 2886000675) (lf 1925339) (lf 1071986469257216176) (lf 2886000675)) (node (lf 6789194545579406164104) (lf 6376104027) (lf 140204578824415) (lf 6789194545579406164104)) (node (lf 11879702697) (lf 53332622934096) (lf 3227987) (lf 11879702697)))) (node (node (node (lf 10000343173) (lf 1532083) (lf 15504007331) (lf 1523770)) (node (lf 10404369013426501148690) (lf 1153027620231053472) (lf 68726792429613) (lf 10404369013426501148690)) (node (lf 55528894308389) (lf 8707854109071898083468) (lf 137454121795762) (lf 55528894308389)) (node (lf 1417261) (lf 68725987057749) (lf 3227907) (lf 1417261))) (node (node (lf 9887797121270329483268) (lf 104465954128038) (lf 1892455) (lf 102265856147496)) (node (lf 990879889489084564) (lf 125908377215173) (lf 15906480301) (lf 990879889489084564)) (node (lf 125906229469349) (lf 1522266157712302098) (lf 17114816747) (lf 125906229469349)) (node (lf 1062944631225090188) (lf 123709890928845) (lf 3178773) (lf 1062944631225090188))) (node (node (lf 3288604689) (lf 1126002723126591642) (lf 57731139051561) (lf 116560715481146)) (node (lf 10625756950164884652048) (lf 40136939708425) (lf 17114718383) (lf 10625756950164884652048)) (node (lf 15503532199) (lf 972894631594852500) (lf 140754468831452) (lf 15503532199)) (node (lf 16040452267) (lf 69825498701915) (lf 3350935) (lf 16040452267))) (node (node (lf 29139004465171) (lf 12819325103) (lf 7315742763) (lf 29139004465171)) (node (lf 11476967587) (lf 6241787981) (lf 1007735) (lf 11476967587)) (node (lf 8560118009301034123400) (lf 8255168603) (lf 1153061709118554302) (lf 8560118009301034123400)) (node (lf 11879686313) (lf 123710025212065) (lf 3211615) (lf 11879686313))))) (node (node (node (node (lf 141839281831940) (lf 12953460905) (lf 9445746397715736690848) (lf 3211631)) (node (lf 10182981046450943836164) (lf 35738356162593) (lf 15906726115) (lf 10182981046450943836164)) (node (lf 8338730055520019054755) (lf 7315628109) (lf 1007699) (lf 8338730055520019054755)) (node (lf 10994736874783114616866) (lf 14832853147) (lf 17249067261) (lf 10994736874783114616866))) (node (node (lf 11074183301) (lf 3557179412) (lf 59930162274341) (lf 1867876)) (node (lf 18143888236565) (lf 55530505183301) (lf 15906726117) (lf 18143888236565)) (node (lf 88255274378863047984037892) (lf 14027432137) (lf 8523849851) (lf 88255274378863047984037892)) (node (lf 216197523944275980) (lf 68725718556749) (lf 3350935) (lf 216197523944275980))) (node (node (lf 112711552966797) (lf 105565532881064) (lf 1071984270166999238) (lf 138549740404776)) (node (lf 4228128799) (lf 125907840311429) (lf 9298226494919463764140) (lf 4228128799)) (node (lf 125906229436549) (lf 51132995624981) (lf 2072701) (lf 125906229436549)) (node (lf 7449485359) (lf 139103322218653) (lf 3178789) (lf 7449485359))) (node (node (lf 10805715081) (lf 69823350956079) (lf 15638257865) (lf 139650862661696)) (node (lf 105563922071696) (lf 128106595147913) (lf 16040960209) (lf 105563922071696)) (node (lf 216195324652584968) (lf 122060287918278) (lf 572024230805094494) (lf 216195324652584968)) (node (lf 35737416605713) (lf 15101321435) (lf 3195211) (lf 35737416605713)))) (node (node (node (lf 872488965) (lf 3959857203) (lf 7181475939) (lf 3252619)) (node (lf 117110136283269) (lf 35738289045536) (lf 15772442795) (lf 117110136283269)) (node (lf 29140078338083) (lf 15906513101) (lf 679987) (lf 29140078338083)) (node (lf 102815948431523) (lf 1810525) (lf 141304358772929) (lf 102815948431523))) (node (node (lf 40134926016521) (lf 101716973625493) (lf 486445941139210276) (lf 98966515908636)) (node (lf 414348759850500108) (lf 46734412128261) (lf 130307900350637) (lf 414348759850500108)) (node (lf 99517413499043) (lf 14027399313) (lf 8523833451) (lf 99517413499043)) (node (lf 95119232770189) (lf 105181121517887267174711324) (lf 3326221) (lf 95119232770189))) (node (node (lf 1433745) (lf 549473243359428634) (lf 1908841) (lf 125355869110316)) (node (lf 1318945) (lf 1026937276696404100) (lf 69826438291503) (lf 1318945)) (node (lf 1368103) (lf 50583239802900) (lf 8389492828) (lf 1368103)) (node (lf 7449468967) (lf 139103053652125) (lf 3326247) (lf 7449468967))) (node (node (lf 14027071633) (lf 11732696719070832476190) (lf 15638241449) (lf 14027071633)) (node (lf 2617548835) (lf 181426532859980) (lf 17248690353) (lf 2617548835)) (node (lf 128104447402121) (lf 123709622493385) (lf 572022031244836926) (lf 128104447402121)) (node (lf 106114751783085) (lf 139653010940122) (lf 3342667) (lf 106114751783085)))) (node (node (node (lf 4630683653) (lf 1482931) (lf 15772459235) (lf 1376296)) (node (lf 32437673631771) (lf 869299194036617376) (lf 59930565189677) (lf 32437673631771)) (node (lf 24741763391493) (lf 15906611405) (lf 2056371) (lf 24741763391493)) (node (lf 1053937981860438178) (lf 68725718605909) (lf 3162371) (lf 1053937981860438178))) (node (node (lf 110512261177481) (lf 99517749035156) (lf 1044961022799544484) (lf 138548935098396)) (node (lf 121506840682645) (lf 117111747322053) (lf 15906676909) (lf 121506840682645)) (node (lf 95119098552453) (lf 6107603027) (lf 16980599019) (lf 95119098552453)) (node (lf 1062946280693907620) (lf 139103053766869) (lf 3260687) (lf 1062946280693907620))) (node (node (lf 5435957261) (lf 1126004372998078634) (lf 7047274537) (lf 125356405981236)) (node (lf 53330676293661) (lf 15436677319) (lf 17114718443) (lf 53330676293661)) (node (lf 11342766243) (lf 121510330671253) (lf 140754468946156) (lf 11342766243)) (node (lf 12819243183) (lf 9298154428528259072156) (lf 3309873) (lf 12819243183))) (node (node (lf 3422724115) (lf 12953575599) (lf 1925227) (lf 3422724115)) (node (lf 3422871587) (lf 15705260236) (lf 1153052362329948336) (lf 3422871587)) (node (lf 8560118009301034123428) (lf 6241869907) (lf 140204578693311) (lf 8560118009301034123428)) (node (lf 12953460911) (lf 53332622934048) (lf 3293523) (lf 12953460911)))) (node (node (node (lf 11074084997) (lf 1466531) (lf 15772442787) (lf 1572928)) (node (lf 120409073885339) (lf 9445602264933327044768) (lf 59930162339885) (lf 120409073885339)) (node (lf 29140078338053) (lf 1712209) (lf 1040503) (lf 29140078338053)) (node (lf 26941055131685) (lf 53332555767837) (lf 3252619) (lf 26941055131685))) (node (node (lf 95117487743109) (lf 12953526453) (lf 61029808136231) (lf 105564391079976)) (node (lf 990879889489084556) (lf 117111478853765) (lf 139104127590605) (lf 990879889489084556)) (node (lf 125905424130181) (lf 1745107) (lf 17114816731) (lf 125905424130181)) (node (lf 1062946280693858444) (lf 139103322218709) (lf 3326229) (lf 1062946280693858444))) (node (node (lf 5436088337) (lf 1564735) (lf 7047028777) (lf 138550948364346)) (node (lf 106113677893777) (lf 44535120437257) (lf 140203773485287) (lf 106113677893777)) (node (lf 11745419427) (lf 990909030104334484) (lf 2089087) (lf 11745419427)) (node (lf 1450033) (lf 53332690034719) (lf 3178821) (lf 1450033))) (node (node (lf 46732801122323) (lf 17114325179) (lf 7449960547) (lf 46732801122323)) (node (lf 12013838499) (lf 5436448781) (lf 974947) (lf 12013838499)) (node (lf 8560118009301034107016) (lf 4501428942933745877018) (lf 1153061709118423230) (lf 8560118009301034107016)) (node (lf 106114751766673) (lf 123709622460577) (lf 3318163) (lf 106114751766673))))) (node (node (node (node (lf 1335429) (lf 11879653521) (lf 9445746396616225063072) (lf 3244399)) (node (lf 99516339626117) (lf 4362584112) (lf 15906726059) (lf 99516339626117)) (node (lf 1351717) (lf 7315496973) (lf 1007667) (lf 1351717)) (node (lf 10994736881380318601250) (lf 14967070875) (lf 141304359002305) (lf 10994736881380318601250))) (node (node (lf 13221666949) (lf 29140413874196) (lf 486445941139456068) (lf 1884262)) (node (lf 144131132739452940) (lf 55531042054213) (lf 16980484331) (lf 144131132739452940)) (node (lf 95119098552483) (lf 15101206733) (lf 8389615723) (lf 95119098552483)) (node (lf 486415151055323172) (lf 68725718556701) (lf 3227913) (lf 486415151055323172))) (node (node (lf 918828891648401540) (lf 1531963) (lf 1071984270166999206) (lf 98967589650476)) (node (lf 6375612447) (lf 125908377182341) (lf 1957999) (lf 6375612447)) (node (lf 6641602578041397330052) (lf 46734814781461) (lf 68727664902236) (lf 6641602578041397330052)) (node (lf 4228243499) (lf 139103053717709) (lf 3211559) (lf 4228243499))) (node (node (lf 11879456905) (lf 69823350956063) (lf 15638257833) (lf 138551887888456)) (node (lf 123158188531868) (lf 8560226109437932765320) (lf 17248919785) (lf 123158188531868)) (node (lf 468400752277372964) (lf 15101272277) (lf 572024230805094462) (lf 468400752277372964)) (node (lf 35737416572945) (lf 140202833862875) (lf 3244363) (lf 35737416572945)))) (node (node (node (lf 1409359877) (lf 3557187619) (lf 6778806307) (lf 3187075)) (node (lf 116558702747780) (lf 4362469408) (lf 9224444023324234498218) (lf 116558702747780)) (node (lf 55528357404707) (lf 14832738501) (lf 549504032302579762) (lf 55528357404707)) (node (lf 129205167038635) (lf 53332555817045) (lf 17249050849) (lf 129205167038635))) (node (node (lf 1188989885118226436) (lf 101167217918116) (lf 130307766132901) (lf 102265050841116)) (node (lf 88521223397517) (lf 55531042021381) (lf 139104127639725) (lf 88521223397517)) (node (lf 125905692565667) (lf 15101206673) (lf 8523833435) (lf 125905692565667)) (node (lf 130303739125925) (lf 123709890978005) (lf 3162383) (lf 130303739125925))) (node (node (lf 1425552) (lf 549471593488007194) (lf 7047274597) (lf 102266661453876)) (node (lf 35736342749213) (lf 1630279) (lf 1648378493627318318) (lf 35736342749213)) (node (lf 56627600613411) (lf 46734747664404) (lf 141304224768221) (lf 56627600613411)) (node (lf 7449600047) (lf 9298167940976811344076) (lf 3195179) (lf 7449600047))) (node (node (lf 14027202705) (lf 12953575611) (lf 128108474212521) (lf 14027202705)) (node (lf 2885984291) (lf 1794253) (lf 1153052362330144976) (lf 2885984291)) (node (lf 128105521160357) (lf 123159866671304) (lf 141304358985919) (lf 128105521160357)) (node (lf 11879702701) (lf 1843297) (lf 3178833) (lf 11879702701)))) (node (node (node (lf 4630814725) (lf 12550840499) (lf 15369789603) (lf 1409068)) (node (lf 32437539397651) (lf 1153027620231119024) (lf 68726792478765) (lf 32437539397651)) (node (lf 55528357437477) (lf 14832738445) (lf 1859795) (lf 55528357437477)) (node (lf 1053944579064430763) (lf 68725718605853) (lf 3187075) (lf 1053944579064430763))) (node (node (lf 109960827576452) (lf 101167217803412) (lf 1062975421309026468) (lf 139648446742556)) (node (lf 720662262378037388) (lf 125907840344261) (lf 16980484301) (lf 720662262378037388)) (node (lf 125905692598437) (lf 5704933395) (lf 16980599003) (lf 125905692598437)) (node (lf 8707655931444491223180) (lf 121510733455517) (lf 3293455) (lf 8707655931444491223180))) (node (node (lf 2214731785) (lf 1126004372998078618) (lf 7047258185) (lf 138550545711156)) (node (lf 53330676293649) (lf 1646665) (lf 17114718439) (lf 53330676293649)) (node (lf 127004935774371) (lf 990910679573217476) (lf 140754468946140) (lf 127004935774371)) (node (lf 16040468655) (lf 9298167940976408625308) (lf 3277119) (lf 16040468655))) (node (node (lf 5570207763) (lf 17114341567) (lf 7449976939) (lf 5570207763)) (node (lf 3422904355) (lf 1679437) (lf 1153052362061512880) (lf 3422904355)) (node (lf 8560081976655523119240) (lf 8255152219) (lf 140203773386943) (lf 8560081976655523119240)) (node (lf 106114751766697) (lf 53332622835744) (lf 3195229) (lf 106114751766697)))) (node (node (node (lf 13221568645) (lf 12550824099) (lf 1053968771944571042) (lf 1638472)) (node (lf 14631010459) (lf 1153027619828400288) (lf 68726792233005) (lf 14631010459)) (node (lf 55528894341157) (lf 53331750395977) (lf 974951) (lf 55528894341157)) (node (lf 59926403964965) (lf 68725987057741) (lf 3285391) (lf 59926403964965))) (node (node (lf 95118293082253) (lf 12416622761) (lf 4353927054535982596166) (lf 109962437656616)) (node (lf 990878240020267148) (lf 125907571875973) (lf 139104127590573) (lf 990878240020267148)) (node (lf 99517413499013) (lf 14698586323) (lf 17114816699) (lf 99517413499013)) (node (lf 1433647) (lf 123709890928797) (lf 3244315) (lf 1433647))) (node (node (lf 5436219409) (lf 35738356244527) (lf 15638257893) (lf 116561118134336)) (node (lf 123705863938193) (lf 468418346611163144) (lf 140203773452463) (lf 123705863938193)) (node (lf 15503515811) (lf 990910679573102740) (lf 69827243663455) (lf 15503515811)) (node (lf 35737416622125) (lf 69825498701855) (lf 3227973) (lf 35737416622125))) (node (node (lf 29139004465157) (lf 140200551866543) (lf 8255299691) (lf 29139004465157)) (node (lf 15235063971) (lf 6241755205) (lf 974931) (lf 15235063971)) (node (lf 1400875) (lf 14967087323) (lf 9445881521099197104318) (lf 1400875)) (node (lf 12953460909) (lf 9445746397716005191888) (lf 3342687) (lf 12953460909))))))
set_option maxRecDepth 524288 in
private def p2459260 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe341e886d503aa18ba1e8c6650a8a0d0c1e8838d04361ecc1ea8315062e06e40c58691053616340ea86368d4b145411d467382960e3431881d581021e3a0a5c14b03aa07fc33285930ce519961c686d504de186a0eac14b0d4a1ee433281d50402013a332c14b0d4a19943dcc7b90f5219623dcc38d0da91ea610d8541031e0952332c14b0d4a0e343d487910cc91ea62c487a90f351ebe30a811b0c49052e30e814b0f5d1ed62c5862a8f5f0e34394c6d50c35052e0f68545068609bc10d87b3079e0c541c682210e7e041c3dc82950482052c03c877082971ee41e78317062a06e439f80fb06161ed439487af029507e60f581f9009d1ebe3d781bc83df08040f7804e8f7b12d421c47af803a1eba3d4c32f0f511eee1a3834a8f73037405a87b48f6f1edc02540d9809603643dbc5af0c1e170a394c7290379182625a8137087116d630485b48f6b0f443da80b1009e062c12cc2590a2a094a3dac3d10f6a1edc18a83ce8f6f0f443da83cf062e1c1c0dc47b5870a1ecc05b80430dd11ece1c1838504ad1ec625d84f48f5f01c418b803f07a91eb623284d709ed1eae066829a8f53135425484f48f4b150417a41bb808604d40dd43478a120d1c21543fb87f61e923d3c38d0f211e961c6854b0a4a18aa3d1c15904750e061c0837f06c915fe0c9825a84eb09d402743fb87f615fc30e86150b1a09dc1f4857d0a7e1e8639d861a8f2f020430943fb8afe1e5c30e827704820fec2be851504760564348829887f70fec14e879f84061b223cec23902e51e6e140804e8f2f163430e4793823e18922bfc7970c3a15141a1838d0f2a15fc2c58615040a09dc120829c8aff162c1e880dd0c2a0814027879304f2136c25983cf0cea0dfc2bf4797871a189408f87968f33152c282834a8f2f1c2c11147958e161a623c9c04f09b613c427a846b06160cc21ebc46b08610f461eb82ef07a11cb6019872c8f2314942a5478788261e1a3c7c70b04491e36209841509c1122e24581948f1700d40bd4229841a08a23c4c5250ad1165630785950009177e30685de8b4f18342d3478789ae11123c2c065003600da3c1c0810edf1dbc1124781867a0d723bfc52b0efb0e8c2a545ed8bda0bb23bdc21704691de61b486f285bf0c8416f477784de08ea3bac39b06991dce282834c8e9f0a9c3a74771844e1dbe286834c83db07f40f6804e8b6316c4025476d881610fa3b5c08b04611da6289840706120d5a3b3c04503751d36022874c8ecb078c1474763847e1d860ad823a8ea30354147413382661d423afc23d045d023e012808e8ebb145409d8243045d1d6e09d87508eb3050411a4757862610da3aac45f08651d4e28a822e8bcf179c1764751847e08ba3a7c40b084d1d3605080be8e9710ac284834e8e930a9c1a847478a6618aa3a2c463086505fe0dd809302fe093a3a1c47109f11d060aa823a8bd317e42cfc2ed0b3e17a239fc04503791cf628982b506d20d5a33ec511082a19f42a9473b841a1a6200fc721027a05e421984350622007c16447398a6a19f239bc4290e6b140c2a447338ada155418786f08e4b0ed43924731843609bc12b472f842e08ba2ebc04b04da16d430485d68e5b04f40bc472b80d6013a2ddc005010a165430785ba8e53050c09780088e4f0b041ab4725867e0d72391c4130576118421a4721827a0b1c21a471f820e088a38ec33f06ad07ce0f9804e8e37129438cc41508611c5e26b815b088d1c5626b86cc8db314cc36c41f5841207d402745e380d6075c02745978b2e178c1764713881610a2377c5250a9115b62ad8557094e12dc3774063844a14341a7401982ee006403180368ad715b427d856a8e2314c4124470f8a02141c2b4470d8b1e1b12385c5070a951c2602786fb83161bea383c18b009d1c161c6835c8e070aec21847018a22156237fc41708651bf62f282ec8df709ec12a46f984fe013a37bc3e90af91bd60c6825a8de70f2c19e8358835309c40274187834a06a423d81868de314d4377c53705e91bb613c804e8dd706340da46e9843e0022373c41308611b9609682348dc712c421946e183f612e427c46df86220c3c2a946dd89b6013a36dc5330aa51b6626b857a8daf149424d85488dab14ac2a546d38a0a152a368c2bb08691b3e205844f08551b3613b857a8d9707c40ac817a8d9307c40274129825208ba363c219045d1b1625c85548d870b4c22446c1873a0d422e7c6110b9d1956235865486830d0428d46bf842a08ba35ec2150469107629a841d0a351aee02582ed0b6218442f246b98796155a35bc5330aa91ad61ce80d507e91ace338822e8d6314e428d46af8826118c22346ad82621aae0a280088d530cf428d46a787961562352c3c307660bd2351c33d06c91a8624885488d3f0e9c2a5469d811608d22dcc03f0379169602585a50b711a6e1d183f48d33044c1114697823e088a34ac0dd009d1a4e0ff829a8d23038c027468f85420d3a346c4b5028210ca345c11b04451a2610682248d0f0cbc201468588da081c0be806909f11a0e002804b0b3218442d8459d800a166e2ce859a8d030834111467f876a0f1c17a467d87620f0417a467b800a0bb42cd860d0bcd19e629585488cef04cc0a084728ceb14ec29e82f48ce7038414d4671825204e4004466f854e0d2a336c3b9079a0bd2335c2bb06ad) (q (ReplayFast.packedGroup 6 0x124c2f3472385761c8c1af810700f208aa422c26504ce1aea3d2c2250f4a08aa421c3d90d4521062d785a9007120e62968838907f0aa40b8483d81ae0a3a41dc33d06ad20e629786ba906f106428d4831876a0d620ebc4f909de075c3c648039062129c25b867f10060bd2364c83704ea1b2414b483781ba080c14f4835823e08aa419c3690cd520c62aa855b0a6a19fa0f6c33d03d920be0138008905b12c42aa87330a2210c2413c7470fad207e1b4835a8dc711b43714819858e0022408c0d10511203e0ec880e8b37087c2cd480f820206520f9c20703e516ae01d85ab0b611f5601382ca8187125406147b1843a0022346c20106521ec231bc3950a9511f623e850e8bd31cec325450d874e1e42267c39b0a950616209868c810f021c30d4169874e1dca061c40d0fa9021e2f4880d010e188430c86d5073618dc31184cf0a3e18ac40f8626810f20342f488090c421874295854b074a0e541cd88290c26152404387e70bda174c0b4826102fe1efc1448213030a030c12641698c461f9c35d805103ce0a1c131862b0dba05a20bfc261104e0a22043c4910c4214ac24984970c4a185c0a08811103210cc21b8087101e11ac28682c9008a05fa415c1cd038a059a414c52b0d3d209e061824a904b07141e8482389aa14ec2bc48218bce103c2ce481f89ae05a22f4c5e90c3517860f08265050d0b462f385e105a1207620d815f088d206e117823704321fca2f4c80d0c4217a42c9858b0c4619cc31548198a32105c3f982348b7f16fc06045e98c3a14ac3f385490a960e6c18283950c461624315851d04c617a4144828708ee1f9440bc1e70d752056084859890271284301c2ed0c0520460a086bc8bd31474131856681e303c428743ab8bd20eaa3fdc40f0ff5203e35e843700f21a3a406c4ed0c29202e131828889db13b43144809847a07d414f4807882e0022343c417086d05a61f486870f361602076c16b01da05a2402c045063513b62768620900714dc2ab480182620022276c4ed0ad91ffe10687fd8f5e088a276c4ed0c351fee08584288f9b041c3afc2150ebd13b627685910c3913b63fa85310a3a098c2c786230ad21fc430b87f70c2613b403c80c10176010c04987cd0c321fe6106824a8f9b1b2c00444ed8b1e188c3fb861309721a2430c84ed0ab2077429a85370f991fde06a82888f9b14543f987f701811456096873f05e913b625c85590a6e14d428a858f0c460a343e680d507e2184c1a882a10ff208b417a80450e7e13b418d47f981821b2c3fbc6bd004200223fac5850c551fce04380088fe3098c3df47ef8a6e02823f6c38f07e91fae10a823d04611fa617d82f906a1023e10a823d0462023c11747e783c2097c143437d897e156219ac335071e0f6c1be434f8b5e16c42ee8599066e0d341a782ff05651f9606280c70ad109ae29883df04d51c0638084368fc704b400447e1866a0e3c1a6426b84d615a21ebc2b707ad1f7e1f585788fbb0adc23084308fb70b541b787d28fb314d425585588173028405c47d78962154a2f7c26504ce1682191c3230b2e17ba3eac11708511f4e1f683648fa30a9c21547cf871e0e642f647cd8f7e185c117812d027e00223e5c40b08851f2622d82a70e951f1e07f851a8f8b0f6c1ef86ba8f8712dc17a47c1866e0d322e8c4c3095e0bd2002c0050ba206123dfc1e3050d1da62ab855b0a6a14dc26182f48303060434146fd822e05aa222c4dd088918461d180d50155183e292878905120a1c2a580c706e60f8402d85a50bfd183620a851a8bfb02742a1873082e3083c108859c82db05b40b8823a8bef17d418b81b906260d722fac31506220d722f9c21b04fa14fc12a45c58a9a15241cb83a90a4e179a092c5950b3a17142f384990249176e25482f48b47176c2d145d38bb6174a2e6c5db0b9916f62ed85bc8b5b176c2d6433b8bfa0cea176c5fd05d9012e2fe804a800b17f400245b78c1a16da2e4c60d0b91178630685e08b6718442d945f18c221bf22ccc6110b3117ae30885f68b5718442d545af8c1e16ba19dc5f5067516de2f9833a8b6717c419d42ed8bd60bb2025c5b7009516be2d7804a8b4316cc02540058b4200122d1c5a300091c2610d87088e270eec3b446fb889e1c4a372c21b0df51b2e10c86e48917090436541ad84fa06b20edc1db09151ee620584408ee71dcc2a540bd817a07561d381d4817b02f4309470785a611122dac5b5009506b629f8582817b18740a581ad017a1c1a3d2c211041e04642ce40bd8b260a6c13a803f0d0e02f41c380a08e0f06b430d86d50736188a0d6c61d02960d0c110826f035916662cc800482ff05fc05e467387361e42332c4170209133e28e86370f21094e2888446836b12ec0dc41b18a1610a20d6c21b0f5206c43328045035a0bd404e8252836306d40d884ce8ccb030401280908c6f0e941ca820d044a020c03e83450a5608342878549044603c423c867a8bcb0e6c36a41b1808a06c2267c4cf018202f40d9809d090e024417a801b061a01c20dac1b5037a06342dfc0430011166e0c682548363010c0d886e904b2095404e87a4899f1c1c0d943fb8a82095204cc099000a166c2df43d185da133c2f286110c09052e1fd814b0c2d07b62b283d906c9052e0a5867303da0f4218bc315062e06e21e8c7a707a10f561c6854a87a3) (ReplayFast.packedGroup 6 0x88c0d581ad80e607020bfc86911f5052e11c817f11f606b42c6827710f6163426e82770506058c31482f507d21bdc2c0853f09be1a4438286210296021a0d6c23902c6140431481ad0ffa188c27d82cf11f614fc30d853d0a760b0436641ad835a23ea167c4cf0c4108e647d8533035b1c540bfc17f02c61ebc468417f8c3a23ec209817f07d2135c22f858911d105fe20988fb0c4608e431084d708be1e1c38382cf0c3e117416f817f035a186a0bfc4fb0a0205fc3f384ff0b6108e620988fb067a239430d84d708be1e1c40e844706c6002411c8583058e21a4366862891f7147431547ad865a1eb247cc3630b0523de1638143086d1f7e29e87de91eb13ec26748158dba13bc037c06f09e119be29e82c08893057c22444ff8a020894111801300fa20520e0c0d10381118e27f866e803f118c00f482588ee209242dc03100552166238885a84a7119c0ad84d704a62162396c41b0e59178e2c385330bc523ce255843682f7056c0bd87b091bb118c20988dc888b14ec306403382b60cf41b482d308d20d94224844507d6106c004803305e9233623184130e4223320d6c363035923c62c2855691df027417a48cd8f62146a464c3430cfe2332389c2c108691b0e46486c289bb14ec26e470586ce1c4a366c5130d121b5403c870485830b0417a44dd89ba1b32476c41308c212c438147158b161c52475c2c1098210e246bc3c911ad23a62c08239088d239e0c785f291cb14fc10d851a91c70e3403c878e91c3129c3e146dd8f361b742bd45e38bc61b3246fc25d0511237626b844691b717fc1f1483389f61df2174c33d106500ce01982b905d1236605b80c1070a028246bc08905860d7a46ac7b305e905e623181788fab0d5c1ac86df0fa905e62098873003e05e2469c2a10f0123462808222919f16442ad42fb87ea0bec1fb48cd8cd218d41e483b705e9232e25c85589193106c28b82d306d21a8c3e9837f0e59231e01482ca846f08fc11b41b1823606c237ac6f50455231629c8558918704ec37148c18a72155241ec5ef03ca20f245fc171044505060a0877a87c311dc1f08564917b035c2d248bb873622e61538798916f022c3f548b5822e1bea459c1e50d7522c608f86fa8487090c09441b583de06d2455c0cd05191ba6458818d000e1ba42ed88aa915b01f42cc431b87920c6a35cc5390d7112b625688ac9163001c3748045007e0bd42a08708915f04b434e48ad89820bd2455c1ef037122a60148008914f155418a855685bf00b416f46f580fe05c2374c09d0a861ba437a41b18362089a452c293010d0b46168843e861b13dc18684f0833f08341278223033e1522305c569039e1592138c04b0c1506462a0827103220952451c4a5086506ce0c581b2890f150c04e825687f7121c1fd48a18932227e1cf854c82330464084859c8f6f12cc25282f48dfb1edc06d445b88b61bf22edc4bb0bb5227604e80be90c3145c218474f8e8e0ed42a9471984821c62396c517105d1b2612086c88bbb16142ee401f8e5a007a01bc241006d18de294863688a311443a7475588261d5219ac52f06691f7620987dc87af12cc1eb475788ca2182373c4b10dcd111620c844484bf15043ab41af850e0a3c12f816181ae1682080c10102c106ae1548123085502c601e8029003a06ac0d7825700e20c6c058809e9137080c341488384de086c11d47198f3e056c23487190d850b461ed82d08e5b11bc39647198a32056c234888289170aec237871883e312ac2aa4037891605640f88037003a05d201bc04d006e122a0bcc067006e05e213dc21b02b209ec11d489981120022417c357105e0d6244bc3cd0ab505f6101803102f9055e20d8157088d1f2e22887ca8fa3114420587d0912b0c8406b83f8912721c442848918dae18a2447c2a5055219ea446c5250ac9222e29f827d0af522260468008910f0d6c1ac830f059505ee0ba801d02f51d0610e8740910b145c1ae4883847605ec01a82748a43148413284cd0acd220606a861282530864094487f8a72085c12b42e985a60ba243ec31d07e5138626d857a8907120c2704683806a05f20e0c0d7050a092407781c10d051cce25887330aaa144421b487b87ce14f42be406782ea019c0bc4879813e096a43bc0810c4121d6292877c90e704f4095800890bb11a442e47578a860bd21a0c53d06810c6618c87568d8f04c436348718a4e124c2a448218936047c424439387260f6c1fa45c5881a20821d4c8470222048c1d4822500f616742e284990926179c429c39710a50ea6283870b02e20ea2423c22b044601ec03f8507041e1c2c2ce83a98a920e5c1d4884690df047c24d82230ddb141c2a446d989aa1b322eec6d903ea1bb22cac5950bba0ac2436c39d0f0521ae0e183f907ea017c06585a090d3161436c450b8a161a2a370c58f0dc1219e03d822490cb088c285842a90c704442ce46e788be1b9a0c2c45f0309218626984190e0d217e2698419088d206e11f881a90bb0b4c225481b8ce2206a42dc32b09ed1bb63d6832d0dd9178e13b82990bc60a5a3c3c45f0f0d2136426854890b30fa42c4857890af016402b83f68eeb149c24b85488da70e6c369877490970894425854a90ab0e44429c5290a9521462a58549060a0e442f3484f83ce20f2426c503084d212e03c838d06b121260d88222908f))) (q (q (ReplayFast.packedGroup 6 0x18a404986bd0216184c3f980790a6209ac3df85690ace185c075838d07e2232c14685350a6e07742e8851481d703ac3f081070dd60d441a682a1002e0cdc36685990b3a18942d882ab089102ce31485390dd2185c08b86250dee02cc2bf866c821701e436080d5073a221c00b8239069a0b7c19b82a30b3a042c31240a98fe618d2049c2630c360164339825d04ca099c1648217020e18a443f8539047e08d404982550c2a02a41c686f71196189408b86168593041c35f402380460b2202cc55d05060d0c02c434f896a13e219ac4930a8d016602c81ba82e707cc0b94333842a08fc1184133842a04ca181c1e308b50b462a784ec80b3046430c80590c2a0ab610a817f847e1aca094c6130fe608fc094414b91020a2202cc6230232186402c817f04ba098c13382650c36085429c825510fe024c0a580a980f20d441a683330d62040c3f980090c26002c06a80a90eca0fe418180550b5505fe02c80790c46046430c8545055a0e341ce86130fe60cd431287c90c3e0b44313846505a605fa19ac4b10dee04c420b85130a6e1d5437a87da855b01e43f085450dd60d441a685050a12159c151862508b2094c16882ab085220ac23b83d0854701e41a685050ad20d44150823908421b9c31387870a420a8c3f482ad07f20d3c06a80eb05f31fcc30940598c46046430c82f904ba098c30d853910fe01640a5c38d073a156430984a7096e23ba02cc62304ba098c30d8539042a08d412a80fb0d56189443f8093066a0e1413282670a02016423282d30eae1a440a5832509d223542ac405988b214e410a825501f6189c37d8009027e185c0f180c300b205aa280c61f0f821aac31242f98c46151435e870f0c4a116417c838d073a184c280861f05a2189c23282d30d2200840a580c1065a03a2280c2a70a0210ac281856885f31c3c31284590c461af42a282530c3e0b4431384650eae0b4c17c869182fe002217cc13f0296185c18e83250fee1fc41fc82f50c261a4430d42d185a20be2387c6ad0d790e1612e82630c36086c29c887f0aaa155c453838507f60bd2301c615046e186208cc1190c3917060e584408b7f14e42ab45b78eea22ca2dac1710b6e143a265c11b0226204a1f0c5ff07c112be38482010b71112626585e683831f5c0e086e68233188408c8623037719cc31441198c4612bc310886d0c260e340d6861b0a721bdc31281190f5e047c30b84490376097403c82890e1e089208cc1ad0c36088c115820f042201e4041859d023216d42df8614895f12bc2afc62110da184a257c621035a1dbc2af80790106186c08c8615095e17042dfc617037706ec37485bf0892033446f45c1821a16742da44af8ede157c04181190c2a06b430d8539044605c42da84af0c2d16d641e86028233130c42785e10b42046445f4449843614e43d48257013a112417a44af919606ee37483cd07720bd400484af031e06ea2d7c5130a86150443342fd882a23ca09cc33f106102ae119813b0271026e1fc886b00be0d8c2da85af0b8216a404d80ab015a01fc17e81a100751db6227876c8f83115c129423987be08e2375c0d7051a1b3e02f83f88d23033434841b383d606ca301c4c3050e0a240ef81e50b4216c4301839907e220e42b446038ede020c45685d582e20434111455f80fa1f020f4c8a70aaa0ee425382f48097012c2ea81e885f704b437542d18816113c1ed86cf054e0aac16885670f0e132417d80d70947079414642d18a5a157c1684059892212742ac85ed0d760e3443d805907f10bee37d86cf0556180c25142f98ad215ac282852d0a5e133417d80d105f1221e0f380d3051921ee06888bc90d31bdc3ec85130a6e219e160835c8f9f008c16542f981ae169441c87cf07e60be41a54691813a1a4242fc05d0df91ac610b86b08a030f7c1ed82a70856094c281840d07320fc42b385f1051a20ac0f385b0835708ac0d5820f042216ea172c2e505a906b634481ad0d0113fe27f84fd89ba13f227fc5e109fe0a24280828e8ffb0c042ca47ed87b61fb20fcc60509a1049e09381f902e51eee144828700b6077c37e47b18b32171c0a941ad8026083413185310496202c0d682868e1f0fc438747878ace148426487c48e93140c2af84408e0b07bc0de41018436095411d81d902011bde258855880af015c37e42fb851a0bec1fb81e706451bd6258846b08651b3625f86868d230ee405d458390a61dd43b285ed019e034c2d2450183ce17ba27fc0cf01a6168227ec11906c5137610888668987099c4084449898623121b1c6f504450b9e0f1875085bf16842f781e10519070618781c0859f09240ce828684a70a9c3dd8748847303441fa41c18dce12c416480290ea906de30583d10ac904e61198139110d066629a883682ff106c224414b803a00a4173403381161bca00cc51f0c4e23ec00c8253029500660a5815b006623ec27d85010c5205fc31284d708ce217c42e844b103a111c30f851108ae208447c879b0c2e09f41408207044615240cc8107092200640db417f91ba23ea0a5c14b0c29007e28c815b003e1ec2019c8fb0a6600cc38a861c8067188c47d817f04ba09f430d80330c4213ec2808225010601f414382890382088a019c8fb02fe09f430d825d02961854311853309fa13ec280833d0066233430f862508ae089412582870512) (ReplayFast.packedGroup 6 0xe6c30b86130c42145407580088017188c437834f0c2e186c01585070e16224c1d181710c26002c092c6e9001100ae1a7861b10de185c43884210446089408d81230f5e044409a85290a4a18ac015867b024a227a015c07900fa01ec31086130dd2002401580430baa239c17a41359126152409a859c869f0064106852b0bca1a04344877f0a92048c08885bb026b108c09a4269832609520e4c269049207242b342f385de0bcc26242cb88da0d3a129c4670e2d071629c87ee81ff0a9c22b874b00fa020c0e282528173149424388530c1e1522035c49b0e6d001e04582150462001c03582150a66156407f80b9090a1aa205cc0b905e903fe03585330ab2022c19e85f48173085434e808b05de0cfc2448724800f01ac10a808b000e02e420b833d06ba1114337851a8173001c035808b067a20641ae4007847e01ac45b808b067a0d741ac83690a1203fc32680070a2a0b2c17786170c8618d430b81e3051e033405c464d867a01ac045835d042a0024014869c8c87190c31d860d0c8918d633186490cb21984306c49b0cf103fe035808b06ba1b9c472802901fd123643887750c99122624488a881d3126c2a6406b842a0f2434e833d09120edc07482f50c1a01ac00440e9871a028c291853b0a962322035c3c9076e0bd429d82150d3a008404583bf116e0cf428d848d0be603a410a869d0052022c19e835b06d201aa244c6750f8d01ae0458333042a1a741e483b705ea008429d86030a3611cc2428489091a17cc46c806b00da13ca301c53b106d03f607c80fd047509c610a823d047506ce13884d0826b01dc287402b826a010c0d982c30056013a2eac3b7113907ae238813705761ef2033c06703d605d22e9c2c10d0508ce44482328b8b04ac0ba45a38b0a1b6a2b9c5e70a5221421ccc12310c505fe10d817e838b0e641c78349038900c62c286c4805700c409a802a89c3013c37c84e08a030cb43a144df809e1e6c26f857a89d30e342ab44a383ba0a1a224c27d04750f561ea8086878b16143b440e981d223621c2c329040218d21a6c6370cf50cde2b9831383de13d2164c3a5093e1532162c63710e21aec1d2825f85561e62109c53f0e1107162e2842a8307084c0c18710821712c42aa40ed827e1af2075c043027e1c12023c51107ae097a011c3130045000615c8001008e03ac30a828703c6128c30b40eb8002009c15c82c90216186408380eb004e0ae42c7810b020e0b2430c861308921a0430d40478002009c15c858f04c60e1430d86190a7211242808613071a1e0a000c51d0c52071438786130c52009c15c825d04c6099c132861b01da185c02386150d82000430c42b7822a020c08e822a80031e441ca83a5016614143778775051e1acc35d85e70ba6014c08a8001023a061a08ac5d50b3903b6374841f07860b143014093856e1bfa023c2630c36086c38782b907de0a0c0b180470c320914089834c808f078c0cd826504ce1c3c3098629004e0ae41f787650dde1e4406680570dfa12441c6839500a21acc076844d08ba1154049861f0c4e1fcc3aa87dd0182051402340ed82d603b408381150b461af419b80790fe6105c3478436804f009c31040eb810208aa013c7390a3a009c15c83ef0c4a163c075861909d2184c1e287690c2e047c3dd82890446141c3f244e98dc20ae2075c58f0a3a13a4251861b0c2e14c42b382870fe2131c0ee861501d6189c3a488590c3d1d2622881a30fa103ae11f80ea8e73147401381c50c51009e0138263057213a430d46e190ee1afc30f832b09fe08ac30a811f08e21b8430b46bf854e018a013c2b9004e1e9c31442b98a3a016431040278c4a009c31082630c36097444886170e1e184c20f86e90c060ae400440278c4a009c31041ab8356088a166c11b0a1610aa013c89104c6097430d86290c2e149428685490c6e184c24884990926107c42280450c0601441668029004e1c2435f87668e1f1434314470d88d61c0a019c36900650ad615a82f48dff12cc21c46f58dde1e44182837310491bae1b882c08dcf085c34e46cd87221aca360c21b0eb51afe12880be8d67127c24b85ec8d57150430646918a120d72341c4b3086119f62a1851a8ce702240604635897613e2307c4991089180e19384bb1009174620a88a28a03163c3eb448783ce1402162c2c50011107e10d87a9090e0bd21a6c1e30f7e1d942f0825d04ce015c1a6823a86a3098c40d862e82071234081841e80b70a24143805b06a102c617780b0833f14ac0cf45b7825e1b3204dc1c301350a8e10b82a28b57058c45244e98b1e13a2251c58f0945021e0b180868aff13ec3a4454f8a6623c228ac219115d142618987ce8a0b01f410882248a03034c14741c58a4a159c02c83ef050e071430741eb83d6013a276c4b9118113a629c85550aae229c25383b105e9128e25c870d0e72156a224c3c50b7d0f4609f877a86a3031c37e434d829a059216fc47103e61a0c02742c98276042e2c7810a81ff03fc00442a38a721ac443c838904b50a3624886fa8253034c25140eb82b603aa085c4b10cfa1b8a075c46703e619c40ba40b383be16da049c1310dfd016631182830686046430c8059020e0a0c1a181190166180c04980b30c2a1fdc09440b38ce618a40498059020e1af408586130fe603ac10c80b30c3503ae02c81070ce6)) (q (ReplayFast.packedGroup 6 0x16401380d5072613743fb87510986026c0e1838d0742067430b81e50d76168441c841106c60474204400b8c66187431586970c2e0ae431180190f22002c0d6838d0c4a186c37786e90922226400485af05fa050c38481dd0b711a5e31180190d2e1e441478391073e0fc406b87890eea211234bc62301671e441c8839f098602ca240c481102518ce311861310ea18aa280c11b108d04b6096888887a302341e8412d825a1d7a17ec28f0f2203341c682fc851b1404146863289e3090414a41b789e206da347c38d11a51a0e24d811f089e1cda0e5c6ed0d3105960e58164859f11b425284150ba20b3c2184677839e134233ac4d70af519ce1d3854c8bab135c2bc448b82b61752230c8c10b7e0fec33f41838956122a04ac1830129106e20d84608cdf098406782888cc7135c23388148533074439541d38532074c3954627831a1ba443c431b87361532161c2c306350f7e1ef87e507e910ee0fa829a809b10ec02641038876040a0dac1b50c4d05f60be8626804f009c3134097812e189a129c2530c4d180e301862689bf137c31346618e5a189a0abc1570c4d19363b186268c871d8431341c18382189a172c43b05c9040621d81008c6b1abc313401f803e189a319c7ad0c4d183e38a862682f305e431345dd8e32189a2eac85d0c4d06160c286268b8b1c1c31345bb8eae189a2dac7550c4d161e2ee86268a8f2074313415f82be189a169c2d30c4d136626c862689a7134c313441b8836189a0adc15b0c4d119e233862688d311a43134473887611ca232c4650c4d112e2258626888f111c31344d789ae189a20cc4190c4d104e209862685ab10ec16a445f88be189a28ac43b0ced1426102846d09f113c6295820d0d7e15240418223022208b2241c225010601f424141b7841a06dc11144eb894e2302256c53304ee161c2be40058a620012244c26f04360952031c08300c6005c11544858f3e0a52241c11502f512061cc85e688f3105c230c21d0a350136196804d08e213dc2418500888b05542e2424f841a093a204c0190b690d462c581ff06a10eae12e87f686ff14a41c88546803b0074038435185361a5426d84f109ea16041ec831d09d61eac1fb42d18a8a0b421a6c79f053d0d1624d884c866b116412842fd808619ca167c12b115108b6344820d0a960c1400c81c5068a08b2151c4ad0d0d09ae2a586cd0a91015e143816702d603140e5805684a3126c08b8736849b01e4369424b8576207a116c4790a1d075e084820f04450716282834c836f14ac10680190daa21c42a483050756108c0c0c3750a1d05f6209874482f71dd416486370bcd04f600c820d0a62143a077c13d02f9025e233817b0ec10256298824b0e22025404b8180800b072400987110496159c24080ef00e6001209cc13905e906d626b888a8333011405f8251036903b6235882c81d7149c19a40338fe618ca015c6e90c2d00a6292851d0f12159c37a8286804f03ac09a855d0052185401580270c3203ac311851d026a157427f86130986213c2f085a10f4a01e419e83690fa61a8c379837f0c521c8c005862480570b4c075402988d2056c3614027826a03ac01386290a4a00ac2a486250922104c2308702804f04d407588ed01d6188c09a80330c36009c33f8419067a1ac2013c217026a03ac31180ed1196156430b84b7094e0bd419f826b042e04d4045876b0d3a0d740838029004d00ce09a82630fee00cc30940ed826a1cf437840eb8c4610ec09a81d70c3206640db862901da067430d826301d6052a076c1b70c52066409a843b03ae186430f86230c2e03b4151822d0c4a115c126861301161e041508509085a02fc24881c50ab108b637b88690fb214dc11682c105f9093610a824c854710ec0eb86190c4604d410a876b04d7093430941b7826a10ec0eb86190c461e4413581b70c2d09ae31183a30c2603ae04580ea833310ec0eb8619071a1e4409a86290cfe0cf410a8198849b03543fb876504ba1d8c30a41d7826a075c309824d071a0f2c3c88628849b04d431181ad0c36075c309851d049a002c3c88625036e185c374800911320b1c3c041b787220e7c29284c30a3a1dd405981b707e20a3a126c623035a186c30f86290a72067437b85590c2e189424880ed0417115c42441d78c4606b430d861f01aa137443a87f709860a3c1c9862901360e340ce861701da07941b185ee833b14e4465413580021882094c0c500ad046644c835c81db03b430c811f02321892076c3ef0c52147415c82a3020e03b43128121021e04d406a823f0e5e186c131853104d604a414581df033a168412680970b3904d608386130dce1a7430d8351041614c41674119854618a416b83ef020e157437184b101da11b428884170c3210e408c8591040a075c27886df066201343c641198a3a0fbc40c811881db1d7c1f7861d057203b44448417118503b609a80ec85fb0bf433f87010dee12f437842a3820e0fbc30a81130c320a8c30e82b903c61fc43a8861b069f1b9c30942a382261f3430c42198b221cca0b8c7750a9a0e7c2f34149841a1a5a09ac131043208d2076c009028a0b1c17e872505ea12f41e38885086d009e31282a1047e185422c842d0856124420487e30c2a009c30b81490fe203ec30d82a307962312075c51501da0022015c6230a92152c248849b0746) (ReplayFast.packedGroup 6 0x188430c8613011608da0e7c1cf0b8111fe2058457084e10ac0d1828e839b102c3e5843f039a1f1426881b30c0a0f742f8417189ae2052095c1710a920454283811d044501be0378330817304ac05c44238e76196a0ecc24103b209bc24241f18a6a07c2134c541043e09a215ec2bd011a0d6a0c0c5250dde124c24c82230f22089c21181810bcd017e02f832288130db420440c78136031a23ec47f08f9132e29584ca86bb0d742fa88c70469146e20b821f0a351516005824e88d3149c29485e683a7074c14b41d98912086c34a81d90eed0bce0ad846905e5042617e8108899b162c29d86d8888705343dc815a87bf0c44167c36710750b0621f8443039a054a0a8c46d067e218416782c0802f088c4328849041e084400b87fc81b313340a882650a4215fc2b540b9882e10ba010c79101721784010405d87b614bc3f6860b00ba0f7c06c4537876a14dc19f87d48a630ed438e42f3848209d43cf878a83931c9417941ad841a098c298851d035a15a40e4805a814b202c2a280a50d11151629882630ff1134e1d1854c8997152c22b839f0a92124c251822710a1119e065869a85330d9c19e829886e30dc433d42ff908e048c08882fe856f0adc0bd41af87360c02086c681056204342ce81af03ca077c2d042ff88ce0bfa25ec32b09dd00ae30d8613005622621a7c34f0c41017602e83f4848718842c888c10b7e129c33f40bf8b2202fa02ac08d00121874121861480a7014c02a83f680bb01741f940e38482081407182fd052d038e17e80e289471cdc249822310ca20fc2b9420b823e126c105448f8482056c4414483855619ea240c1fd007a06f217fc5490a0e140c2938529044a109c2a6867300f60bfc447859488f7211c233c4990926214c26e8480885f11bc368441984ea1e8c027420788ce081a0fcc5f103f1005e00b801504550ade28282b68603141431b854b0f32153438585270602088c2418480880b0ae42a943cd87221aea1ccc0df009d0c26218830909dd0e2e1e085d4840f1064269815b088d0136103804c86330484154842a85a30efc2c040e384ea038c1a642b184c2204214cc3bf06c90a4e1b583e88523038c027424f80021f5a124c49b0df50426238840481330efc2be401380260424265847b049e09240648073013105de01a8176845313e42b884f2844f00641cc84230422143c03b822484330c1423b8812817321c405c414787620e8417a410b8826134c2e8871b094a150424780fb115103f62e88712818f0cfc1d7866a817f000408540a1842a146a012c2b10bbe179a010c789050e0a241b980c7102d000610c80250e8e14e401080a1001204c4095812f0002196432486510e7618f2000c0010ca6196c2f4864081431d1c0108219020e009429c8145014200042178652814319643408650804314dc29a82f50716009414c84b10432041c29c8319097a008405088770c250286113820d0cb618bc1ce87708043041c29b8539112e0b4401082290c35008644b829105260f340b1807901fa128c0508147004202fa25ec2990c31128e1e6874c885f1a0432d440782b618d21c5c21910e6185218cc591080d0c3e29a866d011d0a6625880250de2164444b808e84330864012838b0a6e14d429c8511085e128c17a863d0ca2197c32c84bd0632083421b830f0e7619241128079010218c439f876705320302251c42f004a0e2c3a3853900021474329865b0c82083434082630d121cec002442f8a221b8a1c5c6f10a2212f421b830f004a14e42a287530ab60e2c3ae829310190e2e3a38753085e0e2c0128001047e18f2217c51107160094371864087171d1c01286f1097a144421b830f0a721d4c2ad85ab0716000430e438b8de2144425e8437061e1d1c01287530a72156c2d583190cb6197c13187bf0c96128c0de40258a6e14d428882c10716164c29a8537058214e40838025100210bc31d86810c7110be29a85370582009437883c7100216dc2dc842f119d16de37883c70a6a14dc160851306ba187403c8107045614d429b82c1004a1d1c29c864f0fe2191c2db80088b7314d429b82c10a221f0c21840258a6e14d4289802505ea0f1c1ae45938a6a14dc160851110e60e2e21b84bd05e90e261df85d487030e241c5851a85a704cc30b42b586d2198416985bb07020ad2166c4590599163e23285c48b1b119426b85c48b130c9c1dd83e888230ff403683e888130efc41144078742156a202c32b09f1100e40480e303ea09d414b41c98a620722177c2ef0ba50d36120834c87df11b4304400b8b22002a1b7c3ef06dd0f4e1f783d2879f0fbc1e7433187de0cc2073c3ef01cd0fb61f783ec8803101431143ff8806188a1fec4010c450fa61ff862287cf101c31140e381c6188a1f2c3e50c450ece1d9862287630ec431143af875e188a1b3c3670c450dae1b5862287870ff4311432f865e188a195c32b0c450f061f38622877f0fa43114327864e188a1ddc3bb0c450ef61e1862287430f04311436d8b12188a1b1c3bf0c45037e06f862285fb164c31142b9877a188a0cec58f0c4505f62c6862281c30384311409b86da188a005c5850b1e002a02cc13702f9009e248867880171874311800b0c5218ac01382b9035a186c29c80590c260f2c0ce85590dee185c24888b10c49016600c86230c5606b430d800b0c52)))) (q (q (q (ReplayFast.packedGroup 6 0x2202bc0290c52085c010813500b2015c2df86b90cfe184c1d583fa80b300a43148539026a231435383b50cfe184c02c8333026e008202cc2171112064c43c40578042066c0148629042e04d425384b1096e154427184e70c4a0bd402b808b0c2603543b2817f0c29015e19f8491046a04e40e4835d020e0b8c45486fb01f2112a014c525004204d43be88550a961bbc309838d092200a430b805700b20a2412e82630c3600ac374841f008a00240cc80c1058601b438440598a3a0a141f8856880af0e7c28e8287051e035c1f8884508ee2232014c0290a4a02cc135887b051d00860b3862900ae185c29281350a961bbc1c6849100520084309805904ba098c30d802b083e1ba402280090182235c1e182c280b3147402d8568805314942908265005100860b3862900ae149428e854b072e1bbc09a80cf051e0a240ee82630c36008430a805908f6034e30b81330c31016637784910c2e14941a18625043207ac02c856505aa018442140218922015c30b81670c5204d427f80210c3218940a082fb1111033e0b386290a4a14742a583970dde0c1406780d30b4a0f8435d4057826a04ec30a833d02ce18a43df85e10eca1bbc24f85830252099c42f861303c604d436b8625092214942a5838d02f2187c22e82e100ae0a840838687023104ee0b386290dde127c24886d70c4a1dd4292854b071a04d40a8846d027618641b3835706b2212c03c8211041e08ac083811d0ba21bac33d4179813619aa09dc23f042a04ec1174167826a0ae40b386f107be059c29c861b0a3a04d413185230ace131c2b483d90de20ae40ce832709ea0ffc0ee88aa814b02940d64167826a0ae40b38625033a1f5a0b3c1350842067420284a7096e0bd40b383670a6d059e09a82b9033a101425384b705ea0cfc0b3809b083620ba0b3c44f081604d41a1819d080a124425384b7084e0bd415080610a61008624984990a3a00820b0c37d0c2d054e12781f10cfd036606c814f80021bda06cc615000218ac09a838d079619fc3098475082a12ac06a855500161864386861f08ba1d9430b889507f208e41c98185063e036435d413785ce1852097c4b50c2d043e24d86168207147c3b640f7878e168a07ac20909e500e60978616801f078c14780d1109e0a1c39d85d6801b003c0f1884f050e1d440e38113034a069c0068307092e00e42d485ad0b2e14a4135400f83c60a3c068884f0226168445f800f045503ce09b8616803f007c32140c38f7a185a055c0010381029e0ad8178813f07fc30b4077913218b201dc03b0b5a17b203ac241043609bc29c84890476027c03a880f082a01da04fc5390912123c0818077843614e439881d90702027a03ac37d043609bc39881d90f66027a016c02d0e920a3a016c00308160b5c3b2802d051e0a240f282d504ba18543108061067a1a8c1df80750c5618642f7811f117d01d611f82150e822224055406186ce1882029c6710c3100b622b83188007000c3fb80c303be000c06a851f08ae1d940d182a9054a102c01680530986032c06483f705b21f2c21f80610df612542f886050ced018608781a102a61ec405385c700ea01dc23e85f0805b147c22b840b01ee018401640538346030c0ef81e50b42172400180d50eca03cc15280530d7503ce20584570a3e030c0f281df0b4a17fc00180d50eca068c3e5844105b20b041fb856307c5030e3a88002805b0b6421f40038a3e115c00181df081614d2001c1a3054a0a9c20584570a3e00b421f844105b20b6c18180030b8e07e41fc80f701860eb42fc859f00a7125402986fa8187126c39b8053821e054a001c51f08ae068c205802d087e0b6c18182d908820aa415282a700a6000c2e585c90b9a03cc28780f50b32084406185ed01ee03440b040f785160fe2061c495018503ce079833b0be201dc24a883501871bec08384848007147c22b840b03460a9c152802d087e0b6402982db06061104061850f01e616cc001815280a717ac02985f10a4e14b41d683f907e6034443d88da81e70de41ba83f2818703d40a9405386f60ddc1f9402d83460aa415284570a3e014c08b80c303c6059c22d843d029e00b416e81cd07ee03440fc81b31082173c3f8818680a7147c0d182a505520a9c02982eb0582034406b81f9036621042e783db0a5e15a4142826301e6041c08f848481e7102c0c381a501ee03cc28787cb06ea0b641f942c183460a24030c51f08ae0c84175840b0672172403081b30ac615841fa83f706ea0b6428787cb01ea0b02030c51f08ae102c1ee806107ea0fdc1bb837505b2143c07a87ca8673181c2f784d086432254190828b86e60fda030c0cb00c20fda0fcc0d101ae16c2029c1a3054a07e4153828b092a147c22b840b03460a9c15281f90516132437d810f00a617ac1d6837f01a20ce41fa437f912a13242d285a10bfe17241f183f300c30b6416040538b8e17ec1bf83e30b62014c0f280d70642215c030437f8a3e034416082d907ee0ce60658288851717c42cf828b0c0a17e40f284d1075a08e435d41f98336108424d86d706fe12340fc428b8be2167c2f686050bf221ec26883ad0516225442241a38816115c2158427020e045c08f8121021e068c24a849d08fe03542b585f10b320ce4242838f0695121624286148ad7035c068851f0b6214d60e78286890b) (ReplayFast.packedGroup 6 0x3de3d4861681cf1b9430b40d98d96185a01fc03f0c2d00f601e861681af062430b40cf831e185a05ac19b0989010e02186168167063430b40b183ee185a04cc19b032902560cd8196811f06e430b4045808a185a042c4c10c2d02060de861680fb12a430b40758976185a036c4b90c2d019625f861680bb04fc30b40598286185a02bc1fb0c2d01560fe8616805f0e6c075825f117615343cc884f0c6e15cc1918425055e17c42d383f903f200bc0f0816a80a3127c08a8468809b0bec30b40418316185a018c5bd010900b6002862880530a8c30b400b8cce0ba4334400780421872002c005000e18740148625001600b430e8591006218643f588090ada02d404740318c2a116431080310922129c25b842d08521fec0d882f5055e0aac206807d06e100c6013861d0082188407f861f0b0e18ac02b861508b216442ad822b071a00c4040807d01060d1c207840d00ba120c1a540418b221884020862b0bc6133411e86190df612442ad822b0cda1e5a020c40b0b221bec248855b00621864187855480630e3430a84590b2218843b88081068e184c09e866d09d6186a016c1070f5e1d7c30c400b80521894003861d0b2200143108027048208143648613073a0d342f1829704ea002c032861f0f82041c3ce4029800e02fc30e40058686001c30e80050486186a002c0050c2a001c30e85910052185c39d8619042a1fac2b6888906a6107433f4029800e18740148619025a1faa014c029000a1ffa014c0070c3a16440a9400b8b2201342ee4005800e187400580050c31002e0b180550fd50016003861d0482178c31580750c36015c106820500161b2414b861304ba09d4028822500fe02540028222800f0084315802d0c3609f401486190a66009c2c2857b09aa001c312824f0cda19fc2af4007804218ac13e857b098e06d410d828300ae001c227840b0c3e11040a68449048a07cc2708471051a041c0bb402d8052186410680210c5614cc013802d0c42089403e8083021a00c430b402d80521864016861307960084340862b0b0a0f1441387930c2d00b60148619041a00843158533004e0354144822504ba01fc03d810d0c2e161425c857b0e9e03dc26a82f480530ab430a80210c5616140148613005a185c25c86b6805b0b9c01340298a6600a200fc2f3003d009e0ce856d028e129c1d086f1033a1552009c39f0025001e02080070c52009c02c806d0c3a000c30b84b90a6615f42bd83d909aa1b741f5820105ea00b407b86130d6a1882020c0070c52009c02c806d0c3a000c30b84b90a6609743cd8201029600b6353803f037a188408387d0800f009c016827d000d00b60138059005a124424d86170082001e30d877f0c261794310800709961862020c02700ae016422982d70816108429f821b111615f426384db09aa11040a6823b009e0fac0f782f506520e140208473048205b40b78071095e039a016c4530816114421384290c420a8408386790c3614fc445857d098e0f6408182d907e60d841c683a306be0d3c01588210c31009e01686290162026429f861b004e02c404c853b0a7a0bd41938523005a18a42a585490936185c19b838d07fe0fa42c084db0732184c1d38060816300b4314805700b2114c16b827d0c3614ac2a48491016218643cd832f0842152c2a4838d0936185c0f783130452131c2bb84730a2a110c1ff823f00ca05ca058c02d0c52016422986830c2e0bfc30981b70c3614fc13e821b04261ba420f85f3095e0cbc0588008805b02cc036861d0a66016425c84a7096e185c17a83c1076215e427283ff019a00b2059c5a307620e8420482f480db12b4266806d07d60bd2036c533114d016626b81b50c360164314806d0a2214ec29e825305ea185405586250166033c25d861708ba0942067c5750c2a14ec29e82f5019e187422e80d704a2185a06bc1ff09ea0c9c3bf83510c25033e17b86150a561524249849b0c2e1f9c2a58313064e213c15883cc816714ac2c0879b0a921a3408740ab88be0296259830880db06d430d80590c5214ac30784df0d42187433a825d0a56135c33181710c2a117c2a482890c4a1264249849b0c2e0c4c3f3854b065e07e41c885f080b3135c3ef88e10d6d015e00c851d0a3e1864315821509ae015c31485850fbe01b430f80590c420cf430182f5096e03da036c4d70b0a1f7c29984650b761f0c0b840598a3a18ac29985850a3e13a41a182d70156118c31240578a3e147431584d709f6015c31080590c3a09dc267806c80b3015c310851f0a3a18ac26b805904a6185447a840906da01b43ef825d0f360bd43df868d0c2d01b61b682d080b3015c310851f0a3a18ac28888f500b5015e28e862b0a3e015c288805900b70db41c440598032186428e862b000e20cc30940578a3a18ac00c8619000e184c19e82150a3e180c1a082f5068613ec02b877d06da01842c440578a3a18ac27d877d077d00a62a7858503d1008609a80290c52015c30d8263014a186402c80210c260f2c0458289019a0cf43bc86910181008602b861b04c61fdc010405980ae186c0528619005218a401081350aba053c06c88c3082a19fa02bc0290c52008409a80570c32002c35c86130fee097410d846080af008409a80570c2e0f4402c825d05120354092861280b304d402b861707a200a431485390b36)) (q (ReplayFast.packedGroup 6 0x1cd408384270542086c004800f0086216a01ac621033200c42488493093219c402b85e5117600d430d8081007e03c201ac39b01aa1d441fc885500bd00c618d862080230014008402f8aaa155c0c088e080231854314861d005e006c3128031042a116412880110116052a018c02f0686006c31280310c3100461d180d50fee214c075828f109e22840f086bb019218440568011007500c622c811b0e6e124c24c868b0456219442a82110e1600542f683a3006100be30a861d0c42006c312802f0c51006e00d81150496006c0be8625006a126c03381c7027e18e408f817103b21bec0ca40678c4a00d424d801b02fa071c0b881d9116a065201ac01b038e00d400d817d038e043a029c0e1053500d60be8291038208d2013c1b10471006e013801b006a186410a823f00a608ba01ac625003601ec314803510421a0c2268457032a056c10381730c3e111c04d81fd0a2e051c05a403581661864338823f042a0cf401e823700ce22240aa874102e205ac1b3804f024e00d43c2806905ca10040dc841a81670ea405981b70c3e026c0f184710656015c0b981ad038213da059c12b0c3600ac10d800f007e037c060408388ae0a9c1a2407b8c42006c3128171049605cc03d8671042a08fc03382df009e187c19788b9071a0e9c0d683fe80f718641808395074a141403188710106044433d400f801e013a033c15900cd01c6429807a8037006c038805d82e60172038c61d0c42189400d824b074e22e430f832b02e605c41b58401019a0a2412e81e90a461a7a02ec17106ce16240f582f5075e0ff420880e480371854312801b066a092a00dc6250c3a006c310805d0c4a006c30c84590236142c0d5801680370d0c013862903ee074c30c801b019a037c02781bf039a186c144828f04c2079c162401b810e06c405980f101f200fc19780710182006c00441d38236074a02ec08b01b2017435e41f782e607dc0fc82f503d706cc0de81ea83c705cc195840107ce069c0fc822905ea06f40a141d3844608ac16683490e1505960d880b281e30734027407f8362074c0fd401981aa0e8c00c885509ba152c3c783f90a0e149c03f831f04460144078854c822b09040b281c702fa090414881590d4a078a086c27b009e03741018294816f00fc06080b7013a0f3c086801d0229087e05884f08167087c0594217807e013a0f1c1710449073610b800e8347013c06e829a808b07c402280c082cb1e7c129413f838e068a042c0dd009d019e0e6823a807b19c411f823711120554033400f8362074c127400d8f7e078c0068165001d007601e831506160074040405980b2021409f41db832a1ed40ed4253838e05f414e424f80820952106c20d091e19720d7c25d035d092e013862884870b540b54239839207a211ac17103b108a60138491071a153431441d183a2013a0aec1730426057417a4225838e07a2109c1b503660bd2104c1c703b5080630a81ff8f42186204bc241040a025a0bfc33f02fd07f623284bc831f0224004413d804a109a059c0b3027a027412d40838456088c041820f0cf504060c7810083d705c40f541fb8382076a051c0a307a5039605180e4816f02dc30940bb8176184a06fc0df0c2507e61de861283ef0ecc309403f807e184a021c0430c250226044861281bb037430941f38796184a022c0450c2507c61e48612813b027430940af815e184a0f7c55d07d907ae2bc862a83d315f431541db8af618aa0ecc5810c5505f60be862a83a709fc31541d184f218aa0e6c2810c550726139862a838f09dc31541c189b618aa0dec4d50c5506e62b7862a836b14f431541b38a7618aa0d8c53f0c55042e22f810a8157104c05540d78072035a09ec21f0279042610281088273015c09c409388d6024a0d7c2150c9906b61cc8612831b063430941a7878218aa0c9c1930c5506960ce802680f701fc03d867a834708f40e9827083430bc41774199833218a20cec1990059066e18e8142833318840d78618832f1634315419589ae18aa01dc85310e2228401d419384fa03da0c7c27d0c5505ce1b6862a81e3204c25085290c02152c2ce837501e1031e063809b057611ac19e871b02e60bd202dc05b0c5506361b182ce80df01bc27740c18182184a0c5c23d05fa100a0c4c8b70c25061e04f80bc830b004c32d40f5865a03d20c0c3b90c2505fe10d867c82f30edc3094177848210620b9c3bb0e4d05c61df862a82df17f4309416d87ca0a4a06dc2b70c51012606d804904d902660e880988117022c309416b853218aa0b3c33d0495058615d80c7005105761c5862a82a700040b0401f8482007a095c3630c25035e0ae80d70cc903860708612824b14741068180809b013444440a7825e16d2017c459005d007e00f80a6822b02cc0044029807200a2046c08d02821464092405182561dd408a805110a1004e106852b0d021a2436a80130cf1054644988a108d1053e07c84f8829b11b42e840658d5a019421b414b81b208d402ec05d0011051e188831506ad050e1898616828323dc30b413f8902185a09ec6270c2d04ee0c2861682730b2c30b413789da185a033c0670c2d04ce1f78616824f049c30b412d91d6185a094c1410c2d04963ac86168233176c30b410f8d26185a086c3170c2d040e2fb8616817b02f430b40ff8336076a07cc1ef0c2d) (ReplayFast.packedGroup 6 0x18a402a807d00b6015400f80a70c4101f605e862880ab015402d801f0c521884088839b011d015602a8007042a08f411880d305f1015603e805b003e067200cc0550032024405b407d81b201f412580bd8a1a02f206cc00700fa007c31086190496038400f8135056e061a061c26f01c20bf421d40bd803e188205ac66910aa19a432981850c8102b606f861a804701dc011405b820e016a052c2fd0656027c03b84f880b7016c088819502e6029410940ab8cf2193a053c39d0222023e18d879909220a84083808e812b177c056407d803e066202cc2b70c41008e0618023010100860f98128803f0014010801f0c520254053861d00fa18540838059001b044c006407d803e01f2053c1c70f6a06540ed80ab0425025603b809480fb065408f401f800a008411081110c52001c00f807d040205fc083813d02160bd203ec111012a124403a807d0cf20bd40bf861a812b044409780a700720022044c09701121e02032c06d025e019403680010ab200241aa80d880b3044409e817303d60572010c61900b2043c0838215022202d40af8547020a008407e84d902fe025202cc111020e016400440bb847e185202cc097017602f2001c8070005006602c8002801f003c00c40938126000a09ec1a10005031e0638002827714240014139829a000a053c0a7000502360468002826f059c001413382c2000a032c0650005035e06b800281e703cc00141318306000a097c141000502ae0558002825b04b400140398072000a005c00b000504a60a98002824f1514001412588f2000a091c51b000502e605c80028003000400140a5814a000a05fc0bf0005048637b8002823f101c001411b885e000a08bc00f043103f607e80028217042c00141158e1a000a076c0ed000504462098002821f04ec001410d888a000a083c45f000500a60148002820716bc00140f98272000a077c0ef000503c6343800281d704cc00140e98d56000a023c04700050396174800281bf04a400140dd8f6e000a069c6c70005033e1eb80028187030c00140cb8e42000a064c00f0ca903062528002817b10d400140bb828a000a05ac131000502ce2358002815f0afc00140ad801e0aca04ec4b30005025e1638002811f10c4001408b8866000a041c439000501fe20b800280f710540014077825e000a035c46d000501a6258800280cf0aec001405f88de000a022c685000501063568002803f007c00140218006117c2e8401d80061ab4010400f8842000e002801d0006003c01ec8750c51008604586bc803b00740108002803b007430e402b811601da008c0dd013e06a402780410022023a00ec005007a18a400e804500f2022c01586890c310116001801d0c4a1fac30c81250c3609bc07b804501ba027c02780e70082144c2a1810305e900f601e8620808b012c02280bb013a0bd2025c1f102f20bd201ec0050c5200f4007404381c618e201fc4c70285003e007803f0316186201fc625007e092c280811b0d02007404f861b04de0bf4029403f8c2a038c007403d87361e44001403b83de0d92018c085043d007601680030dae1892007c0070007000c012800e80371ed404f81c70536033406e804f038208240ec81b503660f6417a83f700ea066a008c0af04b1003e00d8625005a058c0088003050618643d783a9038e1a0430d81b102ca086c007803100aa00fc06e8009017a0074310802b0181006e016801b0c4a0ea430c401b8022000c01d87b5003500ee00182410c2900c612b8255013a033c17a401b803602c430a4011806200ec31280050022116408b806b0cad004601d86390022000c0e38096807700143128011000600f422c8821029200ec32e403d800a18940088003023e00f44108645041a088a01ec1950f6a113422b803d0a22084c0cb830d040a18fa01ec1950f6a082201dc1b10392076a008c0110063000c012c7b5027d006e14b829f01ba0742008c0030036189400280250cae0924008860d022e193c31c81c9005f090408640258d0618a200bc1f50f6a072403f81a28023126c26940038c3a009400d802f007a005c00886250c3e000c0d787f6804b006c312802f002e00440028025093618a2012c4710062188401d803105ae00943144031868600c4314403b832a055c444803a805f005c008801b0c4a010c01786288087006c0ce87f5100500f600280170022006c3128629093600bc01e82d700620d0c0218025889e126c12485490a9a04842948527073e00941a240438116065401d403d807a022c30f803d08ae03a43478344807b1884041861e80770cf41b4858f056a0d6a017c49b03320d0c01782d70076102c22782490a92153409085290a4e0e7c09e403b832a122c017c6190416187a00bc01102c6006c00b87470c3a01b43fa802f01aa04dc2a9861b071a0a24147866f03861b3c025402f8fea1d1c017403582ca0be43bd40178c521874008801b0c4a005c22b861f089e06542454017806a015c01d805f0c3e11c400b83a9007a186200bc34301a6124400b810702a2089c29580430c35017e1a1805f0c32187c238803c80bf1cdc2a6854902460e7c1c885030a4e04f201dc05702c600ec069849900be124426584a30c36041c021405f874603543a887f70d3622540e180cb0095010e040803f0436003a01dc4d30cf2186c0b2802b0e6e))) (q (q (ReplayFast.packedGroup 5 0xb5417e809f0032014c28688530dde1e4408b806103da188200cc07705fa097413a8567065e00fa00bc61501c6004605f80110032005c30c86290f6a0e8c3be87950a9a148c30a8491044a04ec1ec887c802f006400881c70f6a005c100800b048201ac102829d006e021200dc85500a2186c039819e8033004400c801b0c32075431440198032004430c86210f6a00bc30a862907461dfc2a584fd0c36148c2348731004e0bdc1c3808e805f01dc005824100d603cc07c8045025a0cc200cc0110035002604b8008802302fc0dd80bf000a00bc01c86690ca6002c43a82d506de016405a826f02de03dc17a807500220064289803a8073186401c803d005e0cf402a838d03e205e404882f50c8a1cec32e821b01d1015619e802f008e049430a81130456080403c8102807300f403b8039008e07c40bc807b025e002201cc077013e087401c80d7042e0202027c07f0072022a017c02f0c41011e0448008805f01ac1208205021a002407780cb0a3205da011c0f300d6008a001c06d00ca0234001400b80161644076400b801602cc17e832b03ea13e4114816d01b900ae164809502f500a633880b900561464119400b8c52002c0148047005e1882023c067067a039409b8369057a000c05083830146222418a804101e100ae338811a8053002c014861910ee007a014c00b026e01e430c801f87461e3a005c00b0316002c125800b0056013c02382b705fa031c070801f0051011e005802b01c2031c17e801f0c9e00c629583d48057002c018802b056e011c3208067031900ae07082830056010c0c38640809f02cc052404781c2042419582fd092208a4060809d07fe0bd437781a68087019c04d812b0266063c1af40318016010a014c4230ca5002e0058029005e08f43f580d3015100be12687ea805300a4005862907361ca2015c05f016203cc12081751136056413a8030805300ac005802f0c5205bc02380c900aa013c17a809d064a00a424480fb01fe0264279404f84de086c134854103220fec244804f01fe03d202ac16f04de086c04982f504d20fec00480af010500be137802e808f0e6c048402b80160d0c137816f01ee046417a8011008e0062005c00b0c4100a628880ce8017062416b807d0056195c32280290e7619741378137031e09a4464800a8053019c16b805b005205e4005402b8056029c02a8091071a0392053c07f014e02ac137816f04d20bd40f880e4814f124408a405580ce00a40bc80e48057015401540918f2a1852047c19305e900ae015813680f701ec17a407d8172016e0c7813680ab039447181368033039c00c804e803f09bc21d4005800a) (ReplayFast.packedGroup 4 0x2ec01440038032002406a8001000618a41d1877f0a9a0a3c30d849103ba013406f400d800a140c29581cf0bad002600e8001801600040d281990496188430c80db000e002418083a500c6003430a824503ae07142938549045a004a006c057004500260038016800300140008007002100060048019001a18a400080d50eca185430c800700d61fd40348127078e19fc0de813100dd000600680010c51003600c800f0012006400386190036003430a401b80121864012801f0c361a04344811d003500961c6804b0e161c7c09c401f867a001c0d88123008d00260058009003e0086003805c803f00b40048019001f1864007861f003e01e409b4009800a001c010862900120092009c0270c35002600580070c32002430a824510aa009c009861a804f00140d88100804b010c12140198016187200bc17300ee02cc195814e8023031c12140078016001a000c00103e60482004c06b00ee03ac0278008801700440c5800a8023002c0128011017e18a2008c5250efa002c11e818901a61fac03c86d30065002e01780110032186400b80050016075416a816b0c41005e00c8011002e071c0be8027013e014a00cc019005f00441254019802e004430c80190226072c111822b092e127c1078071004f030c0ff40198022001400585250a3e)) (q (ReplayFast.packedGroup 3 0x147c003800b0002185422a87650f7e0314004869f090e0032004c0030032000430a800b0eca033400787bf018a188416486370eea0bb42ec85970b8600240038048801f091c0184001855a0002005c009000600040038041001e00d430d852b00161af42a5861505f20e34043821501ae06b2007c621000205a441480790159002e16980008013001400c851f0006188400080070bca0e6c267861b0f321dcc03c801501be00ac2298895066618543b287bf01a20032001c00b0012008401680190012000c06a83a3001e187c3be8855051e0fe43fb852703be079418f84670d75003e00080190012000c06a87650c2a) (ReplayFast.packedGroup 0 0x5a001400c80030c42)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459260 : (runProg 6 (evenMask 217) (s2459260,get4 s2459260 0) p2459260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  intro h12 h28 h30 h44 h56 h58 h60 h64 h75 h91 h94 h107 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3895 u12 12) u76 76)
  have u67 := (R (R Z3896 u12 12) u76 76)
  have u33 := (R (R Z3946 u12 12) u76 76)
  have u97 := (R (R Z3947 u12 12) u76 76)
  have u39 := (R (R Z3949 u12 12) u76 76)
  have u103 := (R (R Z3950 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2459260 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z1224 120),Z2484,Z3813⟩,⟨Z459,(R u91 Z1597 91),(R u37 Z2716 37),Z459⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),(R u57 Z2922 57),(R u65 Z849 65)⟩,⟨Z1025,(R u101 Z2307 101),(R Z3262 u123 123),Z1025⟩⟩,⟨⟨(R u65 Z67 65),Z1288,Z2541,(R (R Z3951 u12 12) u76 76)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1712,(R Z2776 u56 56),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨Z883,Z2029,(R u57 Z3010 57),Z883⟩,⟨Z1088,Z2344,Z3325,Z1088⟩⟩,⟨⟨Z289,(R u91 Z1425 91),(R Z2616 u179 179),Z3990⟩,⟨(R Z704 u94 94),Z1755,Z2798,(R Z704 u94 94)⟩,⟨Z908,(R u121 (R u107 Z2102 107) 121),(R u121 Z3149 121),Z908⟩,⟨(R u7 Z1132 7),Z2369,Z3446,(R u7 Z1132 7)⟩⟩,⟨⟨(R Z360 u136 136),Z1556,Z2676,Z4073⟩,⟨Z800,(R (R Z1844 u44 44) u164 164),(R Z2858 u103 103),Z800⟩,⟨(R Z966 u67 67),(R u107 (R u75 Z2203 75) 107),Z3226,(R Z966 u67 67)⟩,⟨Z1187,(R (R Z2404 u39 39) u43 43),Z3645,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u120 Z1228 120),Z2488,Z3823⟩,⟨Z484,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u101 Z2738 101),Z484⟩,⟨Z866,(R u101 Z1932 101),(R u57 Z2926 57),Z866⟩,⟨Z1050,(R u101 Z2320 101),(R u120 Z3298 120),Z1050⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),(R (R Z3958 u12 12) u76 76)⟩,⟨(R Z674 u142 142),Z1728,(R u120 Z2783 120),(R Z674 u142 142)⟩,⟨Z892,(R u120 Z2053 120),(R u57 Z3111 57),Z892⟩,⟨(R (R Z1102 u30 30) u150 150),Z2349,Z3372,(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1469 u30 30) u157 157),(R Z2644 u123 123),Z4002⟩,⟨(R u7 Z719 7),(R Z1760 u97 97),Z2817,(R u7 Z719 7)⟩,⟨Z913,Z2135,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z913⟩,⟨(R u7 Z1145 7),Z2373,Z3501,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1568,Z2683,Z4138⟩,⟨(R (R Z809 u76 76) u79 79),Z1868,(R u120 Z2899 120),(R (R Z809 u76 76) u79 79)⟩,⟨(R (R Z995 u28 28) u148 148),(R u107 Z2251 107),(R (R Z3234 u64 64) u191 191),(R (R Z995 u28 28) u148 148)⟩,⟨(R Z1205 u56 56),(R u107 Z2414 107),Z3666,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u57 Z1245 57),(R u57 Z2499 57),Z3868⟩,⟨(R (R Z490 u73 73) u76 76),Z1642,Z2753,(R (R Z490 u73 73) u76 76)⟩,⟨Z873,(R u101 Z1937 101),(R u121 Z2939 121),Z873⟩,⟨Z1064,Z2332,(R u120 Z3305 120),Z1064⟩⟩,⟨⟨Z179,(R (R Z1337 u94 94) u122 122),(R Z2588 u122 122),Z3965⟩,⟨Z682,(R Z1734 u33 33),(R u120 Z2790 120),Z682⟩,⟨Z899,(R Z2059 u103 103),(R u57 Z3118 57),Z899⟩,⟨Z1112,Z2358,Z3384,Z1112⟩⟩,⟨⟨Z334,Z1493,Z2650,Z4019⟩,⟨Z768,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R (R Z2830 u39 39) u56 56),Z768⟩,⟨Z924,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3198,Z924⟩,⟨(R u71 Z1158 71),Z2378,Z3524,(R u71 Z1158 71)⟩⟩,⟨⟨Z386,Z1581,(R u120 Z2692 120),Z386⟩,⟨(R u1 Z821 1),(R u101 Z1892 101),(R u120 Z2907 120),(R u1 Z821 1)⟩,⟨Z1016,Z2276,Z3246,Z1016⟩,⟨Z1213,Z2439,Z3699,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1270 121),(R u121 Z2525 121),(R (R Z3942 u12 12) u76 76)⟩,⟨(R Z621 u5 5),(R Z1655 u94 94),Z2770,(R Z621 u5 5)⟩,⟨Z878,(R u101 Z1941 101),(R u121 Z2943 121),Z878⟩,⟨(R Z1075 u69 69),Z2340,Z3319,(R Z1075 u69 69)⟩⟩,⟨⟨(R Z269 u5 5),(R u91 (R u75 Z1384 75) 91),(R Z2593 u122 122),Z3981⟩,⟨Z700,Z1751,(R u120 Z2794 120),Z700⟩,⟨Z904,(R u57 Z2083 57),(R u121 Z3138 121),Z904⟩,⟨(R Z1126 u94 94),Z2365,Z3390,(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1497 u94 94),(R u60 Z2662 60),Z4050⟩,⟨(R Z779 u12 12),Z1819,(R u120 Z2839 120),(R Z779 u12 12)⟩,⟨(R u91 Z948 91),(R Z2166 u122 122),(R (R Z3209 u94 94) u122 122),(R u91 Z948 91)⟩,⟨(R u71 Z1167 71),Z2382,Z3611,(R u71 Z1167 71)⟩⟩,⟨⟨Z440,Z1588,(R u37 Z2706 37),Z440⟩,⟨(R u65 Z840 65),(R u37 Z1906 37),(R u120 Z2911 120),(R u65 Z840 65)⟩,⟨Z1020,(R u37 Z2287 37),(R Z3258 u123 123),Z1020⟩,⟨Z1220,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1225,Z2485,Z3816⟩,⟨Z460,Z1606,(R u101 Z2729 101),Z460⟩,⟨(R u65 Z856 65),(R u37 Z1912 37),(R u57 Z2923 57),(R u65 Z856 65)⟩,⟨Z1028,(R u101 Z2310 101),(R Z3263 u123 123),Z1028⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2548,(R (R Z3953 u12 12) u76 76)⟩,⟨Z652,Z1723,(R Z2777 u56 56),Z652⟩,⟨Z884,(R (R Z2034 u39 39) u56 56),Z3105,Z884⟩,⟨Z1089,Z2345,Z3327,Z1089⟩⟩,⟨⟨Z290,Z1431,(R Z2618 u179 179),Z3993⟩,⟨(R u7 Z707 7),Z1756,Z2799,(R u7 Z707 7)⟩,⟨Z909,Z2117,(R u121 Z3150 121),Z909⟩,⟨(R u7 Z1137 7),Z2370,Z3469,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z361 71),Z1557,Z2677,Z4077⟩,⟨Z804,Z1846,(R u120 Z2887 120),Z804⟩,⟨Z970,(R u107 (R u75 Z2214 75) 107),Z3231,Z970⟩,⟨Z1193,(R (R Z2408 u39 39) u43 43),Z3661,Z1193⟩⟩⟩,⟨⟨⟨Z35,Z1235,(R u57 Z2490 57),Z3824⟩,⟨Z485,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u101 Z2742 101),Z485⟩,⟨Z868,(R u101 Z1933 101),(R u57 Z2927 57),Z868⟩,⟨Z1051,(R u101 Z2322 101),(R u120 Z3299 120),Z1051⟩⟩,⟨⟨Z87,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),(R (R Z3959 u12 12) u76 76)⟩,⟨(R (R Z675 u30 30) u142 142),Z1729,Z2784,(R (R Z675 u30 30) u142 142)⟩,⟨Z894,(R u120 Z2054 120),(R u57 Z3112 57),Z894⟩,⟨Z1103,Z2351,Z3373,Z1103⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1470 u30 30) u157 157),(R Z2645 u123 123),Z4008⟩,⟨(R u7 Z725 7),(R Z1761 u97 97),Z2821,(R u7 Z725 7)⟩,⟨Z914,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z914⟩,⟨(R u7 Z1146 7),Z2374,Z3505,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1569,(R u120 Z2685 120),(R u71 Z368 71)⟩,⟨Z811,(R u37 Z1885 37),(R u120 Z2904 120),Z811⟩,⟨(R (R Z996 u28 28) u148 148),(R u107 Z2254 107),(R (R Z3235 u64 64) u191 191),(R (R Z996 u28 28) u148 148)⟩,⟨Z1209,(R u107 Z2420 107),Z3668,Z1209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1253 57),(R u121 Z2516 121),(R (R Z3939 u12 12) u76 76)⟩,⟨Z599,Z1651,Z2758,Z599⟩,⟨Z875,(R u101 Z1938 101),(R u121 Z2940 121),Z875⟩,⟨Z1067,Z2333,(R u120 Z3310 120),Z1067⟩⟩,⟨⟨Z183,(R Z1338 u122 122),(R Z2589 u122 122),Z3971⟩,⟨Z685,(R Z1735 u33 33),(R u120 Z2791 120),Z685⟩,⟨Z901,Z2064,(R u121 Z3132 121),Z901⟩,⟨(R Z1123 u94 94),Z2359,Z3385,(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z336 7),(R Z1494 u94 94),(R u60 Z2655 60),Z4025⟩,⟨Z772,(R u107 Z1799 107),(R u120 Z2833 120),Z772⟩,⟨(R (R Z938 u3 3) u27 27),Z2150,(R Z3205 u122 122),(R (R Z938 u3 3) u27 27)⟩,⟨(R u71 Z1161 71),Z2379,Z3525,(R u71 Z1161 71)⟩⟩,⟨⟨(R u1 Z392 1),Z1583,(R Z2697 u124 124),(R u1 Z392 1)⟩,⟨(R u1 Z823 1),(R u101 Z1901 101),(R u120 Z2908 120),(R u1 Z823 1)⟩,⟨Z1017,(R u37 Z2278 37),Z3251,Z1017⟩,⟨(R u120 Z1215 120),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3701,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 (R u91 Z1274 91) 121),(R u121 Z2529 121),(R (R Z3944 u12 12) u76 76)⟩,⟨(R Z625 u5 5),(R Z1656 u94 94),Z2771,(R Z625 u5 5)⟩,⟨Z879,Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123),Z879⟩,⟨Z1076,Z2341,Z3321,Z1076⟩⟩,⟨⟨(R Z270 u5 5),(R (R u91 Z1389 91) u123 123),Z2594,Z3983⟩,⟨(R Z701 u94 94),Z1752,(R u120 Z2795 120),(R Z701 u94 94)⟩,⟨Z905,(R (R Z2086 u33 33) u43 43),(R u121 Z3142 121),Z905⟩,⟨(R Z1127 u94 94),Z2366,Z3412,(R Z1127 u94 94)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1498 u94 94),Z2663,Z4056⟩,⟨(R Z780 u12 12),Z1822,(R u120 Z2841 120),(R Z780 u12 12)⟩,⟨(R u91 Z952 91),(R Z2167 u122 122),(R (R Z3210 u94 94) u122 122),(R u91 Z952 91)⟩,⟨(R u71 Z1171 71),Z2385,Z3613,(R u71 Z1171 71)⟩⟩,⟨⟨Z446,(R u91 Z1590 91),(R u37 Z2710 37),Z446⟩,⟨(R u65 Z843 65),(R u37 Z1907 37),(R u57 Z2919 57),(R u65 Z843 65)⟩,⟨Z1021,(R u37 Z2290 37),(R Z3259 u123 123),Z1021⟩,⟨(R u120 Z1221 120),Z2465,Z3752,(R u120 Z1221 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u120 Z1226 120),Z2486,Z3820⟩,⟨(R Z462 u12 12),Z1614,(R u101 Z2732 101),(R Z462 u12 12)⟩,⟨Z859,(R u37 Z1913 37),(R u57 Z2924 57),Z859⟩,⟨(R Z1046 u5 5),(R u101 Z2311 101),(R u120 Z3292 120),(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2560,(R (R Z3954 u12 12) u76 76)⟩,⟨Z653,Z1724,(R u120 Z2780 120),Z653⟩,⟨Z887,(R u120 Z2049 120),(R u57 Z3106 57),Z887⟩,⟨(R (R Z1097 u30 30) u150 150),Z2346,Z3328,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨Z293,(R (R Z1446 u76 76) u124 124),(R Z2641 u123 123),Z3997⟩,⟨(R u7 Z713 7),Z1757,Z2804,(R u7 Z713 7)⟩,⟨Z910,Z2124,Z3158,Z910⟩,⟨(R u7 Z1139 7),Z2371,Z3488,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1562,(R u120 Z2679 120),Z4078⟩,⟨(R (R Z805 u76 76) u79 79),Z1854,(R u120 Z2888 120),(R (R Z805 u76 76) u79 79)⟩,⟨(R (R Z991 u28 28) u148 148),(R (R u107 Z2217 107) u123 123),(R (R Z3232 u64 64) u191 191),(R (R Z991 u28 28) u148 148)⟩,⟨Z1196,(R u107 Z2409 107),Z3663,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1242 57),(R u57 Z2493 57),Z3854⟩,⟨Z486,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u101 Z2745 101),Z486⟩,⟨Z869,(R u101 Z1934 101),(R u57 Z2928 57),Z869⟩,⟨Z1054,Z2329,Z3300,Z1054⟩⟩,⟨⟨Z160,Z1328,(R (R Z2567 u58 58) u178 178),Z3962⟩,⟨(R (R Z676 u30 30) u142 142),Z1730,Z2786,(R (R Z676 u30 30) u142 142)⟩,⟨Z895,(R u120 Z2056 120),(R u57 Z3116 57),Z895⟩,⟨Z1108,Z2354,Z3380,Z1108⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1471 u30 30) u157 157),Z2647,Z4011⟩,⟨Z758,(R Z1762 u97 97),Z2824,Z758⟩,⟨Z917,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z917⟩,⟨(R u7 Z1148 7),Z2375,Z3506,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1579 u27 27),(R u120 Z2686 120),(R u71 Z369 71)⟩,⟨(R u1 Z814 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2905 120),(R u1 Z814 1)⟩,⟨Z1006,Z2260,(R (R Z3236 u64 64) u191 191),Z1006⟩,⟨Z1210,(R (R Z2432 u79 79) u103 103),Z3670,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 (R u91 Z1265 91) 121),(R u121 Z2519 121),(R (R Z3940 u12 12) u76 76)⟩,⟨Z602,(R Z1653 u94 94),Z2760,Z602⟩,⟨Z876,(R u101 Z1939 101),(R u121 Z2941 121),Z876⟩,⟨(R Z1072 u69 69),Z2335,Z3317,(R Z1072 u69 69)⟩⟩,⟨⟨Z186,(R (R Z1339 u94 94) u122 122),(R Z2591 u122 122),Z3978⟩,⟨Z691,Z1749,(R u120 Z2792 120),Z691⟩,⟨Z902,(R u57 Z2070 57),(R u121 Z3136 121),Z902⟩,⟨(R Z1124 u94 94),Z2361,Z3386,(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z338 7),(R Z1495 u94 94),(R u60 Z2656 60),Z4028⟩,⟨Z774,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2834 120),Z774⟩,⟨(R u91 Z945 91),Z2161,(R (R Z3206 u94 94) u122 122),(R u91 Z945 91)⟩,⟨(R u71 Z1163 71),Z2380,Z3550,(R u71 Z1163 71)⟩⟩,⟨⟨(R u1 Z395 1),(R u91 Z1584 91),Z2700,(R u1 Z395 1)⟩,⟨(R u1 Z825 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2909 120),(R u1 Z825 1)⟩,⟨Z1018,(R u37 Z2281 37),Z3253,Z1018⟩,⟨(R u120 Z1217 120),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3704,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 (R u91 Z1276 91) 121),(R u121 Z2532 121),(R (R Z3945 u12 12) u76 76)⟩,⟨Z635,Z1657,Z2772,Z635⟩,⟨Z881,Z2011,(R u60 (R u57 Z3000 57) 60),Z881⟩,⟨Z1077,Z2342,Z3322,Z1077⟩⟩,⟨⟨Z285,(R u91 Z1421 91),Z2613,Z3984⟩,⟨(R Z702 u94 94),Z1753,Z2796,(R Z702 u94 94)⟩,⟨Z906,(R u121 (R u107 Z2093 107) 121),(R u121 Z3143 121),Z906⟩,⟨(R Z1128 u94 94),Z2367,Z3420,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z343 7),Z1553,(R u60 Z2667 60),Z4063⟩,⟨Z798,Z1831,Z2843,Z798⟩,⟨(R u91 Z954 91),(R Z2168 u122 122),Z3211,(R u91 Z954 91)⟩,⟨Z1182,Z2386,Z3632,Z1182⟩⟩,⟨⟨Z450,(R u91 Z1592 91),(R u37 Z2712 37),Z450⟩,⟨(R u65 Z845 65),(R u37 Z1909 37),(R u57 Z2920 57),(R u65 Z845 65)⟩,⟨Z1022,(R Z2299 u173 173),(R Z3260 u123 123),Z1022⟩,⟨Z1222,Z2479,Z3756,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z1227 120),Z2487,Z3821⟩,⟨Z483,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u101 Z2736 101),Z483⟩,⟨Z864,(R u37 Z1915 37),(R u57 Z2925 57),Z864⟩,⟨(R Z1049 u5 5),(R u101 Z2317 101),Z3294,(R Z1049 u5 5)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2562 u58 58) u178 178),(R (R Z3955 u12 12) u76 76)⟩,⟨(R (R Z673 u30 30) u142 142),Z1726,(R u120 Z2781 120),(R (R Z673 u30 30) u142 142)⟩,⟨Z891,(R u120 Z2051 120),(R u57 Z3110 57),Z891⟩,⟨(R (R Z1098 u30 30) u150 150),Z2348,Z3353,(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨(R Z296 u69 69),Z1447,(R Z2642 u123 123),Z3999⟩,⟨(R u7 Z714 7),Z1758,Z2806,(R u7 Z714 7)⟩,⟨Z911,Z2126,(R (R (R Z3179 u58 58) u64 64) u190 190),Z911⟩,⟨(R u7 Z1143 7),Z2372,Z3500,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1563,(R u120 Z2680 120),Z4112⟩,⟨(R (R Z807 u76 76) u79 79),Z1867,(R u120 Z2896 120),(R (R Z807 u76 76) u79 79)⟩,⟨(R (R Z992 u28 28) u148 148),(R u107 Z2250 107),(R (R Z3233 u64 64) u191 191),(R (R Z992 u28 28) u148 148)⟩,⟨Z1199,Z2411,Z3665,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1244 57),(R u57 Z2497 57),Z3866⟩,⟨(R (R Z488 u73 73) u76 76),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2748,(R (R Z488 u73 73) u76 76)⟩,⟨Z871,(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z871⟩,⟨Z1058,Z2330,(R u120 Z3304 120),Z1058⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z1336 u94 94) u122 122),Z2580,Z3964⟩,⟨Z680,Z1732,Z2788,Z680⟩,⟨Z897,(R u120 Z2057 120),(R u57 Z3117 57),Z897⟩,⟨Z1109,Z2356,Z3382,Z1109⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R (R Z1472 u30 30) u157 157),(R u60 Z2649 60),Z4018⟩,⟨Z761,Z1765,(R (R Z2829 u39 39) u56 56),Z761⟩,⟨Z921,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3187,Z921⟩,⟨(R u7 Z1149 7),Z2376,Z3519,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z370 71),(R u91 Z1580 91),Z2689,(R u71 Z370 71)⟩,⟨(R u1 Z817 1),(R u101 Z1891 101),(R u120 Z2906 120),(R u1 Z817 1)⟩,⟨Z1011,(R (R Z2275 u76 76) u124 124),Z3241,Z1011⟩,⟨(R u120 Z1212 120),Z2435,Z3689,(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1268 121),(R u121 Z2523 121),(R (R Z3941 u12 12) u76 76)⟩,⟨Z605,(R Z1654 u94 94),Z2762,Z605⟩,⟨Z877,(R u101 Z1940 101),(R u121 Z2942 121),Z877⟩,⟨(R Z1073 u69 69),Z2339,Z3318,(R Z1073 u69 69)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z1340 u94 94) u122 122),(R Z2592 u122 122),Z3979⟩,⟨(R Z699 u94 94),Z1750,(R u120 Z2793 120),(R Z699 u94 94)⟩,⟨Z903,(R u57 Z2074 57),(R u121 Z3137 121),Z903⟩,⟨Z1125,Z2362,Z3388,Z1125⟩⟩,⟨⟨(R u7 Z339 7),(R Z1496 u94 94),(R u60 Z2661 60),Z4032⟩,⟨Z778,Z1818,(R u120 Z2837 120),Z778⟩,⟨Z947,(R Z2164 u122 122),(R (R Z3207 u94 94) u122 122),Z947⟩,⟨(R u71 Z1165 71),Z2381,Z3610,(R u71 Z1165 71)⟩⟩,⟨⟨(R u1 Z396 1),(R u91 Z1586 91),(R u37 Z2703 37),(R u1 Z396 1)⟩,⟨(R u1 Z828 1),Z1905,(R u120 Z2910 120),(R u1 Z828 1)⟩,⟨Z1019,(R u37 Z2284 37),Z3257,Z1019⟩,⟨Z1219,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3743,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1279 121),(R Z2537 u97 97),(R (R Z3948 u12 12) u76 76)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R Z1658 u94 94),Z2773,(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨Z882,Z2022,(R u60 (R u57 Z3001 57) 60),Z882⟩,⟨Z1083,Z2343,Z3324,Z1083⟩⟩,⟨⟨Z287,(R u91 Z1422 91),(R Z2615 u179 179),Z3987⟩,⟨(R Z703 u94 94),Z1754,Z2797,(R Z703 u94 94)⟩,⟨Z907,(R u121 Z2096 121),(R u121 Z3144 121),Z907⟩,⟨Z1129,Z2368,Z3445,Z1129⟩⟩,⟨⟨(R u7 Z344 7),Z1555,(R u120 Z2674 120),Z4070⟩,⟨Z799,(R (R Z1843 u44 44) u164 164),Z2850,Z799⟩,⟨(R u91 Z958 91),(R Z2169 u122 122),Z3225,(R u91 Z958 91)⟩,⟨Z1184,Z2392,Z3635,Z1184⟩⟩,⟨⟨Z457,Z1594,(R u37 Z2714 37),Z457⟩,⟨(R u65 Z847 65),(R u37 Z1910 37),(R u57 Z2921 57),(R u65 Z847 65)⟩,⟨Z1023,(R u101 Z2304 101),Z3261,Z1023⟩,⟨(R u120 Z1223 120),Z2482,Z3757,(R u120 Z1223 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459260 ok2459260)
