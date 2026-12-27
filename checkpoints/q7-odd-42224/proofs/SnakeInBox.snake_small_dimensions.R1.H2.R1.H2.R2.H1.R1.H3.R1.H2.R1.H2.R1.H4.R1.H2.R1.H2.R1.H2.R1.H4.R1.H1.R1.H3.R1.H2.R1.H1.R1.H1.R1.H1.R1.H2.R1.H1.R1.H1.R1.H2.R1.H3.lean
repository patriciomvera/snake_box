import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2287719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644407416) (lf 57349) (lf 57349)) (lf 26391030824968) (lf 1827023) (lf 62129856716849)) (node (node (lf 1187857) (lf 14362001487) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 136903762043081) (lf 3162371)) (node (lf 10268893333) (lf 103916399599773) (lf 69825498701855) (lf 3178833)) (node (lf 123705863954585) (lf 14228717765) (lf 136905372803241) (lf 17046757502))) (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (lf 97318390292621) (lf 132506252353737) (lf 1007667)) (node (node (lf 14027202705) (lf 126458065109076) (lf 14027202705) (lf 14027202705)) (lf 29140413874196) (lf 6376104027) (lf 3244303)) (node (lf 119857371906203) (lf 69823350956091) (lf 9371954918371161129118) (lf 3178861)) (node (lf 1335331) (lf 43985364631560) (lf 1925291) (lf 136349643374616))) (node (node (node (lf 40134926016521) (lf 12885549120) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 50583239802948) (lf 8523833451)) (node (node (lf 46730922074117) (lf 131956831289446) (lf 46730922074117) (lf 46730922074117)) (lf 2039977) (lf 68725987057741) (lf 3244321)) (node (lf 1302559) (lf 12819325103) (lf 8302034753247350751392) (lf 11274616839)) (node (lf 3557072931) (lf 876635) (lf 139104127393965) (lf 16107405424))) (node (node (node (lf 253969) (lf 16107044931) (lf 253969) (lf 253969)) (lf 35737416572945) (lf 531476438915268630) (lf 139104060407996)) (node (lf 47830836387863) (lf 549471593488007194) (lf 139103322218653) (lf 3244351)) (node (lf 14966841503) (lf 12953575585) (lf 1892455) (lf 1695879)) (node (lf 10846892702916925472774) (lf 14027432133) (lf 110621361578709332567638062) (lf 131952670539816)))) (node (node (node (node (lf 155655) (lf 105565196386356) (lf 155655) (lf 155655)) (lf 8560081976655523119240) (lf 62128917192781) (lf 62129789599792)) (node (node (lf 3288604689) (lf 15435874383) (lf 3288604689) (lf 3288604689)) (lf 132504104607889) (lf 136904298930389) (lf 3252619)) (node (lf 14563877013) (lf 106115557138589) (lf 105785658228184424664121374) (lf 3342673)) (node (lf 123705863938201) (lf 98530627489893313900199942) (lf 1117020816129196200) (lf 98966247473176))) (node (node (node (lf 188423) (lf 12482895930) (lf 188423) (lf 188423)) (lf 6936768500368374268044) (lf 8855378520966094717072) (lf 8121147495)) (node (node (lf 3422724115) (lf 139652204838996) (lf 3422724115) (lf 3422724115)) (lf 103366241058964) (lf 6376087579) (lf 3178773)) (node (lf 86322065875085) (lf 69823216705567) (lf 53332690051105) (lf 3211631)) (node (lf 2886000675) (lf 114912455614601) (lf 8389501035) (lf 1409180))) (node (node (node (lf 110511187435657) (lf 123158187999296) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 120960776315076) (lf 8255135803)) (node (node (lf 10182981044251920580612) (lf 136355548954736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12148088985) (lf 12839492372788973043788) (lf 3227943)) (node (lf 6375612447) (lf 140200551866527) (lf 1013430876934635680) (lf 12080021511)) (node (lf 3557072901) (lf 1925325) (lf 1135039063399170220) (lf 11544100904))) (node (node (node (lf 385055) (lf 13422420040) (lf 385055) (lf 385055)) (lf 11215908654132681310224) (lf 122060287959238) (lf 69826438225983)) (node (lf 14429659287) (lf 855787295844155546) (lf 139103053652125) (lf 3178821)) (node (lf 53328528793625) (lf 581699) (lf 531485236082032678) (lf 14362402902)) (node (lf 11745419427) (lf 15906480325) (lf 132507192058031) (lf 12081004596)))) (node (node (node (node (lf 548899) (lf 13893009460) (lf 548899) (lf 548899)) (lf 96218878664867) (lf 101553310987325458780586000) (lf 8892402629997261095088)) (node (node (lf 9731940489) (lf 16643981391) (lf 9731940489) (lf 9731940489)) (lf 3959840803) (lf 136903762026649) (lf 3350935)) (node (lf 7969714099905612644488) (lf 139101174472861) (lf 140202833862871) (lf 3195229)) (node (lf 106113677861009) (lf 963883583378350214) (lf 8255299691) (lf 109961363914776))) (node (node (node (lf 1237127) (lf 123157785346106) (lf 1237127) (lf 1237127)) (lf 8707709976289488437388) (lf 6107619411) (lf 7986798679)) (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 1581237) (lf 14967070875) (lf 3326229)) (node (lf 121506840682645) (lf 106115691405487) (lf 53332622934048) (lf 3342703)) (node (lf 11476967587) (lf 128107668906181) (lf 8389501005) (lf 1278019))) (node (node (node (lf 1155085) (lf 138551351017536) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 120960574849172) (lf 8389607532)) (node (node (lf 117110136316053) (lf 139654620758136) (lf 117110136316053) (lf 117110136316053)) (lf 16711688345) (lf 139103053766869) (lf 3309867)) (node (lf 6375858207) (lf 1581121) (lf 15705358498) (lf 12885426183)) (node (lf 99517413531813) (lf 128657491869900) (lf 62129856929839) (lf 11274838056))) (node (node (node (lf 1433745) (lf 123158724870216) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 122060220711062) (lf 572024230268092478)) (node (lf 18143619768341) (lf 103366643761306) (lf 9298154428528259072156) (lf 3260743)) (node (lf 53330676293657) (lf 5167980613) (lf 1071984270166769830) (lf 15436144742)) (node (lf 1384489) (lf 8707854109071898083468) (lf 140203773452463) (lf 13423181896)))) (node (node (node (node (lf 1409359877) (lf 126455917625396) (lf 1409359877) (lf 1409359877)) (lf 129204227498147) (lf 132505178579145) (lf 1007735)) (node (node (lf 11879456905) (lf 17046683727) (lf 11879456905) (lf 11879456905)) (lf 29140480991253) (lf 9150593986187843240136) (lf 3326217)) (node (lf 1270064574955216914) (lf 139100905906333) (lf 122610245099679) (lf 3244383)) (node (lf 8265006124671624773784) (lf 40136939708425) (lf 1941739) (lf 117657945423896))) (node (node (node (lf 22541666164741) (lf 138550948364346) (lf 22541666164741) (lf 22541666164741)) (lf 4228259887) (lf 51132995625029) (lf 8523849851)) (node (node (lf 29138736029715) (lf 131956428636256) (lf 29138736029715) (lf 29138736029715)) (lf 1581225) (lf 68725987057755) (lf 3326231)) (node (lf 8117414157133615939732) (lf 12953575583) (lf 123710025179345) (lf 10200743943)) (node (lf 1400995) (lf 8560262142083443753096) (lf 139104127639725) (lf 14228357204))) (node (node (node (lf 112711552868493) (lf 14227767363) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 52232641372183) (lf 16980476124)) (node (lf 116560313417877) (lf 279255615845777434) (lf 139103322218709) (lf 3260721)) (node (lf 14966595743) (lf 35738289045536) (lf 7248314404) (lf 13422362631)) (node (lf 1368103) (lf 7315529805) (lf 69826438324327) (lf 116559507521576))) (node (node (node (lf 1433759) (lf 138551887888456) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 119311441764505) (lf 17114710206)) (node (lf 17593863946260) (lf 139101174472891) (lf 69825498701915) (lf 3244363)) (node (lf 10625756967207516225552) (lf 5704818693) (lf 136904835915977) (lf 16644104312)) (node (lf 26940786647049) (lf 778319) (lf 9372022478413690945710) (lf 14362706006))))) (node (node (node (node (node (lf 155653) (lf 16912842876) (lf 155653) (lf 155653)) (lf 11879653543) (lf 1958095) (lf 62129722499121)) (node (node (lf 2214731785) (lf 14362992726) (lf 2214731785) (lf 2214731785)) (lf 132503030833297) (lf 119311441666201) (lf 3187075)) (node (lf 119307280507029) (lf 139100906021037) (lf 69825364451415) (lf 3211601)) (node (lf 123708011454623) (lf 14228750533) (lf 132506789159081) (lf 10470227992))) (node (node (node (lf 4630814725) (lf 105565599039546) (lf 4630814725) (lf 4630814725)) (lf 95119232770189) (lf 123709085524113) (lf 679987)) (node (node (lf 7674638256168252833928) (lf 131955623329876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557064724) (lf 6241869907) (lf 3260687)) (node (lf 119859250970779) (lf 69823350956079) (lf 9371950412022486253726) (lf 3195245)) (node (lf 2617548835) (lf 43985364615176) (lf 1941613) (lf 138548666662936))) (node (node (node (lf 40134926082057) (lf 13893107776) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 50583239802900) (lf 8523833435)) (node (node (lf 46732801155093) (lf 136354877866086) (lf 46732801155093) (lf 46732801155093)) (lf 2039961) (lf 68725718556749) (lf 3277089)) (node (lf 2214846491) (lf 12819325087) (lf 1013431976714764448) (lf 11275395112)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 1135039063399415980) (lf 16644276344))) (node (node (node (lf 385041) (lf 16643981379) (lf 385041) (lf 385041)) (lf 62126769446953) (lf 122610110881991) (lf 139104060407996)) (node (lf 10256524826167014998022) (lf 4501284809600976371738) (lf 139103053717709) (lf 3277119)) (node (lf 8191210140627843104918) (lf 12953460897) (lf 64878568857670) (lf 14227767303)) (node (lf 10847144907794593103878) (lf 14832771277) (lf 110621361574202983892762670) (lf 136350717116456)))) (node (node (node (node (lf 286727) (lf 12080144436) (lf 286727) (lf 286727)) (lf 1400875) (lf 62128917192777) (lf 62129655382064)) (node (node (lf 5436088337) (lf 15436734566) (lf 5436088337) (lf 5436088337)) (lf 3959857203) (lf 123709622493337) (lf 3285391)) (node (lf 10805780617) (lf 139101174472885) (lf 105785658223678075989245982) (lf 3227987)) (node (lf 106113677893777) (lf 98531217785703672605851654) (lf 1925227) (lf 102264782405656))) (node (node (node (lf 319495) (lf 13893058618) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 5839167571) (lf 8121147479)) (node (node (lf 5570207763) (lf 123159664394326) (lf 5570207763) (lf 5570207763)) (lf 1564839) (lf 4501428942933745877018) (lf 3195157)) (node (lf 121506572230797) (lf 11732417495893935505438) (lf 53332689952801) (lf 3244399)) (node (lf 3422871587) (lf 119310502125705) (lf 8389533805) (lf 12080873524))) (node (node (node (lf 110512261177481) (lf 126456722931776) (lf 110512261177481) (lf 110512261177481)) (lf 11745452199) (lf 990910679573102740) (lf 2072701)) (node (node (lf 10182981059645083369476) (lf 138554572243056) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 16711590057) (lf 123709890978005) (lf 3309863)) (node (lf 2080595991) (lf 17114325167) (lf 1925351) (lf 12080701492)) (node (lf 95119098552483) (lf 1794255) (lf 1957999) (lf 98967321215016))) (node (node (node (lf 9961593105864873607174) (lf 13893173320) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11216124826914795094032) (lf 999917878962077846) (lf 572024230805094494)) (node (lf 14429708439) (lf 104466222637226) (lf 9298167940976811344076) (lf 3227973)) (node (lf 53330676293663) (lf 680003) (lf 531485236082032678) (lf 15033171975)) (node (lf 15503515811) (lf 13758931085) (lf 140203907735727) (lf 12483657786)))) (node (node (node (node (lf 9518817198302440767492) (lf 116560312827956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 101553901283135817486237712) (lf 1085498367919390896)) (node (node (lf 10805715085) (lf 16644694136) (lf 10805715085) (lf 10805715085)) (lf 3959840787) (lf 136904298930377) (lf 3178761)) (node (lf 1269787) (lf 103915996946589) (lf 123710025162911) (lf 3244381)) (node (lf 123705863905425) (lf 1035941177416278150) (lf 7449960491) (lf 10201194520))) (node (node (node (lf 1368199) (lf 126456320278586) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 5839151123) (lf 2039929)) (node (node (lf 5570256915) (lf 138552827412566) (lf 5570256915) (lf 5570256915)) (lf 1482921) (lf 122060556427418) (lf 3211543)) (node (lf 121506572181645) (lf 106115691405471) (lf 53332622835744) (lf 3252619)) (node (lf 1351843) (lf 8560262142083443769540) (lf 13429788193594314408012) (lf 13423050824))) (node (node (node (lf 147339658502148) (lf 139650862661696) (lf 147339658502148) (lf 147339658502148)) (lf 16040452263) (lf 1761367) (lf 8389607516)) (node (node (lf 117110136348821) (lf 139654889193596) (lf 117110136348821) (lf 117110136348821)) (lf 16711491737) (lf 121510733455517) (lf 3326251)) (node (lf 10805829787) (lf 35738356162593) (lf 7315431461) (lf 12886007872)) (node (lf 94569275629730) (lf 1679437) (lf 69826572574823) (lf 109962437656616))) (node (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (lf 132503030849709) (lf 123709622509781) (lf 572022031244836926)) (node (lf 13745439023113) (lf 104466155389082) (lf 9298167940976408625308) (lf 3342663)) (node (lf 53330676293649) (lf 5704851525) (lf 136905372803303) (lf 16107044871)) (node (lf 26940786663461) (lf 1695823) (lf 9372026984762366017742) (lf 1409103)))) (node (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (lf 129205167038635) (lf 132506252353741) (lf 974931)) (node (node (lf 14026940553) (lf 17047347326) (lf 14026940553) (lf 14026940553)) (lf 3557179428) (lf 9150562459341049888920) (lf 3178765)) (node (lf 102815008792731) (lf 1564735) (lf 140202699612319) (lf 3277151)) (node (lf 8265006124671624773776) (lf 44535120437257) (lf 15906726059) (lf 123155503644696))) (node (node (node (lf 40133852209157) (lf 139650460008506) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 51132995624981) (lf 8389615723)) (node (node (lf 46730922074131) (lf 136354475212896) (lf 46730922074131) (lf 46730922074131)) (lf 1581209) (lf 68725718605909) (lf 3195163)) (node (lf 8117414157133615939724) (lf 17114341567) (lf 123710025113761) (lf 10201653272)) (node (lf 1351717) (lf 745549) (lf 139104396091597) (lf 14362574934))) (node (node (node (lf 112711552966797) (lf 14362001475) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 531476438915366982) (lf 16980476092)) (node (lf 1237015) (lf 549473243359494186) (lf 123709890928797) (lf 3309873)) (node (lf 10671579287) (lf 35738289045536) (lf 557092) (lf 13422878792)) (node (lf 25841275035683) (lf 6241755205) (lf 69826438324271) (lf 117659019165736))) (node (node (node (lf 1695903) (lf 139651399532616) (lf 1695903) (lf 1695903)) (lf 97318390276241) (lf 123709622509769) (lf 17114579134)) (node (lf 13745371906056) (lf 103916399665325) (lf 53332690034719) (lf 3260747)) (node (lf 88521357631641) (lf 97926090784102505085681668) (lf 136904835915945) (lf 16912449543)) (node (lf 26391030841380) (lf 909391) (lf 1974385) (lf 15033794656))))) (node (node (node (node (node (lf 286725) (lf 17047060606) (lf 286725) (lf 286725)) (lf 15637749927) (lf 1712209) (lf 62129789829200)) (node (node (lf 3288473609) (lf 15033172047) (lf 3288473609) (lf 3288473609)) (lf 132504104607913) (lf 136903762043033) (lf 3195139)) (node (lf 14563877015) (lf 139100906021021) (lf 69825364418591) (lf 3244369)) (node (lf 88521223381137) (lf 1630279) (lf 136904835670185) (lf 92369177608216))) (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (lf 130303739125901) (lf 132505178546321) (lf 67078128812082)) (node (node (lf 1543675923) (lf 136353669906516) (lf 1543675923) (lf 1543675923)) (lf 12685058213) (lf 6241869851) (lf 3293455)) (node (lf 88521223397525) (lf 69823350956063) (lf 1843297) (lf 3244397)) (node (lf 2885984291) (lf 119310502125765) (lf 7584194667) (lf 139648178307096))) (node (node (node (lf 79791760533807327459983364) (lf 116561118134336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 46734747664404) (lf 8523833403)) (node (node (lf 46732801122309) (lf 138553901154406) (lf 46732801122309) (lf 46732801122309)) (lf 12953493673) (lf 12839366271999406669900) (lf 3326241)) (node (lf 2214846487) (lf 17114325179) (lf 1013431976714698912) (lf 1409031)) (node (lf 3557105701) (lf 1695949) (lf 1080994218401956012) (lf 16912711804))) (node (node (node (lf 253959) (lf 16912449603) (lf 253959) (lf 253959)) (lf 62125695639569) (lf 119311441649815) (lf 2089087)) (node (lf 10256777031044682629126) (lf 105016045559963) (lf 121510330736797) (lf 3326271)) (node (lf 1318945) (lf 869299194305052832) (lf 64878568857638) (lf 14228185172)) (node (lf 11745435815) (lf 15906513101) (lf 140203907735787) (lf 138549740404776)))) (node (node (node (node (lf 286739) (lf 109963242962996) (lf 286739) (lf 286739)) (lf 1342130966160039970) (lf 53331750363153) (lf 1085498367919587536)) (node (node (lf 5436219409) (lf 16107044943) (lf 5436219409) (lf 5436219409)) (lf 3557187619) (lf 136903762026697) (lf 3293443)) (node (lf 14563942553) (lf 106115557073053) (lf 123710025195735) (lf 3277139)) (node (lf 123705863938193) (lf 98531217821735768159698950) (lf 7449976939) (lf 105563317338136))) (node (node (node (lf 581639) (lf 116560715481146) (lf 581639) (lf 581639)) (lf 8707709976289488486540) (lf 6107603027) (lf 8523800679)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 1564823) (lf 14967087323) (lf 3227925)) (node (lf 88521223348365) (lf 11732696719070832476190) (lf 53332555735073) (lf 3285391)) (node (lf 225203073663139875) (lf 128106595147913) (lf 7584194637) (lf 12483526714))) (node (node (node (lf 110512261243017) (lf 131954281152576) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 120960776315028) (lf 68727732019293)) (node (node (lf 99516339658901) (lf 139654083887216) (lf 99516339658901) (lf 99516339658901)) (lf 12953395353) (lf 139103322218715) (lf 3326247)) (node (lf 4228112407) (lf 17114325151) (lf 1892515) (lf 12482723847)) (node (lf 99517145063587) (lf 1925327) (lf 62129856929895) (lf 102265856147496))) (node (node (node (lf 1187975) (lf 116561655005256) (lf 1187975) (lf 1187975)) (lf 11216124835161333678096) (lf 122060287959190) (lf 572024230805094462)) (node (lf 963857191877664902) (lf 104466222637210) (lf 8265136760400524181660) (lf 3211591)) (node (lf 35736342700049) (lf 1613893) (lf 15638257863) (lf 15033491552)) (node (lf 15503581351) (lf 15906611405) (lf 140203773485287) (lf 12886310976)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 101553901350691461298487312) (lf 1085498367650955440)) (node (node (lf 11879456909) (lf 16912449615) (lf 11879456909) (lf 11879456909)) (lf 11289668610479358230546) (lf 123709622395033) (lf 3211529)) (node (lf 50031738707987) (lf 139100905971885) (lf 140202833862815) (lf 3277149)) (node (lf 123708011454617) (lf 1035945575865442438) (lf 549499634927362090) (lf 13892780056))) (node (node (node (lf 1630343) (lf 131953878499386) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 102157552558725185994768402) (lf 16712016089)) (node (node (lf 3025491222364862709779) (lf 139652339056726) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1482905) (lf 1810525) (lf 3227927)) (node (lf 6936696433977169445004) (lf 140200686117051) (lf 53332488618016) (lf 3187075)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 139104396091627) (lf 1278031))) (node (node (node (lf 95118293082253) (lf 13422362691) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 52232641470487) (lf 68727664902236)) (node (lf 98966516727957) (lf 1116998272785121432) (lf 139103053766813) (lf 3178801)) (node (lf 10805829783) (lf 4362584112) (lf 884804) (lf 548871)) (node (lf 98967322140834) (lf 5436448837) (lf 62129856897071) (lf 11274936360))) (node (node (node (lf 1302663) (lf 131954818023496) (lf 1302663) (lf 1302663)) (lf 132503030849705) (lf 119311441764553) (lf 140203773386943)) (node (lf 18143619768329) (lf 106115557187757) (lf 1826911) (lf 3162443)) (node (lf 10625612834976808763408) (lf 4899512325) (lf 132506789404873) (lf 16107233392)) (node (lf 22542605918217) (lf 663631) (lf 8855513644349823500462) (lf 1695916)))) (node (node (node (node (lf 4630585349) (lf 136351522422836) (lf 4630585349) (lf 4630585349)) (lf 1053937981860438178) (lf 123709085556881) (lf 974899)) (node (node (lf 11879587985) (lf 117661971955796) (lf 11879587985) (lf 11879587985)) (lf 3557179412) (lf 9150593986187843141784) (lf 3162383)) (node (lf 120407194837147) (lf 35738356244527) (lf 140202699579551) (lf 3318163)) (node (lf 8265006124671624741008) (lf 43985364631620) (lf 1958123) (lf 126454038577176))) (node (node (node (lf 22541666230281) (lf 12885450816) (lf 22541666230281) (lf 22541666230281)) (lf 4228243499) (lf 46734814781461) (lf 8389615707)) (node (node (lf 46732801122323) (lf 138553498501216) (lf 46732801122323) (lf 46732801122323)) (lf 2040001) (lf 53332555767885) (lf 3244315)) (node (lf 8117414155484147122316) (lf 140200686117039) (lf 123709622460577) (lf 1277959)) (node (lf 29139809902627) (lf 876621) (lf 139104396091565) (lf 15033663584))) (node (node (node (lf 112161729937549) (lf 15033172035) (lf 112161729937549) (lf 112161729937549)) (lf 62125695688745) (lf 531476438915366934) (lf 16980345020)) (node (lf 17044108140563) (lf 549473243359494170) (lf 139103322218701) (lf 3326257)) (node (lf 12819095707) (lf 4362469408) (lf 7248314404) (lf 1695751)) (node (lf 56627600613411) (lf 7315497029) (lf 69826438291503) (lf 123156577386536))) (node (node (node (lf 1695919) (lf 14227767375) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 136904298930391) (lf 140203706269886)) (node (lf 17593863946248) (lf 103916399665309) (lf 69825498701911) (lf 3293515)) (node (lf 106113677910173) (lf 117111747322053) (lf 128108608430249) (lf 16912539772)) (node (lf 22542538801160) (lf 1712335) (lf 62129856946257) (lf 15436447846))))) (node (node (node (node (node (lf 548869) (lf 102266661453876) (lf 548869) (lf 548869)) (lf 15637749925) (lf 53331750395977) (lf 62129789829168)) (node (node (lf 5435957257) (lf 15034081376) (lf 5435957257) (lf 5435957257)) (lf 132503030800529) (lf 123709622493385) (lf 3227907)) (node (lf 10268876937) (lf 106115557138605) (lf 105784551419033653416149022) (lf 3293521)) (node (lf 106113677893785) (lf 56630687899719) (lf 1080992019110232232) (lf 11543969816))) (node (node (node (lf 73735) (lf 109963645616186) (lf 73735) (lf 73735)) (lf 130304812884109) (lf 132506252353681) (lf 8523817079)) (node (node (lf 1812111379) (lf 138552693194836) (lf 1812111379) (lf 1812111379)) (lf 12685058197) (lf 8255168603) (lf 3326223)) (node (lf 88521223397517) (lf 69823216705583) (lf 53332690051153) (lf 3309933)) (node (lf 3422855203) (lf 110514274869385) (lf 68727060930667) (lf 11275567144))) (node (node (node (lf 79791760605864921497911300) (lf 117660629778496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 50583239688212) (lf 8255266875)) (node (node (lf 10182836929063844724740) (lf 139653412798566) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12953493657) (lf 12839492374438441861196) (lf 3211559)) (node (lf 4228128799) (lf 140200551866543) (lf 1013431976446263456) (lf 1409159)) (node (lf 2751766533) (lf 1794253) (lf 1135037413930401964) (lf 17046929534))) (node (node (node (lf 385031) (lf 17046683715) (lf 385031) (lf 385031)) (lf 62126769446929) (lf 122609976533143) (lf 69826975227967)) (node (lf 10671562903) (lf 105015911211163) (lf 139103053717661) (lf 3350935)) (node (lf 35736342749209) (lf 565315) (lf 64878098825254) (lf 14362001415)) (node (lf 15503532199) (lf 14832738501) (lf 140203907735783) (lf 139649252048936)))) (node (node (node (node (lf 548883) (lf 12080242740) (lf 548883) (lf 548883)) (lf 1342130966965370923) (lf 62128917192721) (lf 1085498367919587504)) (node (node (lf 2951695242168969035784) (lf 16107823216) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3557187603) (lf 119311307448473) (lf 3326211)) (node (lf 14563877001) (lf 139101174472877) (lf 140202833862875) (lf 3178845)) (node (lf 123708011454621) (lf 127008023060679) (lf 7315742763) (lf 10201096216))) (node (node (node (lf 1122439) (lf 117660227125306) (lf 1122439) (lf 1122439)) (lf 8707709974640019669132) (lf 5704933395) (lf 8523800663)) (node (node (lf 3422740499) (lf 131955757547606) (lf 3422740499) (lf 3422740499)) (lf 12752044182) (lf 14832853147) (lf 3277077)) (node (lf 103914654638229) (lf 12953575611) (lf 53332622934096) (lf 3309935)) (node (lf 11208532131) (lf 119311039013061) (lf 68727060930637) (lf 12886179904))) (node (node (node (lf 756688309946753158) (lf 136352327729216) (lf 756688309946753158) (lf 756688309946753158)) (lf 16040452267) (lf 118761551593620) (lf 68727664902236)) (node (node (lf 117108525703317) (lf 138555109113976) (lf 117108525703317) (lf 117108525703317)) (lf 16711688361) (lf 123709890977949) (lf 3244331)) (node (lf 6375596055) (lf 9371810785588751483038) (lf 1925283) (lf 12483354682)) (node (lf 99517413499043) (lf 1925339) (lf 69826572574827) (lf 105564391079976))) (node (node (node (lf 1302673) (lf 117661166649416) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 118761685827734) (lf 572024230804963390)) (node (lf 1253401) (lf 855787295844155546) (lf 9298167940976811344028) (lf 3227975)) (node (lf 53328528744465) (lf 46734412161093) (lf 16040911015) (lf 15435874311)) (node (lf 8486285992611741450374) (lf 14832738445) (lf 140203773485231) (lf 1409091)))) (node (node (node (node (lf 1327238) (lf 123157382692916) (lf 1327238) (lf 1327238)) (lf 102815948431523) (lf 123709085556937) (lf 1085497268139327664)) (node (node (lf 10805715081) (lf 16913129596) (lf 10805715081) (lf 10805715081)) (lf 1482805) (lf 136903761928345) (lf 3227913)) (node (lf 1270046982769172498) (lf 139100905971869) (lf 140202699612375) (lf 3211615)) (node (lf 123708011454609) (lf 1646665) (lf 16040960235) (lf 116558433779736))) (node (node (node (lf 1122313) (lf 136351925076026) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 1744981) (lf 16712007896)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (lf 2039989) (lf 53332555817045) (lf 3277079)) (node (lf 8117288054694580748428) (lf 12953575599) (lf 123710025212113) (lf 3219847)) (node (lf 1368227) (lf 8560262142083443769480) (lf 132507057873069) (lf 1695900))) (node (node (node (lf 112710479126669) (lf 1695811) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715651750) (lf 47834326425623) (lf 8389492828)) (node (lf 116560313385109) (lf 1531963) (lf 123709890928845) (lf 3244337)) (node (lf 12819112095) (lf 4362584096) (lf 884772) (lf 1105987)) (node (lf 98967590576290) (lf 6241787981) (lf 69826572574767) (lf 13892911144))) (node (node (node (lf 1433735) (lf 136352864600136) (lf 1433735) (lf 1433735)) (lf 132504104607919) (lf 136903762043093) (lf 17114710238)) (node (lf 18143619751945) (lf 106115557187741) (lf 53332690034775) (lf 3195211)) (node (lf 10625756950164884619280) (lf 5704884293) (lf 132506789404841) (lf 16643981319)) (node (lf 26940786663433) (lf 647239) (lf 9372026984762365821102) (lf 14228488276)))) (node (node (node (node (lf 2483200005) (lf 138550545711156) (lf 2483200005) (lf 2483200005)) (lf 1053944579064422562) (lf 132505178579089) (lf 1007699)) (node (node (lf 14027071633) (lf 123159530176596) (lf 14027071633) (lf 14027071633)) (lf 29140413874196) (lf 1794139) (lf 3211535)) (node (lf 120409073885339) (lf 35738356244511) (lf 8265145767599913156766) (lf 3342687)) (node (lf 8265006124671490523280) (lf 40136872591368) (lf 16040943787) (lf 131951596797976))) (node (node (node (lf 40133852274697) (lf 109964048269376) (lf 40133852274697) (lf 40133852274697)) (lf 7449468971) (lf 51132995510293) (lf 8389615675)) (node (node (lf 29138736029701) (lf 139653010145376) (lf 29138736029701) (lf 29138736029701)) (lf 1384601) (lf 68725987057749) (lf 3178785)) (node (lf 8117414157133615890572) (lf 140200686117023) (lf 1013431976714764496) (lf 1278087)) (node (lf 2751766563) (lf 876611) (lf 132507057627309) (lf 15436316774))) (node (node (node (lf 139271) (lf 15435874371) (lf 139271) (lf 139271)) (lf 62126769446959) (lf 531472590289027094) (lf 139104060407996)) (node (lf 47830433718291) (lf 549473243359428634) (lf 123709890863261) (lf 3195187)) (node (lf 14966579355) (lf 12953575613) (lf 7248314404) (lf 1105999)) (node (lf 56628003282983) (lf 7315628109) (lf 110620845065368920025317422) (lf 126455112319016))) (node (node (node (lf 927837191354318982) (lf 14228774996) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766673) (lf 123709622509721) (lf 140203706269886)) (node (lf 17593863929864) (lf 139100906021045) (lf 53332690001951) (lf 3342667)) (node (lf 123705863954589) (lf 13691846853) (lf 136905372803273) (lf 17046683655)) (node (lf 26391030841352) (lf 1695943) (lf 62129856946225) (lf 16107536496))))))
set_option maxRecDepth 524288 in
private def p2287719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5d455ec69d0e6a1afa55dc301122608aa46fc8df02692ae613f8271061a01fc199811b05de086c48f4ab78886187c5524ab58bda19e2559c4051563172c3044aaf94aa226a556c5d30ac92aae53f891e95530f141e584f0954f030c5274aa58b56193a4c2c11b130927964f2806a8d471cb43514aa388b2159a550c4b5016e04cc50e84430376187c484c90904612a7e140830d06c92a7652a883a930b261400b4a9b895e0bb254cc3c5079613aa54bc831107613f4417490f884a243a54ac5bf0c252a4e48f87ac952315d42f38614951f07142ab4a8d8bca16dc3094a8b8bd619f2544c33f00fe09c41b24a87806e0eda542c42b08812a0e4118a81860229fe10d82ea94fb16ac32b4a7b82560bc253cc553053510f621e855a94ef100c1ff857094eb1dc400b4a7386e62972538c6150c2e0fb42cb83d093f3189c4fc433981b6117219bc339066e01fa537c32f0f9929b601980350ae129ae19a82f705da0d9408d827694d314442344a67923e1e9a532c847139f11fc4e74a638cf629861a5834d00fd273e28889ce91d70f244754a5f88060ff430a4a5d8ca6187c2204a5b8856117a52cc031002d13ce205860a89df13cc1e384ee94af187414e4a558c72194a529c031006a11c2528c74f00fd293e4d8829c949b0d1433d4a4b81b6292627a846c948f167c10e4a458396085c11444f7886213dc22d4a438c7219ba520c055030a04fa340c7350d02004a375c7330dd51a5e3998696947f139c22846ff8dfe0f0a51ec2fb055128ee2bf84930c6d28e60ec82ae946f07141004a3588ea25d2519c907107528c626d8487089528be20683a0945b167c30843ab88da0eac2384a2b86360aba514c0c301fd289e06d80f8944b12fc2214a238c3e110a510c3730aa9287e20583a2943b0a7c50dc6230885286627a8470942f046c1744a15870e159a470c27f04e201fa134c26911c201aa34fc69f00d5284e1c385629423057c0914a0f8af218da506c05b045d282e03587010e6a1a72504c5c113e5281e2158442940b102c29a46f98df20f0a501c0e908dd28060b880f893ff098c1ae49fd86e6111a4fdc04301fd27e631488c693ef030c22246fb8e2a1a2e1e1868b0df527d60ec856693e7016c11849f1808603ea4f7c4d108a127b606182a293d70cbc17649e987da166c1e84683811607ec100824100d61a7434186bf0e0205dc021841093cf01ac19689e58d461cb437149e38b5619424f0c09d00fd277e00980c90d021cd435449dd8a1a11a24edc50f0ced27660b2835684eb09d403f49d78a9a005a13bc28904ee01fa4eac5b513a1274e212807e93a316ec1e849cf81d211b24e6c38f08d1092604e824900fd1bd634186f50785272e2e984fd0ce1272639b8684938f099c207860a833f18e43284199833201bc0cf41f583ea068c0f049c582be12c429049c3885611724e0c39f010e0e724dfc0c30ce70a7431184448ce319cc30c8670937b191416d49bb8c3a188433749b9838a20724dbc5eb04ea18524dac1870312212247ec8fd055126ce10b82ea9363188432949af934a01fc4d6c11b06860bb24d2c213134926ae2e986049353168c33049a78dee0f0a4d2c34105d5268e2d186589343145433d42a185160a824cfc5110cf5267608d82f09337085c1784999819e25d2199c3310665265e27e866e932b244c175497185da0bc40ab8970932709bc03f499189ce263e182865c931b0d1c175498b819e04424c4c57f0c6d261e270865c930b085c177498389c2260618b865c86b30c6c1ac497f89ce25f6188865c92f7108424a854891eb1f1447a87a8867f0cf419f807e92f3085c1154977860a0bb24bac4e7089925ce2a783d092e3093403f49538b7a254a4b7c31512db073c15446638b7a198a4b5c3e907ce19624b4c5eb00fd259e2f3867892cb16f432c49638d6e1bc639686f092c30e3c237495f8c7e194a4aec33b0cf10cce199807e92b700cc00b4959848e055c03f40d9886e03624abc42b088925562de865a92a70c3c32d46bb8e6e1aea4a8c775002d253e3bc8016929b12d4226494b929609e413e884c92971fb414287fe92931d2c00b49478e8e005a4a2c497091e22924a1c76510fe01fa4a0c753002d24fe3a78016927b0b1c16487ce9277005c0d982a89273057c090493787ce0dfa2eac5d50b9a24d603583c30d3e1cdc37b493386da113a498c4db089923d632d865d0b7223d2497c4e70cb924b627a867a92571364226492982260b72493c11f0965249627e85309247139c33049218b46196a48fc4df099e0f4248ec33b0cf5246e03580470d3a1cd4349491981a60aa248bc2fd055124561148913842e005a488c05504611a9e379869180d61a44353490f80aa028a486c28106c9242e0c1819700fd24262d18654920f0a2c482c1c50535240e145829c843f08c411681b1043d24060b8835691ff109c2a248fd839e005a47dc1b30aa123e6009806b0d0a1cdc34f468980261a1e344868691ef0a2c14d48f589a2138c1e848f3816e0aa2478c37711df004c1e186870e661be2476c4d90cb123ae1e784f091d318fc32848e7884e0a1c30a468f80261a4434748e58112238e035826b11c31a7439a86d491bf0c04173822c87030e041f848dd831a05fc03f48db861a063c1b248d98bd619e246bc3730881235626a84e907a1) (ReplayFast.packedGroup 6 0x13a214c3fd085103b601880ec83df00cc0f745f5880617d2290c4010a4117ce20185f28bef100c2fb45238802148a28fc4010a3d17e620185f8938b093c523490988022712475c40107fa23aa32ac67d1566151204ac0950caa24245324a678a22150a532c7ad1206030c512c2bb0f05242604a82f512111a8e351806a9393004c4e486b293cb12fc32949b59586182232ac0950caa100c20089b510560ba444d833b0cfd26d604a830d12130cbc1b24655812a0c3414b8437025619544848364935f0a3c14681c30d1125664f2832a922b030c4814909861a2ae419b46858d0a004a475c541110d195615d809489e308641154157897e195204ac7af012a055c3a9884309e21e340618ac7013a2a8237bc09d12b113c60ab8095013a1d4c42189b51542208a04ac7af012a208c14588db1092299448440958ea623ac3d78095104618fc09584f10ded2426572878c8def208c174885289e31d4c4218a9d14c10ba63138aab14a902560ab824706361d4c421812b068a0d0c180885300fe189c04a80a1027e02dc52184f50a8a212425f8a891449055e278878d01862b1c3d782e90ea6210c1808157097e21240c689ae82af13c43c687af02ae0c043a98ad703762aec37b891482af13c43c680c3158e0ba40ab84f10f1a1ebc3a98843068a0d04180885300fe237431c8093109212fc56b81bb12110ba6278878d01861d4c421812b086e0a5c3d78ac1158e0c045408a7b14ce016c11183d1023e0ba253dcabb0dee29ea560c4f10f1a030c3a98843025610dc14b8ac1158f240c4114ac186820d0c180807f157301545334aaf8a1e19ea4dac8db136a1eba278c4f11046236c4248a6594ca257c555c28b053a10ec5544a658c4e18ac5328852955318fc552c28b0c492a7618d882300aa0a2c14e80b7125204da46dc4bf12bd13c627887af0ea6210c1808185135d13c63d7875311d61d4c421812b06820d0c03f805511b62b442784a8983762872541c511084211ec29f4a2590861d4c4ca884d108220f43a884bf144a187c32785a30b4e16bc1178acb04261f3c13d807e8def0c0437b4a7b8602299e06b813e932b0a0c139807e923f0a74487c43b0c49242e05e88f891d70c044ca48db86020154560472d8366005a37bc22505d51b66024890e8d7b0db422046878232004c34386bc8d870f0c2ef86f70e6e1ca2278c30102760b9c11443638db21cb4361412b82560d8c3f644eb89ea11a21b1c4b505762a9c3c3412b896a04ac275890b11b60d8c325843709de2aa446d827f05760bd425a828104f2247c54d84f107a623ac4d08a890f8d23ae3258437155223ac27784b50e7a1ec43da87c114ce1e0c0618ae315312946256867a9437286c14e49e987da0fbc11648db896a236c485c95f0f59236e46d864b086e2aa427782f5153613c41f683ef045a084c4d0890b06c926860188033055d236e25a833b065e257c54e44eb8f5e04ae275812b154a12d446d828104f209fc48f89a108060aec33c8aae88d703a423549a1896a236c13f891f061a2684555874e93430c3425a88db050209e4138827f123e0aec53d80c313d201fc55c89a11505247e19d8acd123d237e4158a5091b7237c46d4aaf87e61d7442b888f11361e543eb80c3153216bc5714a83896a20943a6882910761f34549858b153216bc5654a7b95561e2a4f4caab1069237e25a895f11bd247e557833691bf0cbc18684cf096a20ac3a7833700aa0aec3c580c3143a06ec11889e9045104ae2758843123e04ac5408ac6825704ac12384b511be0a0c4268a7b042a208a53dc345130a214a46fc753108612d403f834315b104ae2758843123e237c095884d1506085631f89e28257237c27584b515ce04aa0b1c5e50cf104ae421891f0b6e1d4c53d88230516240c14d80c303761e34118822b0312015409582150b3e01fc07381630a6e184a46fc4eb096a237c573c30115b12b8615f87ce91bf210c3a984cf096a237c2d189e91532214c1a28a6110460154145822903760a6a54cc6390ca9237e42184b514f62b62275c8df09d612d454c80310066257c573874e953312d4570827f0c9610dc54c830d135d2ba60e2878495cf0cbc15744eb91be12d42758ae185762b82572c0c305392b865538ae095c7169c5654ae192be1e2a56fc5e70ae12b761f183ed0c252b6e0dd8ad781862872275c64b086e0c341978a9b052e0ae418684eb07de0fb411689f30362075246fc8df158f208c552c4b512bd2a8618089ae91bf1d4c56b885311be12d44c2c6391549237e25a8ad906022b6c42986390c9621343a98437153212d432785a3158e20fc4c283010c4e18e4325843715322a8446f8a9b09d60f241f183ef14e2184c1168575049e17e2563c301109a1d4c325843715322b1c4c2c28304e601fc1a18984958f12d456d88530c72189c32785a30602192c4268753086e2a6455088df153613ac56389f291bf0c0418d8341068619b403f85cb00aa184c04f88de95b71d4c25a8ad715b3257c4114ad786020d144ca4ad58b2e19e2569c22915a3168c567c1bb0aad2b3652a87809597287422181c3037a10bc21688ee95931414281893495130cd417a89a1151129ee48f821b14f608b2563c1bb143a0dcc21e844094f70c0453d4ac589ea2b0e2e5867e957b2af40354ac1802e085c1164abf80d6)) (q (ReplayFast.packedGroup 6 0x7fc0d18bed0d09302e38084110c16168c5a886609813131c38a8bd90d451a0e5b582630c3618a4221844517ce27fc3418354980f131c38a86a30ba21a2a341c263063a1a74035870f0e5e131c1e085e30c0e18242a98682980b098c1ad4bfd97fa1a7435187010e36104c285853298070974304860b0486154c0fd4c018dfe1a3c5ffc2910c492ff612d8bfb863a0d6a5fcc3f507f214ca5fac171171e2f7434e869f0d461a34380871b0d6e2fdc5f38bf50c8e1bf25fbc42b085e03925facb8f17ba2f9c20985330a162fce31280df05221a225f8c2430c112fbe01c802304012fb6149862497d72f9c37e4be9881212f42974be788860f6c2224be58d161c542634be397a61a74351870f0e36141c215895708860f6c2634be18c4e00f407f808b0112018c5ee8b6b03fe182410085d303462f843118293088a078c01186850d8d2f860d18bdd0c8a2ecc36381e297bf2f4c2834bdd86d60d9c2224bcf96d61a7c3228627179d2f6e0b3831f06ad2f6612d831d06a92e263228bc7171203e25ebc26102da0d6a5eac167029e03e25e9c42d0942110a5d8c29317612f4627e80e4979f2e3c5da4bbf82de2efa5e6c42d096e13e42554bcb862219825e4c42b085e27264e480e4971319140a78b88978f051c0a4866e978b2af40bc4bc387f60fe43354bc186d618925dfc03d04ca103c0474bbb85222eea5dec6450a022e225ddc1bf087a1892598c60b0c0e10245984bb98c8a0c9c2eb866c976b2ed4311829105262ede22283790d092ed65d98ba197222e842ad4bb3837e071c3428bb1885e18925d7cb910abe2e861bb86fc96f32de45d087e4975b1f5c1e84bab8f96197418a87c897530c843374ba786422cf25d2c1c90ab52e8e1b9844497431e9c32e83190f912de65bc88a70f4620e44678915173f0adc40f4b9d8626200a5cdc80306261f125ccc1cf14f52e5e48a881e972b0c644004b938ba618b433546018a6618043384b918b4a155a5c7c42d096e110a5c6c6090a5619c25c5c5cf0b4a181a5c4c3290cdd2e1e18a8800970b18bc4584b838a9a253a5bccb79170125964b287f697031fdc32e83190f712dfe1318b7d82e20d725bccb7916b52dee091813696f32dbc59a4b7783b22dd606d82ae96e70af43f64b7190860f425b7c1c513d92db62d18a8e96d700a401380fa96d307141514b67863219725b2c3190cc12d065a0846e9497292c07c4b6386321eb25b0c323064a1a325afc4130dea1c0257bcaf70cba0c2c3f64b5d862e1eb25adc65d16a62d3a5acc6450642265a5abc3190fd12d5640883d096a719745a8c315062e1ea25a7c7e906321eaa5a6c3730745161e2b08586969705c43de4b4984c62d1e0b8835a968b102c3044b439352155a5a0c0eb0a4211a259fc645132d2cf63228b2e966f0db42ad4b358f162cdc59a4b3b896e12f437f4b3986420d52485c1bd0386242a59bcae911ed2cd63c48af70f0d2cce18a87869663173c37e49978c5e265a597c62d0ba619b2596c68d0dde0e2a595c57f16212ca60e28b2786e6156a592c1c5053d2c8e1878662964313e42808934963f00f40b780fe963b010c1004b1b807207f24e8c7f513a21ffa58cc42f088512a62548118962f15cc58ac47d0c6d2c4e2bc8b11890218da587c54d14f52c36035872f0bbd2c2e3468b09960a1a22583ca490cdd2c160d08a7a96071e74580c54d14e12bfe204893495fb004c368820c95f7048c09d4af98a9a1c32494c9290271292e525853095ef0c5432e4af58ae618da579c7d50fa223e2578c4270a912bbe12f85a712692bb6213861692230c044884aeb8c72290c1ab83550ca60524250850701121a4438f4ae78e161c7447c4ae3868a0bca56cc28d051e1a22568c3ed07d21142566c34505d509c617a827104fe285a565c4f909fa1a2c3508624958716ac3f04a178666285c03f4ac1838a1e9a55dc217134d2ae610982170dce01fa559c6890b621be254ec22d0b6e0f42549c21712811a0e0a3868291eb1edc47a4a898eda005a53dc77d002d29c639d8016934f1d9400b475b8ed2005a39fc73f002d1cde3c080168e6b1d0c00b47338eb6005a391c76107a11c763af80168e23009400b470d806a005a385c757002d0e561ff839487230ffc1c8439387fe0e4a373c761002d0e361fb838c87170fdc1c5438987ee0e221c6c36907190e2e1b4838a87130da41c446e58dce1b9236ec6e70db91b4e37386d28d9b1b9c36646c58dce1b1235cc6e70d711ac637386b08d331b9c34c43c38e3a0f0a035c71d00d5004e38e80128e0f1c7438344358e6610d2364c7330d911ad639986b48d5b1ccc35646ef8e661bba14ac73705291bf639b89a68d0b1cdc34246df8e6e1c8a355c7370e211a9639b86aa8d3b1cd434e44358e1610d2350c70d08690f0e37e83c2852b1b7c14a406b8d4a01aa34ec69d00d51a36350806a80271a34009468387ea1a0a52fca5f14e11b0e1fd86c29237009c48d4a6590562a4a0fac02703e9078e01581e283c300ac0f040e38052038a21ac36b086917861fd85e088270fd420945df87f6177a2f1c3fb0bc5142e1fc850a8a0f0fe4283450987f214221bdc36706f5011e0138046808b009c022438d805a0e321c5c02d07150e26016838888230fd4208441587ea1052072c02901c9291e1a2867e8493100c124404f805e) (ReplayFast.packedGroup 6 0x10942a2842110f2010c10081ff03461a245ec835d0bc705b4346442589ea144445989c301b603cc07881ff184e0d6a0a5cc4901f905063d180c1017617ec3be8897112a21943bd862b0c5222cc46285e7022a22f40b8814104c2096c34e868d0e021a240df8c610ab50506185835a816b2de40d488a700a21e8c41c8c23016a05045ea831f02ce316c62e89fb01f203fc12c88d310f203840a581f903ee109445989fb0ab60ddc2f18533117a2c2c28885448bc721e42fd840508262a4438288c50dde10a61c48566884b1df444b8629118a2a442128c5f00fd02d65bc81a9114e01443d18839112a1dec05a84290c8a0c84337866d09ea178c12d824317f607fc45e80430a8a108443c45e38c8a0c843378c230d462f8c35b8a0116b22ec4072442996f206a445387a300a21dec44a88390bf602d421488bd11a6308c58585450a2222cc4ab837917b2178a585c405084221e4341c0431699195628a850f00fe015457d45e3912a21943bd86910d1a1a7c6218bb3164e21e4210854509ea1444459842b17e6270a214cc2302e228044fd80ff00722fd412d8bfa816b1df444b861b0c4e18ac3148be711a622cc46285e7016a27ec0b888bd022b144447f8a610cf902d646985e71166308c2fd88950ef619dc28888bd02e22e3c5fe40518f4620e448a881f0f8a2e743d1883911961f14341889510ca1dec05a80b70176030409c813f00a204544018055085222f42f188d317720c845eb8c4e8bc71e8c06080bb04c61df444b889510ca1dec2f1807f0466313c01e816d03fe03f40ec80db18a1178e28a815d0ca910a606080bb04c62efc5fd8c4e822b18ac459862711a6014446587c51006016c02a8115117a14442a2854308f610a208ac2630d062254432877b177e2fec58540b58f4620e44658683112a1dec61180b50c4e19145dc832116fe315205ac7a31072232c44a88650ef6178c5bf8263016a04545d7c039038e080208ac2630d0604544f88b1d06e606fc5e48444822b308c1318683022a2e445d781fa822b098c0df8bb5077610b42228c030aa6181c60c811503fd2ed661f8c06816b2dfc61186830d22310c5da8bef085a071c05a4c438c3e191c3248be70dfd2fbe61186830d3e1a345bf8bb51766310a2f1c8d31846098c341889510ca1dec30c861b0c5611144598bef18ca22f428885450a86101423d86090c1621e42c680430bc607fa632c629118a05c45008c0501b60c6c15781eb14f5318e10081a303fd31861bb8373087e302262fc77d112e187430c86270c520b8c46988c5041629842f581ed04ad31763138b8898b70c7c0b3835a98b3164c1064c5784c2096c6274c5597c619ba629cb7d0f4531465158bd697f705c45fd4c4f8d221a3434481bf1776156c323864906ee1bfa61ec1e303fd2ece0df8c3d1765313602d83f098970a2c59245d18ba2181a624cb7703fd2ed6346869f176a311e05d80c117761a22622c0bb01ba03e25d7cbaf188710b405a41158c920eec021803d08221c1438086890d3a0a4c08a831d047e0b8a620ca3903fd30fe2d685a50aa61bfc347842f0176111205ac64907820eec1318b1d03f6080401c803d0bc6182420887050e021a7418e81db06b6305c34480f50526045405a45e3848601ac346872f0bc618a40ee8625187b0a4c3444c198c0e182c1218a0b941610425f8c54f14f52ebe5d785ad0dfa1c0c34f841117e12ebe3038baf04861a7a603c6070c162fb46038b19183130ee44b83d0835306a45c04c398642307259ac87f07a106a60d48b34986f0c643c14c0b95d20a6a0d4cb79035219745ae8beb96de201a5f0c41b0a892f3e2de85c115ef223c1e841a983522d4c57b865896b718ac4e14af7922a206c2de87e8835306a457b80c316b52bde313864517862ee45f08b6b17121a7c348871f15ee2f3c5f5831b064230ec32f85a31872302c12c836495ef189c3228bc317122dac5dc8be10d221c7c34f8bcf17d60c8457b4beb97ba2f0c337866d17a6141c2e7842b17d5302e5b586910e12182c5f68411178a27ea5e7c62717722e243228bc317c22f745e741a98352030c6058b53104230dc32e4c0b98161eac32e831116fe2022605c65d16fe302a0d4c1a90cba245461e8821186f196448a8c3710120c3c3f44c3d96fe30ee61c830f122a1fa261cc915101130de2d18263122a182c40b84050a8a143c619c7e90b8216e45aa430b863619e20d4c65d06160c5461a8c330fda308c0d44c33862e14946198c0a986b098c3f64c3396960d72618cb6d0cc130be56c86f8985b06fc2ab4c2b82d230a60a680f8984f0c6c51c4c25834224fa611c03d02da03fa598c60b1662103c34f4c2185160b7260fc1cf13e60f4260ec26306a92f965f38be4983707ec00d81fe98331a14344869f0ba21be260bc20101ee0d6a60ac04303f9304e25b853098230c844804c0f8052009c07e4c0d83760aa2605c30b062e1eba27dc4fb0a61302620985348353098c34181a917ef0fd41fd86088d070c7c0b38c048353098c5ee868307762f9c311861f085610bc0d4835497db0f5c1ea844683532dac18e869f0d461aec35b811901ca0b8407d80390d0a06940d481fa8d071a0c5b58bed17b2098c5b5869d0d46302c35b8bf713e12fb61318bdd08861114604864906aa098c5f7831d0d3a1a7c6058043163a))) (q (q (ReplayFast.packedGroup 6 0x1972644c263163924de49b844c990f25ac1bf4c85878e0dfa641cc030ced320602183a298ff05ac1ab425388ee11a2128c25104a619e263ec6ed071131de1258c7698f7072414f4c79936629ea63bc1b5043909d6143827498eb18dc2b9857f072531c623e8a6898a3070c6284c6f87121bbc37c4c6d838a156a353c5650ac6077c3534c6b8b4a23ba353c6a70711319e0d1856498bf033c2264c5b86fe1122629c431086623ba623c0e101be23e254ac283083e2a52612c0d11479305e1a281628bdf17bc33c4c038b96158a5f5c62f09fa19aa555c42109261522533c4bb0ca5298e23e8a6692d31eac18687e88bab182c303840f081217520f9c62d0c0e07cc2b2490d901a15e440c48f1839e2542369c5cb0c19163e18d867c828322146014115822a20b43c58beb056204540a086d30f59050608a874d105a2c2c3c5858f0c3e0504326844314ba008441488250c7a18ec1ee86ff017630920a0c1151616163c31c883b0f1620b44118829104a1d3432b84bf1062317c41a81410fd5163e08a87ad0b1e1b4e18987ea8b1f04542c787ea8cab10bc222458f822a2c2c416878b0ca612fc41884c3097619444118829104a1d342d482e9107605044f1883485d32ff4633423d80aa04fa0bccc2d11e1050608a87ad127e20ac3a7814111fe298a0a0c82b0e9e144428a865501da0d2c0f482ae822b2c2c31f811502821cec3cb878f0e721e4c3ca87890516240c14d895f0ca202f406281bd097e12ec2618aab0d121e6c174862b0c521be43d287990f3a169c62d879e82830454585863f02f205043b1885910fa204c14586d3114608f432887f70b1e0c343dc46d390fa21643b1863f047a169c3284141961604540bc863f122a194c3d584bf102e085440d87e9061a20443a5890d06762084313814082f305e43b1885910fa314c40941798c7e245432986510e92202c40788090976130c5fe8bd917b616a449a4115961605e41588114828705140a78530822b1e5c3c6863f0ca6130c25d84bf0ca208543cf85a917b21e4c3c786ff0da6045418f8bef06ae0a44106814305bd04563c9878f0dfa1c5c3cd8bd90e7224d4040826106ba0d54041831b064207fc3d2850903b21e5439d82af01b62d6c3cc811501d625a25f7c31f17de0d5a0bcc2b102f1163e31f858f05b61fdc18d890c8ecb128c3124435886a18920bcc1791616085442288a317b62ff45ec863f0ca2194c14b876310fa01ac368868d0d5a0f7c42c863f0b5224d425c84a3094a227c3b28bff041a305c17082930196008400f855a982f083416f82e105261a2401c8c71175d1d963b2887f0c4e18ac31488a9113a316c4504179856205e2603c243047607ea5f7c14305b91a0e11d86c28ba309742e84179961618fc0bc865284e7179433b41799616130c25d84bf18d618fc1398683108220f43a888530c4e16a437c8c4702f11a0e26184bb0c7e2ff45ec8bdb18de301c34183130f8e31cc2c68bee8d0718fc60385a90d05301e1fd8bef11311a0e5ed8bd917fa130c25d84bf0c7e31cc5bc8c07016e10ec313832102720d5c08980f118da1d5460b4273961612fc63585ab04e621343d788490fda0c4c63a868284e7130c25d8bfd17b22f6c637827306261ed42d48c7298df130c25d85a9169909ce5fe8bd917b631bc26184bb0b5616a41398c75816e10fc6064c738e7a1ec449a4c0d981a156a636c9350dfe009c015800b181e1b4c0ff820d06a60b7a139cb79111a1ed42d18c5704e5316e2f3811484e71d7c1f98bdd16d61c740d08c5b10d210842a28c6d0a1e19541398c1e98e30d4c07f4c6f898612ec25f88850b52300a635c8e916151a0e3a9884318d631b420284210d0620fa636c545151a09cc32a4c6b8c6631ac2a28543080a108424d883f008627c41d080db070a11c2635c50f0a2a2dc402d8afa98d30a0404a4c6798c2319649a8167064a0d5a630c25b06460d52612cc250d1d317e131860717fa194432b835d06aa18ec31e84c302ce3176122893498b70dcc4f889fb088a05145e44c5786f2071c2ad4c55897e295211ec28b0c7e240c14d895f0ca202e405f81bd07be004c34486d10df2129417082dd047a0832629c845189f0a2c5ec8bdb17fa240c14d869f017202fc6274c518d3e313e0de86849893039407e4c438642290a613c5a90ca11b1636d826c82f31be43138179007a03fc0448c630d893066216844098031c0c20946c5975e2ec434441798dfa1c5c37f86c518ba189c5bc8179064e03e407f866f0072141c21580df1801305e49a8aeb06d2117a603c77f10ce24d2601c76b10ba24d25fec26117f705b41ae4bf58f820c4c3ff4bf38f7a0c4c3fd4bef8c4e0c8433646fb8b9e19b2184c6fb09890c1e18483070f512efe2618bb58b5e193a5d9c3f507f214ba5d5c36b06ce11025cec1f703592e5e1fa83fb0c092b3e56782a896f32dac5ee8934969b1fcc3a287ef12692c2e02887cd0fb21e143f28915175510961908356835306e411440b584ce0d72028c1a91072014405a414186360cdc33784f511fd02d645387a3172e0ac4428405196f206a43d188a71072014405a8bdb0f461f1406080bb122a207c44a88650ef6050446986270642200c1898c57016e1e8c6068c1682831e8c06080bb112a21943bd814118ae1e8c06080bb112a21943bd8c53117a) (ReplayFast.packedGroup 6 0x36960668a70979f16e45e74da38fea0f426d0c82b07a1367e44983d0872b00d41ca4393806a0e4a41bc0b1106d36761aa835d063a366e0b9868c9b33098c0fd4d978c9218926cac5b90cb52e961ba8ba49b27226c1e84d91884e151c29f809d14bd363e18c85b90cbd36365c188c298df13f427c8c6e89d713ac2994985930a1f9426884e30a962eb26c5c0311b1300d42374d578382355a1c8c0350721361e1828660999f13a432f4b4184a6333c5a04d8586fe11426c1c40d02e614d26c0cc27126535fe1b8837511dd35f627e89970c3e116a6bdc16108e135e631c866a9aef0d1433c4d7586fe27ba49bc937089d35ce31683231ae317743364d6f8c722cba0e6c1cd128d35b617f82ec9ad71b7437f433d867a23626b4c5ab0aad15761ea855c9acf18b455648f982e60d4c16d81a5046a23e26b2c17113f5056e0ad80ec807702fc01d80fe925711cc4954d638f6e0f424f0c3870c5e158a0a9c15313c1275644989d49ac315f41c785708e471c8c00b4d5f8806100433b44f18b6e13c26aeca230c9d356e18989189ab3071414780b9053d309e31d8c269aaf154c61f842d088935562d185549aa7330c2244d51816e33aa6a7c0e908f211ba6a6c5e512b9352e3408d498dd20dea6a3c38f0906280a6a2c08513cd350e26c8d41966e112269fc2390a6a14c404681510d1934f6364868c9a7708ec11b85649a7307141354d3783821a2269ac4e90b761982699c5e71a4934b60c58d2c9a6320ac46a4d2f8c3e1172696c17d00fd34ae23a84689a53108430a49d39522348c4e94d27810a021c3054d258a2219da691c5e70cee058433c4d21810e020c299411d823a12ca68fc27d0c1d34760d1829a9a3711dc2264d198d161c6c2854d1783820a6a577c2670b5e2bba68ac16f01f9344e25a8cea99b3336414e4d1189d6290a687c5ab0aa934360b883b7897e14c2027c49308420edc027809701322aac2a384ad14bd33fe2d481bf11dd33ce05d80c10d0924c6069893099b70c6c1aa4cbd8972195a657c5ab194312fc32b4c8f897218f43294c838b5e195a499c6530ca20f7c25c86f88e9f14a4521457984c232ba1acc4f5190502c66508c8f057a208c161878b01620d6441a40b18af220e415e88230e9e20ec679882d05861e2c05885730c6e12244188171197a10140cf85a30c2e09641ae40b199e620b4161878b1a06209c02182bd10461d3c41d88330c5a24cc418817119b611dc4178387197a03f4058856699b724cc2bc88390e9e071466d82a299930a3414d493399e620b40e287ad09120a8c05b89308e9f33fc16087cd19e620b4161878b0e9e20d46818d0d0ae618d41c98933105e11a42888cc8926720d46868573106633cc41682c30f16340c4138043038a0e1c15180b712660e7a686ccf3105a0b0c3c586370912332666488309a1305c4680c31b06ad3326679882d106a340c41382bd104605c4332874f0086340412d82611a1215cc1c98cc9105e11dc2378d0b81b603f2664c1710e9a20a46644d09857a208c679882d1a06209c680826104b605c4332874d105218dc23b882f1993332407089e706ad341e151829b1a0b02fc56c4d03891a2622680c2bd104605c415e835d104533fe15e882305820b0c3e6878b06b3098c1ac882719fb010c51b4cfb8d3e1a343428ad901720a721acccf3105a33ec41882c10f9a0af441185791072283c1ac883299f70af441182c10f9a098c1618b7d0f1533e62d58a8e99ef12fc5534cf584820d52679c2c30f160b045b787cc99e307142af4cef838a07ea676c323064a24d2675c36d08a133a61c386310acd33962d38ce499cf097c577893519cb18ec3284ce38b56181a670c5d70b9e24d266fc2a3135e0a7266ec40b1355101e203893499b720c441d863913ca20b466cc0b71999335e0618a5699ab02940714cd38d6a038a668c62f0ba6284a1acc5ab06b1333e1e384ad18b533362268ccb896a194a664c043198f05c407e40b1870e02c40218cc7073d02c60ef840d080e0e1c318874d104a20a427b80b1029a31fa2c8c02113bd02c635189350d6e038c2b180b1015e16443124cc783ba077c206874d104a20a41ba8c46998b16ac0cf4cc386da15521acc49304c6181c30585cb0ba6101441d8657096a152433c816506b107ae0f582ae9983102c2994cbf8b82198257fc35b0ce2265c0b581730bae173c321893516622bfc1ef852e997b20c424884770f162a5c0b88532997703442264cab8c8232aa65cc1c5100d32de215845a996b0c8c12f835a99670dd456c4cb1815e038a657c17306b932b62e98b2f0ce219045904cab8c8624d2654cad9053d329e268844c994b190c3354aff881e2bfa651c5bd16c70c5432d49fd896a27f22bcc579106a1fac2de8b630cb5327e33b84f50a6515e62bc8c8e9923134432e4a0f891a283a646c3ed0cb9248627e852e8af3323449082bd104632444188579056e18dc40382c30f16327c4138b11091a20bc416842b01861fac5b1865d096a110a2bcc57905861e2a2bcc2bd1046098c6488831193e209c2bc88330c0e172c2e9883b0cf20c6c5a34ca1856e201a64fc26309e5327625a865c993724842ab4c999652209a64bc2550be932565ae880699233234648865c992716e41e84c9189c21eb2646cc8d0f59323e16087cc991b0c643f54c8b89b2)) (q (ReplayFast.packedGroup 6 0x361a708c8930026383470887f48dcf26cc3734e11912e385470888109c3b26ec14f8e19887e156a708c3cd07960f1470588871abe226c70c8da10606384270cc8570eba0fcc1458bbd11ee240c190864505ba007c1aa8357014e23e270ac897062a3846700865a85d3011434b868c80271fd470682e91022224c42b83f31c3238442928e0b1c3a226c0cf83df0026387c0e482a3018a385270fc6391c1612d43ae83f307960f341fe8401078a0f0425184a10976358c5218dc90cd621fc1928e1f1106388c2a0848b090e116c3ca886b070e00ec2ef816d1b8d388e0b281890f2a02fc07f801b0545387e1ff84011c2f11cc2344013896a387c7008761079601ec03983cd078a004c48182a31b4206ec6b183011c2d004e70e889b033e0f7c42b875d07e6004c43f80bd097616a437c8e2195b2345c34440139c3a226c0cf83df0c7212d42928e210782128c2508a431b9219ac00982990c49004e21b80b71c3a226c42b875d07e60a6c146828f15b21a0400989df0e562d8437486cb0bbe2ff42ad81e106da0dec2b3844b070e11cc4414e21886e0f7c42b83f31c2b16a41844e119c06224c1748811111e221c70c8e210fae15dc2c1888b10d62e947088e149c430ba4408888710ae1d741f98d81038a0a6c151855b00422b6270cce030ca50ba670682e905661f5a174ce030ca2194c70c887f0976380c3298e1d11360f7c42b875d07e616a417482b50f2938667018653096a0f2c1e683c51c32358a70fc3fd080209641ae81650a893876700888f07fa100420186130cfa096466d4e1b81a6245a70cc0d3078a114422683b106fd385e55c822a94e712fc5394e1590ae1d741f98d8115b20a72709c76100f601cc3738ab9039608aa708c4b90c52215c3ae83f3174a3604613865115b20a6c31281c101562aca706ce0d1085383e11b81fc9c1b223c1fe8e010806184c14087f49beb0ffc2008df49c17189c4ce4e09836e07ba703c1ef055d38160e281fc9c0718e44ce4e01911e1fd41e58bcf1b66168c700819f113538061e583cd08020f1420186510c7e291c6d04df581d211c26f9c31b1bd137c60dc821c9bd7063c6efc4e10a89374e25a84e71ba621fa493c4d5124d285e0dc82ea933b100c20086771135266e44b85f31005264e249847d072125ce20586048be7153406bc301002a085c6ef8973133a041c6f580d68a47228c40d879f19ee22e2083c9950b7e08b206bc3011bbe085c4ce8993159a25cc1e48de1148a00544cd85f301ae041c0e78229045e0adc12c85a307da0f946f88a1711462304466862d0c72055c45c852302ca0d6a50bca17115223444fc835b02ca04fc29180b71c0622fa50bc639165e228446189f906b6055c0b28523116d041e1808a17020e168c116825906aa37c642588531ade213250bc301037637e41148df1183a3802083c64b1be6041c60e8a8f1035035e19780d6820f212c6fa884c81af085c1808ddf002a09c411481cf035e25cc11683e513d2291412b8a171a5a028c09f810701ad37c64ca8df09c0712fc6ae4973933625ca700c301037608a413881c5101137fe0e288188a4715142a484f50a46290c23d88a9144221ea07ac0f503fd37f609588449bf704040f54ded8c5e20526f5c31b1365379e594887a9bcb2eac05e86849bc7030c3d04b8d971a0d6a6f0c99b1bc2378c6498db31195378e10b8ddf060237aa6f0cde1042e0c045664de18602085c6ef8ad304b206cc180899b042e377c11785a31926234c30385d30a9a2312522c54d060237844d94993802a291413d899295a72b4c1164de19bbe0c0410b8de51bc60c0400a82171bbe37846ee825904e237b40d9822f0b4637ec2ab4de39bbe0c0400a8a4504f6091c6f18de69bf737e418d8dfb06aa1f3a6fdc31b038a207c40c8d6f068a20826fcc7e1038a206a6fbc8c90b56233a6facd6f183a214a6f9c7e51ad21f826f8c7e10fce35bc3ef4def9036098c3e54ded842e0c0417582f102ba377c00a899b132a2a726f5c1b3045d37a631c89969bcf085c18082f09bcb06cc1144ddf9336377a6f1c15d00fd37864cd830109ce1984649c5c11925377e02d8972953b08b42df8a9c9bbb073c6ad4ddb8b56157a6ecc37d09ca1122646cc8d0cb5375e30c8650945f0104517499b8602047c4cd4dd5810a03fa6abc0c318f6355c14f4dd38186110a6e8c0bb16310cc619882ee9b9f18541f2860e9b9b047c09d4dcb8b6a197a6e4c66f048a19aa6e3c06b0e5d371608f82ec9b87166c1754dc189aa19726dfc0fd01fe02940724dbd8d461adc0724dbb8b62130432b4db98c72309c0cf86530b6212e449a4d0585460a6c6828d809b6f070c0de8688957b2af40bb4db584a20aba6d9c5bf0b6e30ea6d8c4d10cb136be2de880495972f045654dad807a3452637c03f145d2f261b48c6e8b930dac5e445c38b860f242e44acb87f22b2a57fc4fd15fd339e1338ce697c70fe45f145d597ee175269fcbf91a7d35fe1b38d7e9afb18bc6be4ce187f63382623c029188d2b261fc8ac8983f0c4c60f4dab8c5e19aa573c71115cd2c861fc8b2098df0fe46374d4b86ce352a6d4c30118f1314e1b58c52979300a45e44c738f6a31ca028c1f100a1285e17b8a1695e71d04579404f8afe013a63ac03518e9369e31e8a66979b190c5e649d1979e27424b4c30712d1) (q (ReplayFast.packedGroup 6 0x16e45d64e5b86ae39660a680fc9c4f389c3f64e3d9c7a33ea72bc23919f518d616086349cab152c59a4e538fee0c64646865b0cba16e4726c4d507a118d631a861d0fae2b943ec4e498c3a2b944364e31855a11ba31ac2c11c92123423b86351ca638c430e8e55120a393272ac39105563952724ce511c91346e05b8d1a9cab0a5c30e8df90535394e1708e489ca3186430e8cd8990f13446434e4f8f8239143ff4e4d8fbe18c43ed4e4b89b2321a155c9670bce0aac2b84e498582187414d8e49038a1f92724ce431c8a2b02723c7a71c8b0c644974e43838a1f2268dc4b51a35390629a84a10a1538fe2f987349c7b05446604e3b984e24d2718c86b1c62201271cc2c10fcd38c61608e309c6f34fc1ab4e358632139c33084490b820dfa718c86b0fce38c43e34de79bce22a2718c86b1c6138ce2f987369c631e043198e2f11ab241c41b4013802623522f9c0130be5035e00980d6820f004c0834c938026324a54ec013153937860098de0948b004c52241538026054a4e9c01313a534b60098d2c84eb004c13a4c1f8026307a470c01311c109c6009827087a3004c1e8433780260cda37bc0130ded29860098a60867f004c19f4a6b802629aa4cac013132909de009827692e3004c4b84aa180262a82199c013066501fe009807e91bb004c46e4e2f802617cc00b4e2996da196a713c0130be62502709c0130be629ea705c5b91b25380e2a687369beb268400b4deb984e377e0e08ab29baf030c500498586062002435c98510d5321e6438448962715344d34985858226143eb862f0c361f6c23b848116261f624c2c62d130a1f5c6aa4b13878a1f4a4c2c62f0fae345c589898505821f643e9861b078926163eb862d1aaa1f5c4c282c115ea1f824c2c62d0fae35541608dd7096a1f5c4c24dd78fae18bc68b8d1b016e295a6aac2c10fbd345e16087da99fb1f0c52c8836963f18b46c64811902221d252cc0130be6253a523ca55096a26760e28d4091d70b84460489b8a9a254244bc0c3053d224e44e886f965221ba443c36d18d9220e1318cfc90ff1534544486b8c5a189c6c6485795ca2292421cae5113920ae2a58c3a90232ca445147f599ae22823ebc1c50af51ede3fb8bcf0cb51e5645287c309ce233a3aec53107ae14ca2bdc61d0535100e45387c509ca134c61d43f389ce13442718d62879b153423a8a5912c10f161b989f68027004c1e28893133a18b42bd43c59c16004a039c3050cb5013618186608027004c40882b300e5004e58f8897009a004c27387b680f70c0c32d401387e620ac58f8897002601ec330401387e620ac0098b1f112e17ec1e683c50b8a0ffe181865c87e70fcc18d8dd71bbe210a1f9c04d163e225c6eb884300261edc27387f506320d541ab826704be05941ff879502ce05c444388eb090e21ac58f889710ae1d741f986610b46155c5d28401838233ea1ffc2bf00e5013658f8897009a1fd418c87b6809b21fc6eb884300e6013418d8e2711360c8c19282bf0f2a030c00988570eba0fcc1fecae513da188c0d38445004633ec08cc26717f50136026888310fe046441583fd01861f5a1fec01308061004523889b1bae210c1aa829d1bea188433685ff0aa9013643f81191056375c4218deb009a1fd4039835504b23554709404d9c06375c421801306aa0d5c133825f06da030c3ca80bd018a01cc42b875d07fe0fcc1fe837310d601341da8495110e05ac34f868d0d0a2b6468b4e038856046441584451beb375c421801310ae1d741f9840108060a74151835506ae18840d3828f0046099c12f8a470d121a345e3889a9bd721fc08c8deb105537c60b980b49bd70c6c71741199bae210c47b828b1206007c05e81190636377e1908e27113504663db8b1f112e0ff4200835506ae059408c8ddf110d0466009825f04ce215c3ae83f302d61a7c47c86bb0d0a192408c81a505b1375e15c8072911702e405f868e8faf37d43ca457b8af6222a039c0730fad374e1c3845a94ef0c6c4ec457b80e61f5c0f3857b14ed0b862d58dd681670b8405986249abf336c33f407380e62c7e70189e30025223e1bb85548dcf0db42af43cb848207ea03ec4550c4901ce447884300e60aec3ca40739abe226c0398811111e0ac44214073802601cc449807d1056189c5dc888f1086225c42b875d07e60f2c1e683fd08020f146b187f51bd6221c5de86e7096a139c6e9887f085e2b5c0618db7163e1a32373c1c51c52155a03ec88f1086225c03e83cd065e0be41758df1111e210c44b832f05f21b9a447c897111e0f341e583c50636389c44d83211b4238bc1e683cb078a0c8403d8da09a7b34f40f14e2f8dce1fd2716c61f172538ae0b88cc09c53004c2d185ab16ca225a713c401080619fa712cdb70df1388e25a8a549c0306cc0e9407380e60af4421476182ca2c2a039c073133901ee18187f480e7004c662863307960f341e28897111e0c6c19088371ac6004c2fd876100f601cc1e683c5060a0bac32d8ab90b89223e60e80138026223c1618794911f004c700888f07fa100c30686130b0215fc12c87d710d6010c15b8a371021387e25a8d40935f26bc4f64e1199e61a7a009c0131c02223c1fe84030c1938360ef81fe8027383400988971c220ff47008403111e184c12c83cb079a0f146af889b167236846b18e1589c2) (ReplayFast.packedGroup 6 0x147628e807e9c7b38f4400446788ce19fa71eca590f8525ce2e589729bd7233431788ae9b2322fc31788aa9a53234c31788b29a3f15dc68f4d258a2e19da580c09b1601335e0368016999f1e9c72e87c89817295c3fd4adf8c322792534c2611b391b6614181850db1028630680a10c1d297e26b8d9e88030c042004a578b720f4251fc47d18ea29a247cc16b11f127e6024807e91db147c33f48eb84c62d1246bc61b11ad15ee04d857b0582239e15f87a08c6b1634341457b8c6a15ec3f1486b909615344a048578726280a31ac2c30c69210e5748b268c6b026c30e8c0a8803290455043a5817a36da170cde114e1075e2e08cce825f145c33d409b8c3a0b841d2862901362b94450409b85c2026c435863503ae11942888e7d08e611a46c5846d072603ac0978583084209d429f84cb14bd04be170809b10d618d40eb8465074a18a414b80ef025e23ac46243a58c6a187442b8843074a18d41708779013621ac0eb84650a2239f421b84731d0211b420080eb0bd6160c210807f1b22132c29f48438c6a187442b83a50c6a0b843bc809b10d6075c23285111cfa10dc2398e8108da03ac20082750b0634a2200c6351d26233a1d2c63505c2026c43581d708ca03bc14b861d025e215a170c401074a3a44170861d1086179c4738ae5114d210e04d8d251085239e30c861d053a278c06188a285c33a441d284011cfa079c04d82e1013611cc73a42e18c56186445982e10722278c45787f58aee2b7a170c62b0fea179c17088ae8feb15f43158a6d05c222bc2108d2311ce26dc03f4401874a3a44200831b069a0d141a587f519ae026c29286190c3a250c416829d016e39843dc82dd031a044c3fb83190271210e315861d10851fd6315809b01de0a5c09784d90cba1eec18c87f8880318ac04d861d133e19e455785ed07a210044768842880317043fc43a590d6380a0ebc9f911a1026e0eb8a3f0c52026c10ec87f116d026e51f862901361fd404d8619043a335c453887d10b21d8c1d2421d99ae087418d809b1202211210ec61d15ca3a3c4b3809b108a228c10e882d02e2026c3b1885910fa186430e829d06ba02fc133825f17de100414d421d82e228fc04d8e8f12ce228c3b1887d1cfa18ac43582d70f720c144bb8acd023e0874724835d04ce097c1ab8cc102a2279a10ec89d03ce358473f854b0be219842a68b350b820872515c27b145528fe31a809b19ae2292515c5c11221274e26a84e91b3d119623286290c5622b2232c8b10c62230a04dc09b03af0ae473e409b9d1e39f473786290136075c42584650aee179c53689d688cb18644f1884c88c7172c6bb41d7813639bc314861903ae1dbc45b885f11120e9652b80bf017239ea0ebce8f074a179c73e857703ae026c30c861d03ce0f342b8838508c621c43fd827d053619440dd8553041200dc1cf446382e239441ab846514550e96737809b0c320e944f188b8874b39f40f8886b0c3218740b8829d06ba02dc05f80b906ae0a6c60786510ca62fe425a84b908a20db475188611bd5075e04d8e6f0c563a3c73e861903ce1eec4f188af14ae15dc2f380b70a9615c41c881d7050f134c74341d7889a0e94228409b9cde18ac3148e8f1cfa0a5c0eb884b108e21440f38287109a15dc2f38a6d0a9a026a143c1d71cde18a4315884710a221243a8883d0c3a0a7405b80bf01721ebc27389750536114423a81c106da20fc347840b0de63a320ebce6f0c5228fc0eb88c5050e19642de87fc850f18a473641d79cfa3a3c4e985770bce29b414b81e70a9a152c2b8809b117a05c452b80b71d360d5c226831b08c619fa04dce69050e1854307809b0b7a075c10449d38aee179c53681e712ce15c4691834b072209d44e94a3f9cde18a473e81f110d63a5c51f88c5116e23040b88e3d10e6295c502835d016e02fc05c84b51d4a114271ec6290c3a11d414e80b712ea1efa51fc61d1c7a22f414e80b70f7a139c51f836d0aaa39c43fd4ea586da3a8c1ab4e3d82e218741e6829d06ba02dc05f80b906ae0a6c6078ea5047205c45fc8865119621e413381c11c793a960b88ea5096a139c29a87c108161eca752ce7d03e221ac228836d1d461f042aa8e710ffd3a8e11c817117f2303c31582671d460544351871b0d6e142c07284a101fa281448d4ea38a66180c2aa4ea1823e0f4274fc3db07393a761a282ae9d3710dc1f984029d330df41e84e979cde18ac459862b14ae02dc3dd84e70ff20c6433085a30b8239e62dc855507a227be1b689ee9cdf18d430c861d1122218c3bb88bb1cde295c05f80b91cf20a6a74ac9e311913a4e17088c89cdf18d473788ce9d2318d45c14e8f90d618d44688e0313f1376623a8dd89cfb1f5c31a8e7c9d1b0e341ce4e8b933e22c2744c4130a5d3a1e27283d0953f2a7c3fe49cd8bca0f422bdc297137215ea23dc47b139924ae456854d0eb504be288847309b224ac32e8543025e0352742c0ef05a93a0e5468d9e9d03229446183930c62385e45885111c2d39fe3dc8e5589d2135472a4e7d8fc618a473bce770fbd39ee6828e799a6e360273bc54d0e6939d62a68d8b002d39ce6ff829a9ce30c644d44e6f8f8639144004e6d89ce1efa735cdc51b3d39a6530867b0cf21474733c5eb00fd399643c8e639652229a730c89f09c21ee272fc65d0b72135459a4e5d89aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2be4009811f027e015c1e84e6f8f5639bc3dc4ec1921211c2755c7ab0f722ca43d9424b890611e41254ea588f23aac76088128e673ab418c8ec71025092e4a489a716521cca0f7c2af05d6092c0f74e91862a2012372c4fd16b5041676887b880830ad415f804081c715344a44041820a1ebc082884910a61f3c4048751107a210407780e3108a11e42478847107e13f402085310eba14cc2068d2f08ba1aac5de814d10461b944cb46ab9c061acc35b86ab0d46372431c8643099134be3118433053a0a6c0e181bd13bd1b9642986391d762142020c4fd0ea220f442080410dca05146978bc68dcb2afc0318dc902ea188430f86c1053a0a6c22e80a51b6d0106044804081c73a44082884910a61f3c404883d108215840778ee91d4a0e5c241884709fa3b6c5ad838b0dda1bcc76f86b90dca19044cb8dc9029a0cac5d880e29dd33a4442488530ac203bc77283970906211c27e8edb16b60e2c0a286f30d72335407180af16493b96594883e820b041440b8ee50f793b9e1308b609dcb22fc3ee8c610ed622140778ee110620a2c3228321084a2fbc1aa8089157901060208a369d770c1475d4ee38ff60e944184ee18ff60e962f98a88820b3a442b080ef020a0e5c241848f074a1d24405880f10421f2c40a881309fa10ac76d8b5b07161bb437986b919623b7c0b5817318c22cb276fc5310eba12dc37e4cb18c82265c1928cb10c490e96082848f09060e5c748856101de0e943e387b912c73b544b187ba92173b54485889d10fa21643b187d9114e13f46308a55033e35e473dc4b90982163473d86c2921731544b188b2874b041424783a50efe219c44c87810fce22a476f835d13fe0d5c130825b119a201436c8aa1107623dc481831f12153b7e454889910ce1dfc0b58173100a38cc41d88f717b2242c48143a5891e0e9476ececb1d710e967488ed509060e5c2b080ef074a1f6c4b1c4fd1db62d6c1c589631c053b561928c7e9c07335407180af05390e96241882b072e15846308e03074a0d741ab842504c20c944178b2d1db50e96415816b02e62cb476d888110b620bc34688f7074a240a701ce9118c2120c41583970ac2380c1ae835704c20c6c1928b2d1daa3b6c3fc4e0398c220ac1cb816b02e62cb47018edb89fa32da596c3f716593b663c0883b1c5e201276bcecb10593b562418ded09fa2d6c06d82af006638ba52dc3691afa216a415c029005a296c3b34105820a20ac3e38ed10f4e158463087b90f661ec439e87b50f8a11e431c8a55033e1eec5f588eb897213042c688eb0d853b4662a87c49057041441587aa9d9b1fa41ab83030642201a415c82b020a3a3c73787c71d7211e4762c7bb16b21eb2737c7c70f4e1ec439e87b51d621eb2415c1050f5620ac3dc865d09a239ba415c7b316521e9a082cea5020a3b144158301100a0c043fb84790f920c042b08ed09d8b3b3476288209d9b15847668a330fcd3b3675c84791da618e452a819f178612e4260874f104a1d344138a971af2163476687cc8e9f0c843a784249da722cc5ac88389d733ae43ec482b820a3a9476987e70fb211e44158df30f913b4e76988a9100a291439b4ed38ac23b2c23c882b1da237ce0678a4514822a8401880330efa1d6c6f982ae905712d427284d314aa20aa768c8030fe21d143f787f30ff23b3e31c8a55033e13f45f584b909821634766c8eb1d013b2e3fb8ec98be6269a082cea5020a0c6418287e91d833b2476087e69d932014763ceb908f23af63fc8b590fd50416752810510421f9c75d88a8820b3a940828ebd1d8b201c40984791d872d6440a4ebd820a3a9475e8ec18fb21f3423c8ebf96b21f6a75ec1051d4a3ae475dc4e718613ae643e88590ec620b414586450642109447b890305ba0d540e18e7c820b3a940824eb7925e1f6275ac92f09313ace06789a6820b26b4084810503da24bc72ac9430fee39545204eb1851619141908425160323dc481835503862c02756c319060a2014755c7e90f923aac63087eb0c8a0c8421288f7177a240c5e1866f02e606f43a285291d593abe0b98529038606f4756cde50d3d3aae0e18ea9818a0a8a753c949120624fa64cc90505163262752c54d12921ccc59487349d4705ac2984e9798aa29ea354c0c717761a043544e9386262002748c2c317053a3e18187a89d1b0c644024e878602200a740cdc90d8619aa73fcc39115d23e62128355120623dc05e80c511f139ce70988029c071fe46f6c5f30eb52e562a58c76970b229462a8b95119d2c0605e88f883db07b41a082ae95f3004c09c49cf89a613945aa466781361f2c40d8def1692199c5a247d7915218bc44e4619970a23422bdc09b1bda208204dc57b0c52186404d879d057e15ec3148619052e187473987de8c33186415f8b008c3318643eb8e030af618ac04d8785139e1f6a28ec51d0cf5186658082bb16020afc7018e81068a0c6c73f8b010fae1f3c3ea87d10e821f743e68af90c321f62740cb011cfe03a43eb82bf03d61cd273fcb010af618ac3eb82bf0fb5186630c861d053a031405e835506ae23e414d4e7d814e23e262ec803061a1f12475c9ff183a37c44758ce502d6317273dcdf1126939c64d98a7095f32be46a74e6f89c639762a583d08d7b12d435e4d3d805634f2728c1850221380e2bd86271c0539266db836f0df1) (ReplayFast.packedGroup 6 0x40c3df449992aa1f02241c01d0082120c24c8cd31432251455283051d69334e458849111391266241801d086e126424b8b851c5128665ac8836893310dc1618498890700740208cd3106e0c843228483072603a450c866e99a71214400848514b12a962488a338fee035c4d34103870e3b6a00ec04101de00740818809107a1d4442987cf1092212c4288c55108a11e42478847146620fa522cdc90a6214bc5e3808b157d040e02081031bcd22b60408aa090f70d541ab82611579040e00e804102061eac3e387a71da21ee4247847919aa1eec43d83fb148a222243dc4fd1dda318476a87c514aa130425c8e250f7d040e00e804101de040c3a4880f104220643e5881f10f6205427e8de9064a22b4409848f101a0e1c22d8a2f08c210cc6698b60915b12fc126487b903e11e462a88128207007402080ef02061f9c3ef87d50fa21f9476a863918aa1f6423c848f0fb61f4c27e8beb070e176423085699266101e35a8e028207007402080ef0206101c456877f10ce226446388b5115234bc247887b070e116c22f8a2f09fe380c35b86a304b6077c1aa82450ad122b608188ad0ece13f477648ad80820074081840701de23e424788ad07f622244408a4593c221a2456c0ef0082101c47c848f19aa2a945228873115a3b3c46248eb833e295463088eb1af1291666a80ef1c3a29546308ed509821d3c25c8e2509fa2a5c522875a9c4b35e42ec8935038a098469082009c3b33544598a3310f12a963fe8aa519ab0da41b5885b09fa116a552c7f90fe228ce27e8ef291f32284453889d10fa216431c8a5509fa34bc76a8beb098212e422e85d90dfa1b063598e02880f20ac20388671132234c45a89e5097e293c310863b0c7a2a1432b80bd05360f74712440798aa3b4c0f7c1ef1005040e23c81031dba22a2081c483003a040c3bf88671132234c43d89e5097e293c310863b0c7a297405e8e490535040e00e8c550ef6007462a889510ca010408181ef10721914190828b11f107be06b8a7a82073154401401d803a1ebc00e884910a61f3c404804110961d4441e884101de040c42384fd02ea211424780cf09ce20fc1c389e108c213dc22d8a2f0bb2177430f8451132e0db40a68407073905d6424885309fa10ac5ad80db02ea1fb40f788230497191455241ef86321f3c06b81ef0636071470e4175940e14c4297814319aa022c35a86c102e9040e3e7880908f2120c7728844803b01046f381030f8e040c3d3801d01d2036c020824b00820074074810301b628cc21b848f1dea1eea519c7bb09fa2d6c3dc41038082040c41087e7100a28cc52dc0d70e6d040e00e80e901b6040c3ed8ebf09fa0c145ad8eb68497206440a84fd08c22d6c1c38813091e2032081c01d0206039c074803101b63a941258a5b10561d8a125c01d01d201044c8824a94b718cc02080ef09320e5c7478a5b064220bc54b8b5b10593a3e18c80ef134a2a8452084b509aa13a4747831b1bda2a041268b349d1f37b427e8b5b1d1d3a967528ebd8fee1b943fc401d808200746f3c7bd117e205c3ee876b110a03bc53486d91061366e0418abc8db31b643fd4a698c8a0a2c2128bd917de2af4190808906a91b6606b8a8885d30c6c084c30500e73b040f7401d80e61f1c03988211bce1dfc44c87e70082231c40288670c66391424c88a9003a0c6c084883b120623dc18f831d017a36dc534868c82130c643c08aa112ee2a040c28055023e042409f84e91b2500763bf8899100a1e04433801d154220ec48188f717b20d5c05e8db702d6366a00ec39711321dfc07780810db223341318c0502d6071451b8cef0ab600740ef82e89bcf01cc41087e708f2120c6f34d7b9dd207ba125c0ef0496391475e424b8c6612641cb8a5b06423af4417874d105a0c646bd407380e61e9c039824b008203bc7758437091e1eec3d58ef589fa3bb407787bf0f621ecc779c3871a5e116a778cd7d0f7e3bbe1c387b29ddb00a401684609dd718cc24c83970f723b1e3d487bb1cde20ac76d8ec712c62062763c4fd16b60c0c757831b136607ba757c3f706d210ac27e89cb132e19c432086430bba3abc0db4073849601cc7228ea593223af20dbc3f706b61d74752825b070e1b0a039c24b00e606dc75fcebf0f9906de3198499072e01040778a5b06360c8415781b7127d296e52d8aff09fa2d644cb8671106620a43a6882d0c3e190432185d30bba2d6c7528eaf82d605cc7564aff902a1d9c440889d115a20bc32288f7177a1094481866f1ae63aba039c24b0c6612641cb804101de01cc06b8ec106361f2457f87f69d830c147744aff9056296c3fc89971afa13f421586410c860fdc5ad8aff1d4a05ac0b98c611d5b32ac3518be70d6e3352752c35b0eba14cc1308b5e93f300bc4fc4073808201cc4a34aff84c62bfa747c8a11286272c36c88a280e701cc2dc85509af7327412647338b762d52126cbb3064a13f45038b5b0a6233540b986b516c1092e08681090082120c1c9847904961f643d38ead0e663b1c12647338e6a092e0208483072611e412587331cde3a3c3d482171d820bc2399c24b021a04240208483072611e47638733049b3a941268af9836e0aba126c1b3049a35ec1a7424d849a091c115859908e2242457c4ec7860a3b1c774c2af036a0baa763c305135a00541a0807f0a9e)) (q (ReplayFast.packedGroup 6 0xbac00e899915761fda020c01d008202646308ed50f621cf43da87c50c72194452a83df0972091c3dd84fd1c49091e237838508da13d40a281ef8636091a04cc041003a02643d48109860626942b0801d0f7633540848382836f0fcc3dc410989fa158418d83431de2265c4e58d7d0ce227e43208643036e059408840998ac21ea418189a507060c6c1a1846f072627e44ec8110808300dc2b080990ac20074077810902ea010454081b5035f0c040d78e231be506d63b188f8835f0c0445384031be5010618d804109222952020c0ef0efa1dec0208e1c82eb0c0442b8d7b1b120102084c1090217335476a8c6110061d143f987f90c72295432884fd07be12e471241099daa318440187450fe61fbc31c8a550ca20f7c25c8a491c49040642b846f021200d40204099803a26645194037856a00dc05b809910121f3c0808c4b104504063d785611282035c3f64099856a026444888630eee1f8c40e81011d6220da080c0990ac239243e14099806e040405b82b5086e007407780991cde3a9c08588070c8a0c845ac866f14922052085c0b7086e158462a890310721f3408583ab01b20c6c15781d9035e06d43f58175155a20d20bac3190b7a08bc099866081b32c1c3108b2481330ad401b8101016e158406c87cb18aa1f943d3873501ae3b0404c831b0cde120c50d40d9856a03643d582b50ac2252406b87e881b30ad401b80d901de042c62a8037020202dc2b0801d03de05d43ad80d70ff105d62b08109063611bc38680d702872c1c04cc6211c860a7a01bc037109e026406d80e90dca211a04cc037056a202404c88230c8a050c3d7884f0f9e158400e80ef02ea211c524864b0ea220f44208b930cd629142ec84bd096e1bd439085b3151d026601b856101321ebc084814398aa214204cc0990f5d040e30f8b0681331d4c2b0801d0082215c41f8103108d01ce1458b0106ad01263228b0680830d0c1a0807f13f2394201bc04109fa10ac19c8041056a03bc01b87c308a610dc2b08ed11db60e1c76387a6806f010421b8561003a00dc5c28b59106e012462a8073119d012621b8b850ef20d0c1a0807f030a04440248091013221dc09a8cd1023e0b9c4648a9d1001042e76d83f709fa2d6c776845319aa10ac75783250646093408584bd096e28dc6908ead1cfa24d201bc041056a31545ac84fd16b63b6c776856101de00dc3e58807103e0ba475740379db60e1c1fb8c5516b213f45ad8eed08a633542158561003a03bc01b87d30f921f943e6831900e626b44d2831b13f2265c4e58671022217740b281430a6602341ad403781de3b6c1fb84fd16b63bb400e8eaf0636042c01b811103d305941ae4037806e3102085c32504c2101c5b04041886e158408587db1162010406d82b50f760eac6f68ebc80830ad421b87db07562aa43dd8305135a01040f443ab95fe0c84417404182ca10943fc8041105d07a615a8437102a1f6c00e811110de00dc15a881513f207a415781d91c0907a618d834115fd042e00e80e9021607a450183851dba091a0f4c01d0ac2215c15a80e908de0e14747881b03d229dc123c9f5055d07a608883ad13f20ea44a481e9055e091c12a8614833713e4609410b81d20ad40858eb503360d0c1578e0903b20e142b34383860635ea0cdc2b507560e0c074801d08de0e1462a8eb50f8a3a3c3e08d010222066c04e80930f520c0c7724d018ac203a400e846f07260e145608ece87071584074801d08de0e4c1c281bb1d9e04440b28382875703a42b0801d1a020eac7044eb5886e39ba704c01d1405340615a801d01d215842378393075a04440cd809d01261c3421b8c550f8a39bc3d4821706062b4a1d5c393075a04440ac846c87071c340d78d008217007475a8eb7003a042c0748edd0ac203a403c82279c120aba085c01d0ac2215c1c1810b01d20ad423789f91d9e0ea438681e9055e091c12a83ab1c86242429084ad026e04e411386111d1e37e21c1c01d0ac2215c0748437022205940bd846d09ea14841e38383077210142994ee58b7a08c276ec16108d93b3e074801d08de27e41d4870d03d20abc12382550682315447b88391d1e1fac41a85bd0c213ade1c28a029d6b00742b088571d6a0eb45014eb5803a03a4088816502f60614237803500fe1c340f48d019a020aba752c425106d3a3e2e98562803b0afc00e4c018d0a1b1c0f0414594861f120a1c6411d5a050c0a284bd1dbe30042994e7d8bb22faa73dced51b9239ea6f3c01f05160c8432282dd084a39f41aa4cd393221efa554cc551165296e3228ba8892f03343de44919486120e29483568083035c3ad401d856a010400e8483109e214c424884b090a125c2488847107e040c4224483803a120c52d46d98db21ef252dc2c31175286618c8954916b16d47264483803a0104241881d1042206424284970922205440681031025120e00e80410906286446888d3090a124445a88a908561f1c52d8aa9106d296e52d88049433379c74784850922334c3dc87f71d922862747c8a508f222c43e18a191c93200406b894e9bcf0b0c6f34e2998aa23126f3cc55119d120e00e848305862342241c01d0082120c3f187df090a125c24887db0fa6040c3ec49458856374a241c01d0082120c4a287c309221ee24a2c7c3090a125c3d989450f752a964818836928b) (ReplayFast.packedGroup 6 0x112082c55b06e61fc2081c2a30536156c2ab828d051e00840854101851a0a3c4ef40d9851a0a3c2c8401d857e007406c82b51041036600e80d90fcd038e5ec8c5081b31f1c04cc805038a23dc719883a803b0afc00e40919c5a1172039c6210535012618187e8803b0b0c15a801d102e21243ee876b110a03bc3de8a691dc500de0a6845c803b007401b886a803b007401b8d8c803b007401b8e76803b0ad40488037003a012424b81088093012406787c50f7e1cfc52a8dfb0636120c0a24049820a3b2c62a899b1d2d0076024801d012203bc2ee8073019e3b12024c091016e00dc0248b690f5501261c1809901c500760488037003a03a402480cf08de1c342a687be809303a404880b7006e007408083ad1d4e040c0f5831b01b20124403410382ea2062080c64b049a00dc08081af0f7d0406074864b012202dc01b801d08de1c346f08ec106361ff46a38143101a040c5d14091856a04043a087d10faa00dc04887db09fa07b43f28639033e295473d8d7883db040400e82e9020202443ed8ebf0f9613f43e887d5006e1f7c00e80ef0fb21e9c76d842b13860c1406d89ad03da0eac3e9838b13f21bb437981110d7205942b443ab89fa270c3a087d106e6255c05e80c50ab607043428ed50d81024608087cb0e821f443ea801d080e1f3404887e518aa29544a687d88123007404887a682030ad408080ef09220eac2ee86831da63b5424b863914aa13045e1874f0e9a209454b882f1a5e15e4355845c8d0704041d585dd003a03bc4cc80728bbb3b0c4034073875a20ac66a8ed518c215e42ee864506422f0c03945dd905620a454b882f0d46270c35b8e028ad332c476f43ab8202007407483ab092e0eb423684f50ad2201c621881e8ad325345d98a55107221943bd8406892f315441c889510ca1dec758881e875700744cc83aa89231eac3d687b10e7a1ed4203c9031bce23da1d5c10107560eb675c881287570404074801d0756201c3228321160d0eae080801d01d200dc0ba8961193105d63b7885f11123ac44194101856a00dc00e80ef0202114c27e8eed19aa0eac3d587b502ea3b4420387c482eb1eac3df845302ea1ee4755839712c50eae0808453006e0eac1d6881f18aa37a4409831b0fd20c0454089cf1be50eb60778491075a0c0422984971be6388c587449788a6335427e8eed01de242c24b887d11d6229a24bcc55161d0eb60778ed508a6335427e8eed10061fcc31c8c55033e0eb46bc449188a6335427e8eed1112206471488c5080f18e40cf8d791daa0eb6697858d0ad211721d5c3ad07561fa21d6c03708a626441c18305135a335427e801d134a0eb406d8b5b1ca90eb618289a5135a0eb41828e54875b13f4717802f00660444157816506361d740cd835b180a265c33886410d050eae4c884fd1dda03bc3fb8edb13860fdc76a8c611c061adc2bc86a287071ff406bc0d714e9040601b801d02021efc3dd83831da21f143dc83a7929a29521c1c175035f351c7554175886e152c0db844c826b038c40c4101806e00740808135155222cc44e8a55096a06ba09ac01d026a2c3c62a8a55096a1134589413581d205d43fe41019256024618289ad01d2040423781ed006a01fc0c28111012204d4484846c806f00740778037110a1dac3ee884907060e9c4188a6907550e9e01b83a68757125c40b43838fba0e0c45583a7106203bc442876b064219146b9866f0a0a21ea1d3c5610db10e0e3ee876b110a158407780e9056a205c3fd87bd14d205d4418432b966e112a174c9750f4d09363dc87f703df37844d3404194b2200201bc2b5008220243e78037013302dc5b4403780821f3c15a8809006e21143a8883d0ac2007407781ef10460a2c481829b037a070c4ef80a50156026442384fd08b9091e2738b6483df010401b884503de214431c82d70ea220f44208561003a03bc04c884709fa37a45f58dc9172629142ec84c109721bd434587010dc60cac0308bc7029a14cc2308387082507be02087cf056a202401b88451d761eba085c3dd1a95010601b82b50082042c084c1ef0212204a0f7c0b71d72033c48187ac8217010401b82b50ac200740858813100e2d6404c88148217010401b810b03dd0266074809883df007475c824701d207ba123ced30c7229545e1874f0e9a2094123882e83df158404c410b808200dc00e810b01d23ae44cc8ec48217010401b8561003a3ae44cc8ec5013311bc1c9846d089a113c25683a70a4205640884041806e0ad402088130132042606787aa81330ad40208037101e202c3a4810901d20ab440a8099048e207a04cc2b501321eaa084c2b50082203c4058749003a042440f810b048e2052085c46f070a11b427a81ef1485042615a80410f9600dc409801d0216264408487e8821711bc01a846d089a12b427180170a9e2d52020c03700821f6408580cf0f4d042e02087a7006e01043ec87410fa21f5400e89750fca091c3ed80e90215091e31c84fd14aa130425c8d731af23b542ec893502e60d740dac08d0a65042e2b081750f91010601b8561008202dc0858c611daa0a7415187b10e7a1ed4146828f03861a142bc869e8217033c5194041806e03bc02080e9055a042c06d87bb19aa13f47768d2f08b9042e04c810a835f1fe41808df28217158407781b502162a040d74099860a))) (q (q (ReplayFast.packedGroup 6 0x8ba043cc55015e06ec3328351086e0e6c00e8321010e1e2c41c82b30f9a2c4c05b8c950551021e33280af18aa0c6c0dd89f5122e2f9417f82a9016e0acc0b88c0f015e1f5407f801b193a05c4493808697cb0acc3f249178cca02bc62a831b13ea06ec48b82ff055202dc589491783762c4c05b89170f892c4e0b88b1301fd27d61a8801d13ea1e8a589c1f906b92b7673987c4957700a46de4a2d839e1cd2057c66506a210dc0574a238b221f02500c7ef0f6217cc385455d87b215724f4c0c1162526ee2f98a70925712443d540af87360e2c49582b3015d12be70987c4815f00741c584af13760c84057843983da1f32057cc55015d083e400832119f902be0b88c0f06460c944328895041e12f44f4857906ba27fc5b086910d6a1c24511853309fa156c21f84391402189405780e4944712f451689fb082527a62bc8caa895f00741c5890113750fbe4f483ef15ba093c10f43bd97ca288a1c5c3bd0ff629dc4188321077a0e2c3fd8a771062191415987dd095e1dac325866d0cde1d3c1ad816d02ce080460380f717c51d3e322866f05661f743b5864b04c2096c3a780b717aa2f8a1dec38b16a20ef20f6c1ed0f4d291615987e2877b32741de4a2d88762fe434f84bd157603f40fe8a4519e606ac31243bd895e05c46078a2d041f05c429a820f011a0d72107c1710a6213f429a8bf91ba22eac191832506422d84035869f0d6a1b440728a0101fa0d746798bf111c62aec0fb83bd07aa083c220862303592fc60b889ff124d2aee348870911c6010c20949d38cba36544e94a2d920212ba484c43f06f2246c07f438b895e0e6c40b81711d9a0e2a300c049100d0e2e1cd8817095e05c40cd8abb101e202c3a48909103632d4360860106360c84192880705d6082c49384b50cc2168c4e3838a924f0c940b88cb50a6214d46e88a0509fa103c5b086b501ca03f407c8019123518061ad82670c0124261cd87ab0736205c2578abb0f9605c4593880d06ae0c6c190880705d625dc4848a2d096a372c4934a2d8e9626b413a85830a6a101449385b51459249e4938b4f9a6a2d5255dc39b169e0e6c3d5839b102e12bc55d848317e20c6c19080b118271c8c3f44bf183e22f466f78b469577007445ac1f105a912be00e839b0f1212bc3cf8783062e22d24fac2ff12170bac0dc8a708d87163436144af873612ba35cc96f14e112be00e879b0f1212bc5998c9d0d7112be18d83210f160bfc6b6865b0cba32342578dc307a11ae639c878f11d61ae45c78443088e187c1bb89f48d7323ac48587390f1e10f45c8844106ee1ae427c8b2119c22aea1cdc1ef108a0e6c5e84b118b0a2c425e8c01d10921e3467b8850958f1a4459087091d1123e61208564873707bc00e88450f1a030c56388f907352e362e08b7091f312d44c787ae8737007447c878c810f111c29a80ff010e2fb41cd8413008e1a643844b8586f22b624fac66d13ea19ba21acad908692d5e6838bfd16c105061ef858d09760502592caa10506244258cc5db0df12c4e01c80fe961f08ec4714b0d93da070c0cf80c30b5e169c583ca4f053a12ec6174b0185821f9257fc2c10fb92aee12f8b8c8d570c143554aa985821f6254ecb4b06ad2a5e2dc821b045529de1d287bc94eb13546e64a6986060c143d44a4989321ea2522c369001e3b6c0724a3393661cfa391c1d70be62a044bb811f0e45280e1bb84468d8312f420485348c0332d41ad86c10a0218024fac50119c1270e1608784916b34d432e88b50cb5165669a875a871732ac49a8ce10b2907be00e81ef13861e5c44f876310b221f4453817106ba1ee42038259105a3b54480819f1466168c0dd87f706020e2a4e1c1ef003a270c3cd88bd01860a7431182a313ee154c0cf49c3937633dc432877b13e926ee62a87a291f3030c50d48ad851e23e20f7c01d03de1e6c442885d0ed6227c061891510620a741518a1b0c462f9c4fb802315b222b45a5835706ba03fc0428b60915b1c4c3b6876b110a192c26384a113762d8445687fa83df00744e189cf140621f4203882d0f7207bc3fb4a3382e20a6c1518d07051a0a3c05f8b610d0a02140ba86b317a203f2501c01d13ea280c3c149f582e228a457289ed1bae0d740fc89f4940700743c984070f160b86170878693eb188c146828f078a27dc1bc86850d2a1acc023806117a23482170c64b05c1276632184f90cdd273e1b5836710b227dc3c741b587b606d24e1c0290ec6375c39c499b9db21f1a4ccc0ab0c49129e253862492f30d5c044823b178e2af24b1cee10f7925365f884029257315440f41ef8c9607ba485c5011d4523e605e829c91d705cc1ad808d0a6921be0628c7a8cab02f432a485787f60fe4338475b8b6a0f423a7c7fb12de2a22390c0b705390bc6432863917810486175812105e11b961f485c48db337744a746c199c232ac33646b98ce219bc3218ce08cc702f458c415d8632198a090c15d02411aae32e8c8d0cb613542da8b348d07125c3f485dd92aa206a2c8c7ff0ad317cc4a8455f90322bd440d4497862e2d5a248c5f31291120e69a865d0cb613542da8b54875b16d44e843ab839e25e21c5c979134d0106020883685d307fc60d8044849b1f340f6ce3f0f9106d61ef855e835f022c55e4175811206d20a2c66110a1050e0e7894e82170fec586410998ae) (ReplayFast.packedGroup 6 0x8ec4724591998a16443e04bd397aa2f4c5bc4d9b82da099c1ad4d9985661e225dfc2b310391b0e3618d98877b190432183bc8d9f19b433785d717c50ef630f83bc8d871b0c5df87e10ee622344308d9b0d9e366c3618bbf111a1f843b98639010e149443d4d9b8d862efc19088350d86288c5dfcd9b183a1d043e887d50c7229545df84bb06aa0d5c5e38ce69b37366c19084389b370c9419186391b36030c0cf8bc30b4e16bc5538bfd09762de26cdc263064a0c8c1908639010e14940cf8bc30b4e16bc1ae8a5518ca12ec0ff802b035e2af430480810ba630f436386fd0eae1ec43f78aa110491b0e3618d998fca232c131835506422fb656e8838955b30b430581e317da07fa361caad0c7233143f088610f822954630819f098612ec2c886c30cd916461908591106921ee43d866e9b13011c07e4b7796ee03f26becac30ca135b671f87a69a8f320c4194c95985e201a632c0271b35282e2e982630c0e18241ec8b2f172635cc1928a0b18c62ff47088be2955b325463280870a4a1f943bd8865112a232c13185d318ae2ab45c586090c0e077c0ee83d91a8e190c37c86fd187e1a240a08c451459351e1ec8b2f17260c945168553187e10b4250844098cb18e466287e10ee622344308d7318c915a62b488349a5f130c2d8864e98cb18e43288a5517fa309c2d884bb18c9325664a87a31a230ad440f4c95998a206c421c2b50f3d0a562de807a8283059c0a040b1858232540438295108634bc3e580b11a221f22697c087052a3254697476189c21d82697c9830f4d3446181807b18b216e432e8d01899a2eb2058c915016133f661c881a80930bfc024490d921a18da64acc9516de210a65ac437102232247218ac109c22d9a341c6830f5532c61c087aa99330adc4064c95852a3144043498f8cba263c32d4c5989ba32fa628c2b717e31eac5b2c4e1092e1972421c2c317e2021c14a8ae911ee210a58ac2ff0cb6197464685b5160f13341e849bf89c22d924c7c5b9113713346b1484381621e0c1c0c4e1131d0a56043889b0586013c1c082950fca10dc7324381973e0a56043889b052a0e044218a3b0fa626be1b989be90872c1c1c0c89b070228ec0434381852a2dbc1c046cf86ae31844d785e287030a541c082c310850e061618790852b0a5415b87ca852b021c44d8a3b113631442b98087162a0adc40a842b0e921eac4058639010e10dc6d387e9070230bc4038a430cda141464a82930522315c34486870d9e0b7c11f8c5883572ff4630869f052a069c0d581fc992b18e4312438186360c840588301150237145aa85bf0836137c02d838098a32fc4077808711363144027c49318ea013a083c31b064202c41808dc5020d320e1c187be98a30e4c5f8889b19060adc4068819010e314440a847d1a2131461b9804318a1320e1c9808706360c8405882b71032203402187e91906205423e89dd0f56041e3a58a8106022d5420d84df00b614fc2a4851311ba084c0834c8386e631461c3839e922f052455e45e382ce178a44dcc51122e226c5b787e4987b318c61e4c5191362e7a48bc89b05861e8a44dc917198a226a625c5690f8131061b3855497db009c07b8bed141530be49587e89837130c6414bf1856e2c4e1618788922f245c3f2877b10ca225446582b70586207c58987a297a3010c0ff4b199b8a30ea589c26306aa2ff45b089af935e2b9248bc639122e1d043e887d50fc21f7c15b87cb160e2cbc31c83251626299c58c8ce696272c4c58cc4c3154d2c4e5fd863914ce33b42d3819e961b008c56c4b0785861e1248bc917056e0b0c493879e922f0adc16189170ede222442f8819161a1e7248bc2c3122d28b61318d990402077c505c03d0086282a48bc6391786245c13185d3160e07445164b07804e29de01581fe945b067c31c8c1d0b5e169c5fe8a6719d9245e2e987390f26098c043852506ba245c045860890f731841ab814910f528ae3f289f59586067a4eacce5160d249e40d80c31bf20a8a48bc26318c230741ae8325157923c621f82a28e9f23c43ff43a58cba196c26689d487172ec447741d186d2158a0a1c143039b07440e64143945a1f22057c1431001021e04380af0fba19941a8843707360acc40b40af8cca0d4421b839b010e205c5f980ae828305b434f40af86a2199400e8087122e22ec3cd80af03e210dc1cd88170ff6050445e838b03761ef453b82a910622a243a7821906b6059408a414186a2199400e80870f3602bc31c87bd0cda0e944188a5517b631845fe81410ca1245e043866506a210dc1cd8601856e205a241c1b9045502be04387fb010e0c8453b8830810f19941a884370736007462a8087103e1e2448083210c02021c3328351086e0e6c24187cb18aa207c05781bb06360c8440387ab0fd20bb453f874b023e2a845158b5491d70b043e5448386a2199421b839b010e315440f87ab092e021c3328351086e0e6c62a881f003a1e2447587ab03e2120c5e848eb8642201c024831b0642201c223c7e913662522043c08712020d44332801d18aa1e8c05781bb16660aa43c18da5088e245c3c5444786a2199400e80af037631543d1808716660aa43c18da5016e19145de866d193a06845c787930f1e1ce447584470886008c21786850d121a7c1bb8b18922f37843c34219826613540098c930432)) (q (ReplayFast.packedGroup 6 0x1b4c2b083930cca041c4f086011931278623b8b408c0318e43168de51bce0e1c300817109fa278427b835d1486194c2ec84c11bd6098466a8cec9bd700ac6744a2f8c5a28bc6f4c4fd1485379e15b88149bcb0fec4f08880820f15841c9862d198a122415b880d0fd2206c6f2825309ea1eac0838a429bcb203c4058525086e20541c38a551bca18b446b85630bb20c226f2c371035d235e250843108b51b4e46b809b0162229c3698aa899e3097c2f14b178aa60e7a369c09b016207146b488a310da173c6f288a10ae629542e7854b013619941a8839b0a4a21f442c81c5162e35a445186390fee379c67885a30b520c2424f84a1166a1b4c3354de78f7212d442c87630a4a0db46268de7093e2cd26f3c4c51a0e1c4a626c41b0b7e31326f2c09b01621d8c43e885910da295425a866506a20e6c0e28d69114614946f0889308fa341c43e8763013619941a8839b1bca05942f185490a8608cc2138513128537961ae8ee706ad37860e28b171bc22a3c2d4809b070e295418484a108b53786311829a962f0dc42d88cf091af2c5c6f082b71026207c4068817097e235a58bcde50cca378431682b70af62c5c40c4de1816237826f2cde102960adc40d4de1856e204a3ebc6650fae052c6f54dd79332277a52fc4cb14bd1b3e19183250d9e0d72369c41b0da5270e2de8e1491cf16f44df45cf9386239c4e187e30b9e270c020c81d038a1f0c47b804086570cac15049c38586270a6e6c4db0f8136ce3fb8aad9d921ee24e1c5cf155a270a5d9cbb30f0d0cae05b832a9b37332c6a04d47864226ea556caad0f112ce64c88782945f28bc2608a54955b1e0c0f88ae911ee1e1c4ddc9bb0f1528be1c389e109ee17645178cec8b9f0adc2e746d98db21f0a479cc930cc11b3e63282008ccf00b4015856685f70bec17e87a88b9f0ad43d0447b8d9a1cc20d7c5b10aa9052e0d788f30296030c367814b0cce06bc170c915106d052e4798667029606bc405880f0e92201c3228aad0c4e021c2928bb90cde366c36782e102ce05043488cf30e3e2ffc2158dcc85c306bc0a5866711e62ab43138087100e191433685cf1b3619bc5dc8b2f10320d6c2ff8a21101a13d423d82e0955b052c40e82c1029623cc0d785fb1bde2ab45a38816955b052c40e8c51167123ce333814b064a0c8c190880711e620da333c14b035e199c55686cf1827030c6174aad8cce0c9419188f315592fde0f382ae91e706bc31380c316d603bc21b89cf15ca23cc1fe4aad829630ba333c14b155a026c40e82c1035e2ab404d814b16721eac40e8305130e205c31688190cca15ec2fd8667101a12044b082ad060a304a556c0b11c7923ce3108bc282970acc55688f302962ce43d387cd062e0c8436780b702860aa255ec2b30f991b3e0d78b6b17ba06bc3138d9b10ae021c2928b390c961b3a556c14b056607b2516c2eb141716840dc855092b70c5c33048f3856e29140a5cabd029630721ecc16500a108f646e823c83d30adc71e414b810e06bc1318b390c9603bc21b832102961eb427081e900a1052e1ec856106460c6c04381af04c607c43618bf7029600f41318bf716c21b2459c82ff06460c9418d8525035e0d746eb89a91559052e0a58c3d0d92178a0f5c15b03d6256c15743d986422ce4479874d10662d741ec48f396720bfc0f883210d86351c1ecc263035e2fdc1918325010e149459c864b0ba60744303860914160f645168cab037623cc6114b398bf6164404d86271b66207447585fb0b22189c1318de1167220da6f0cdb30bf6164404d8c2e9b6717ec2c88abd8c4e18b415b8d8c835f06bc04d8627157a36cc161881c9b670ad455ec1af01361e2431382b70f41223e4fc83b485c3202c3a48815111e2b220d7c1af057e17ec55e41af810e14942fd81af05c21e2c32287930e722ee4337891786ae0d54044891685c317ec1708590976726ec3c14a2d87ea28b21f2c0c51bc90f8e1f183e50cbd2b1e5d98ac6877b18e41de47b78f6e229a08ac1f10229086618c821893a70c644e94723860a1c8a355c9910d55333e1f68cce83af0c640eb4a75860a29d254bc303152d25163188944965b00b459643ab85f60eaa63ac5bd1b65264e4c98c7487d70fac1bf42e185c21e0a55ec1af157930c61b3855a957b021c61886c310ae14941aa835704c6099c12f87d1157a0ad45e381490f96188432086430ce222b414d886f0bfe0704344855506ee1be2618cc1d0f09242e2d6888e835f06bc4858321057e1e2a485c1af0b220c6c15f8783060a242a0d7c3210b22021c0d7878b0f5a13843f5831906421f3419082b51862201a6ebc4e109ba13343d48a7f1ac506be043859106361b0c1928323035e14946eb87a7060a1f244d987349baf098c5fb835d18ca28da6dec28f053906be19283230b22021c2928dbd056a37bc3d5835d09c2203c3d58305035e26a43054dbd8a4a1e243c987830f0a0bfc27082630cc2168c1ae81af0c151b0e013802b0e82098c0ff4591810e14942c8877b10ca22544658dbd0d86030c6eb8d9b0d9f0ef43378bd50d9d375e44a88650ef60c8c19283fd81860ff2361c5910d86207a6e6c42d0a0d1b0e15986c29b7b16443618da5857e1e8a2c8ccc5111a1dcc36181f10b22239631c866d010e1494472835504762baa472c639148619b41aa83570a0a) (q (ReplayFast.packedGroup 6 0x33143f28c39102320dc74387c48f6f1e9c18087c88597041c15b82cb1476206a165c2cb056e0b042fd87cb19fa012441b472398721f22165c2cb0d07041c2e780ef0d06206c160804e8d07331440f42cb8b9e03bc083868305962fd2153c2a708990b2e17d883705960c8460e86e58f4e0c4c3e446838596013a1ecc2fb0f560c043f440ad815a03e2083c10707b21f0c4e988008bbb11442b6cad106fd0e965c383a487b30b041ec455f8296157c05843d99106041c332835107b215b415b87cb01360e6c23b86831106041c1ec856d0cca0d4415b87cb01360e6c23b87a712ea1b9405b8aa48adb11f415b87cb013602c472587d887b3220c33283d90ada177423b868395ea0e4c4f045dd856e15b41ec85fb020e173c1a885dd106e1a0c373c81301362efa341c9150d0515b608383d90bf6220c23e899313ba0adc2af80b11c96041c2b688370c5b241c409455f813618b42af456d8c9632c404d80b10fee0c0c3db43d98b9e220c391810707b2199415b856d1022052c1318b47113d0f6644181070b9e11f437388371c9614941ec8875196a3142408c811103521d6436814b10e9220e39181070b9e220c41b8665056e15ec0588a190fb61f6457f8525149128665808b19084a05c45a58a190ff52efe332839b10252c662928665056e15ec058864511060f6424484d916320d5a1ecc64b01de39841ec842496032c045978c3912021f72597cc1111712c0633282b70af602c43228b010fb2122426c8b1908492c0633282b70af62c04597881b1bf223da597c4d909121914131835b163305942a184f50cdd2c0661c87d695ff2d643ee499d81a60c5c15448eb9b2202c444f47d78fae02c4451488391d6220c534865b0cba16d41f9488391d60adc4ce89910f661f0444187db15fe1f72441c883102a205c57fc4fd1c5523ae33282b711d51c8e08385cf064220dc39186e7856e1774332856c8dcb362c2738e35060a005c33086e5089115b623b8e4b0c6e27842b683928dcb153c37245dd8cca0d442ee809b073602c437345dd9026052c3f480490bb929264ce87dc8e470c6c0778665056e15ec0588a4910da1c8c3d94a4981de2c043918b190f7613f47158a6914911c8e3918afe963326743de4b018cca23ae2bd88ea95ff139c18289770cc20bac0ad8dc318ee0aba4cec4891c9523ae058866506a2204c1cd86e787021ee231ac19f14aa0f7c25086348db311cc498461d965e35cc471450787be0c22083c1070b9e141c45d817111d63a92283c1070b9e1ddc44888cf11d620dc28381f1177e0c8431c809b0c3710945ed835502da3314471823b0cd9186622885db83761b9a283c8eb106e041c3f18507103a26e447b4507820e200428386d91149141e08388eb106e0c8446785cf100221dc02185250c7222443bb886306e61f0c6d3831315fe1864229835702ca059c0b685070c3a186c16e8a55022612d409c80b70889141e31c8a430cda141c38c871b0dde1a8c1c685db133a1a2a30cc5cf020e21dc4678373086e010c19080ef0cca186424d8a4314aa13d425a842502ca150420283a295ff369c31c86511ae616c42d486fd02820d5a4f9c301150239aa4cec371073d23ae0838e3c8da70fac22844158d3a1c0420a41ab83561892129cd071b6e02e466f41d5902615ec058410783aa2c0408381d50b9e1b4c12988bd02e210943accadd106d18066e28b1918ea27ca129c7c509b612244ce41d58da6041c0ea860108ee18e404d866f09ea094c73a83928c031d64190883708ee3794300475988ee291a300ce1f14a907b62df861683ab075408381ed11d6173c30081c903822bfc3ac890111552bfe2e7809b18a6378457f4c538c722f0a57fc63915fe05c46078653098212e461386f919da1a2401f80b901fd1d663ac8afe8c03173c31c8c531bc21802629c09b1785180657f8171181e18e468241ed83aa041c36988eb1a2e026c0f68cc50c020e1c6aa81c9038236ac31c809b1bca20dc145819f184e16c462986249bcb0b043a187c91c5e2b020f6c1ed145d378616087d09aab0fec2b146019bc218046aa4de185821f826d5c2c10e8107b616081ec99331f245cfce2f0f4d1d6604d8de883ab041c31c85cf0da607145cf81d510d221543ac8d0510e107562e781d5120210dc43f8c98945f23dc41b41d58b9e07146b48639086e0c6c1908325064620dc517856103aa05c41ae82611bc213f46f28c0f16ae01ac1df872f0bbe36aa6f2c3f50a652d5e0e28b5683ab07146b481f1052e1db43fd87bd11722a0418085f31b8a0f440ea8df2945f026c64c8de119aa28bc6f28888945f0714517876f16ad28be6f58a2e9bc30714440885b0ece2d5a64cc85d110a22ac6f088b6973f041c0e286d3091232645cf87b299331b4c2448107038a35a464c86011b9b37346a04c99838a122429284371bce07142448c989bcf2e7c3d887b51bc21efa64cc7bb173f136c6a04b4187d6112a083c107173d23ae16087d2820f041c15b88ea820f326408386d3168211dc15b8e7510312d0608386d316820adc4054b418b9e379c31782b70e961eac40c8b4103761fa46f6854b0c02205c27e8a4306360c8441b83011b8a2d546f9c5bf164937b6662881a9683203c3a4862f1912206c300881702e213f41ae8a4304b609841928db88c03122457a41078b9e) (ReplayFast.packedGroup 6 0x316454b865f1c2a226a341c7450fde05da2bdc907165215ea30dc7b311ce1fc22bdc14b075a15ec41345f9856a173e3d584e102ba1fa21d6c421092a0d541ab825902ca25ec2a384cd09ea19c42e583ad0c25157e0a583cd056a206c2e7855e82ef0d541ab855b011207040e486810d7e1b540bb806904d5173e4838585944620d21e6c36302960e943cf878309c205743c343638b0a010431382cb074a14942e783cd10ae0d542fc83630ef620e432289790cd917e648385f910710f361d28525056a0f322e7c58505960e9429285cf0c360d8c30ec2bf0fc90d8e0208627029618e4336835506ae08ec0448bc704d60d8c0bb461b95ba17e61f98a548b9f0b2c1d285250b9e0f3640f880f0e920f322e7c2b50b0b1e8c3c9873905960e9429283cd8c720104313814b10f62392165c3a50a4a0c6c19082cb079a1e5c4168e610f720c143fb89ad134a26cc4a18eb314810f360a582cb06420e941e68493906a1eb4270815d0fd50f361d2831b05960f3415a814b0926173c15f85850082189c29282a30536156c062862106ce155c5e185a31c2a1e9c39e86cf15b23b9a2e7c14b144516160e28e43060616f453f8c591a02197a2bdc1c518da155c1b985a31c2a1eca2afc2bf0fc1124e40d87ab09c20c1470a8dc51b961cca1e6c14b05960c8418d83a50f161e7c3c183051c2a37142dd83d109c2372a165c2cb074b0104313866506a20074043879685970e9416583cd0ec6216440982bf0fb212060e280d998da0a8c06c829a879b0c845f68321079a201c52a83f3020d0f3661782bf0c72149402086270ca216c42d48bc314aa12ec1e68d6d07e707144788c6c879b0c8c1928b4d0f92390c13086ce874b0ad4165c321041f2ecc3c54107857e1f32027c2990ab501060208107086e192c02787c30f2a2d9c40041ef8a661d7420941eb8a9e253a083c04f114a052c46480410cca0d44083881d013607bc3e184e102ba2002083c04f114a041c0278041114a052c1d288c883ab16f41818a7f18b2197c54d8d9e820f2c7c04340418b9e013c02088bb02e207541ab4041809e173c3bb8891119e041c40e8801013618e40ea80410f86296430d88368083013c0208107809e07ac083848712621f0a0f5c04f114a233c0f588bb15be021a0f5c04f114a233c0f5881d009e22443bb85cf16de052c4648107084218e45c188c3041e0d5c1aa816702da1872107c04f0b9e2dbc3f1814b1192200413e81070b06199418d8321106e1f0c10783011502016c2df822d0c22084c2fc420f809e0c6c19089f3106d07ae02788a5009e233c0278a45009e38f441b804f0b9e18e4448877710c62ff46308bdb0d22194c25d84c3184e1bfa0eac04f041d02c61f9865c809f0b040ea81eb020e013c595848d05960f3405887df0fc20adc08385cf01de12042af8b3d106d02c62e780b1020e013c0f58b2b03aa123416580ef09020adc249855f106e2d24597455f9b16157c2738dd90cc2005c2cc85f30b89157e2af85510372035465381208abf0f3c2d0812089030c6c1908a2d106d07ae0f585cf12021204058887e83d7173c24080ef06360c8441b82cb03d60bb2240c0b1020e013c0ea8d03056e0b2c240855f0fba1f6c3ef89cb0fc1157e2e78901092722e440b8a8f0ff6168c61c88370f7a139c02644818b9e03bc18d8321106e0bb40ad8d7a83ab02c4083835103aa120415b855f0dcd075605882b703a902c602782cb020e14942498c8b056e157c730865c809f15ec083804f056e207c04d80b1114e1f943be8481038a350439184028af7173c15b8107009e1a0c2bd82cb0b0a37643ac87dd12020c6c19088370f9229fc6e28bac8eb3041c24085cf0eb2240431c8817038a366a3acc107090237646c582cb06360c8441b8dc507a21c8e2a780168b0b1e9c2e7868316960adc3d587b10f6a27741ab457b86a21b9c058809b10e9013e0278585056e207c332810703aa12342bd80b10fca07144a68d408b0b013c2c287430fba1f6c5ac8c99106d161615b8107009e07542468a47102a1d2c40b8b590fd220dc71787aa809f16143f281070b9e03bc02788cb18721d62341c1070b9e03bc02782b70d0627d467c88828b0b041c2e780ef0b0a013c24982b70d0628ac67c8df91b99161639185cf020e03bc0278cc50fad0b2e08387b71622161416585cf14d2304441b42cb820e1edc24082ca8f6f0b0408387b7091a18dc08387b7091a0b2c2c2857f10221f6c5ac883706061f22408ca69106e2d6473f42cb8c6e0b2c3ee8585020e15fc45c8c3914d220da3dbc2cb0f6e075633283510af60e6c33281d48f6f0b2c3db858505fe0c5c41b8b590f751ede33288ea8b0b0b041658585117a173c0b884251021161616585cf0b0a274c4ba890106421edc41b49758b9e05c4212883713c225d448049e18fe60c043da49758c7207144ba89dd06021d1468249dd8e7a2d5a4e9c7dd038a1fec3de8301145d25d63d883010fdd161608382cb0b0a0adc40b881b165620545ac83d9106d21d64098817103e2b7c05847238cca229c69480b08b0b0b0443a42cb820e124c2c28723020e124c4ba82cb013602c42e7829701de013c6fc8d4311451c8e08384930e4616162c286368e4725d453488370e460c6461c87a692eb0b0408385cf01de013c16588750fc2220e51188d490eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59421389a10e222d6c078895705660db43e48c4d17591c4603783d10fb6015c13a470387ee32dc440420b810210dc105818d0f620022105c0810bf604544714063800220a4031883102e22df411c820b02a20eda105c4bf010e0cb410586e280c70c6c30d80010e3a1c440318245048208e429289a10eb220d441288291b4e339460d86090dfa1c0c20882b317a21f323acc43701de1b3c4cf867b0cf22abc0378427105e13d42f385e5095220cc5328da106ba1eb41c3805702ca209c08a82750f991c7630d8001063605340a88b5b133e20ba388c00110521d3418d80871342279c040816d0d9e1b9c41a470b8cf613d428a8b5b00fe036c6da46e793fe2af2367c67b0cf2145473346bf9b4e339460d893519ce2fea30dc61b010e0adc468461b80020c6c15b87c3106e18fc30d89e51175186e41b863f10020c4c30d86510bf6192c6fb461b919217e633d8679155e14542fc427584ea186a2fcc7790bd6179446e807f1b3e157e26f805715f5000618d8001010e22643da82fd075a0bf44d9871c895318ac65b4499896224e20a5ca330f51000618d800105f60bb4077814b08a6056c17d84931dd2251a0a5c171010e052c17d8493936637d221dc85b0ece24d21e6c3ab0cf10eb633c82eb037227121d5c59f18ed0e96122860681e7271433c40018002002e11c835c8013369c61381ab126900060798c2901e60b5c043832d0dc60b2c35180010012002c3a2873d0be62b9a165cdd506b908f66d389b1035a23ba105cda70ca6195c52e8bab0c760f7434540f3863603cc0328061029a054406080bb06ba03f41db81ab0566369c17d823d14ba194c4d88bab0cae18ec1e186f905d61b6c344820b059617ec1318ac2859709ac2a98b9c847b02dc25a843f0abe0bec3d384990fba06341e641ab8986069e1bb8a5c829720143fd899f0ff103ce16b808701e6303c4f340f381020acc24c826106b9021e0a580410c4e069c1ab816706aa022407982cb0356021c292877b10722194322866d0cde08ec1d685e3028202ec06086890d760a4425482dc8297010431381a706ae059c0b28355011203cc16581ab029610dc077863914aa067c33684b50976130c11d858d022a238c13587551ad5069e16580f3064220e40208a55098612ec412874d06460c9431381ab034e124c0b68e3a834f03cc1908041059620e452a84c3097618e4412874d0c4e06ac05d80c1087e10ec61386ff0c4a1a3c0d3855a81e7010431382cb0356021c292814b01e60d541ab808902ce08f41d2877b103e219435f80c304b60ef42fc43a5847a010431380f306ae059c1aa8089059606ac31c8a55033e19b425d84c3047616346098b78847b0b2c56e80410c4e03cc1ab816702ca0d540448259059606ac043814b0c7229540cf866d096a12ec26185a3047616345bc8c73016e02ec060843f05fa04e408d823d169a0eac39a870b0e22173a11ec1f105fa09644718b4d0286009411e822a81e70c9419180f3074a1afe0208627059606ac3bd881f10ca030c4f68ae50ce60a34011859119f6178c1ae8601810a28a21d2c0410c4e067c52a84c3097618e40798323064a0b2c0d580870a4a0e940b68c1317ba2dac5bc85e30d46163438d866b17be10ac4ab8625185e164658689ec874b010431380f3059606ac609849281e70acc07941ab978618e444a40f3859601043138add0c722f0c16582d7063603cc0b28add14aa12d431c8353052e0f641d280b7017603dc21d83cd14ee06aa1e6c7a70f923714540813f00b62eb21d2c2cb15ba295426184bb0c020c8c19283cc81e70104313831b0c020b2c2c8835d04b20e9431c8bc301e518060408bfd09331d0c3d38aa10f9103ce02086270596164418d835d04b212641d28a55087610fc31c80bb181e0c8c192814b11c603cc07e855f83f2156a079c29705ae03cc0d5c3250082189c0d544998082189c1ae825906360b2c2c883a518a6124e0208a550986189c1ae80ff010a2f741918325010e14941de8a67079b309c5bc43a5852e0f643e2880315022e6430042cb8082189c043814b05961afc249891507490eb642b8bdd09310b2e16586bf075a01043138087079a29a42af87e8879b052c3ff42cb8d7e0eb432580410c4e021c292814b086e03bc18183a50186273c1e689ed15ca286c3398b6b00462b641ed8713098e127c5e782ca8d7f0acc1d644998c4e0ef45f1866e875b01043138087029610dc1d686bf09320e9448a87ad11ce20d235fc0ef0c961fac19083570ec21ea224cc64b01de0c5435f832106ae059458584e109310eb636780410c4e021c0a583a516de0eb2367c0410c4e021c0a586cf162a1ffa367c2ff0296255462546bf92aa20d22fcc0410c4e19b42fc866e8d070494154461b8096028a2fccbd5161d173e1b1855b19fe15522bdc11f027a04e402a8970847b084c11e8ab885970b2c3e0455f879a0e043d443cd8b7a09f432f86bf096a2b6a1d2c5cf10350b2e270804c82ef05dc3cb82cb057e1f62165c3cd008205dc31387b90ec621f416583a50a4a21ec1aa864504c620b445189c30fed0f3602081770c4e0e943b1887d05961494453863910f50eb63f087c911ce1e9a1b1c4bb183105de1e6836305960e942af85f90af605dc0a583ad0c3505de0a583730caa149434188e70f621cf40bb46bf94d2) (ReplayFast.packedGroup 6 0x6640d8881702e21eac18d867b09ea13b20d8c00b17e2066618d8b5101eb19e432e8a51191a196c2cb83d080af075c1e840498b3e093c2fa400b801610ac000831b103e06c431580490f2a015c5ad859b023213d400087c510ca22543bd831b033203d433f41998002021c18e869f0d222f8c679871f0522365c28440f590720bf4257405781b60abc5f281d904c603d44ff404980021f14000831b01de003c45e817106ba01244968b5a809308e40b8800110ca22545f2857913d22c14623400f919618cc3be8453086e1b3c038806f031a109c33d8679155e13d42f285e71876137c02b8af1093609d45ad80db044d002e18d8049001620543dd8199115e0c5c4c3800e83331eec18b86e68017021c024800b063e0c7418d899f0332203c3a4880b102e05c413389ff1be21a4438f84ef096e2cec2858cc10b4a24242aa44ef940a14c46e8850b157613bc5c744ed8a62125c64e42678636206c33d86790a2e17945aa85bb0cb213a43d541998636267c18f831d05ae000421b80ef0332099c0b2817106a621743b5888502820acc3ee8b0b096a37445d78685037e318c5d080f7088710b422142678636267c00089ff056620443d389ff0faa13b425a84e909aa28141e8858b06ba099c6e886c10a622aec5e984ef81fa030448d44ed862e27fc21b80ef161619843e481d70b720f4428b84b302861a0a0ccc31b133e06640b88b4b062e13ba0ccc31b056626844cf82d7000210dc1a880ef0e9e066458584b509da0c5433d84f50a621fea276c437133e323452884ec8e9f0c5c373874f09aa145c58584b3024a24ea3a7c3170ffe2f3c33087ff002e1d3c10c896e8dcf34d432e867914a22732277c99f10c622e217fc7c509be22f2024c001103e002c16b804902e21494000843706a203bc159880309de0c4c17f44ef833213bc58542ff80020c6c4018b99055229ec05b8a2715f1012600088b3063601220d8c001103e0adc4674049933e22f2005c00b102a201c18d8001103e19ec28b8049191a196c56a8b548017002c18d81b1105e267c41881710dcd06c600582ff0362003e4558171001d06c617f831b03621d6a408c9ff0fb91d6e00088bd0b3705c44ff8be485ff000418d899f05fd12be2fd82eb0b3e093c2fa84af0a9a271217fc8b305fe323432d865d05d6166c583449198f2200a005c31b0002124400588cb103622bc41a81b185fe0bac33d8679191a145c2cf83d08017000418d875b001620e4403867b0cf2145c2f28da116ba3232005c0010636002c05b81b1103e1eac1828dc5111a19e20d8c8750f8a0bf417582a9036229ea005c31b010e2684005880f0e92205c0b88e6901020d7411c88108017000418d843710fe220c043800117ca22543bd8171184630ac005488d8bca2d3a441c2ff0cf619e432e8c8d11051d6e4598815105e0bfc32e8c8d0cb62a6c3ad48838a2e179400984ec90ff22f443ac2ff10c719ec33c8c8d0a2e2732248c99f116620544578b15105d000604380010922208448a80870922266a42bc08719ee22fc061886711321dfc5278ae5096a12ec261828d051e1f1c4f6867300460db44ea88ef119a20142c58c4d060237146c948118d7e279a0f6c41f050607b2248c49110220004291ccf70ed621743b68885018610dc077829d149e188414584c310621ef44f686730ca206ec01185a313aa1fec5928522902300042488817063619ec27a8d0c892312443ebc0c3053a18844f686730aa619423dbc45310551d865fb82d48e2f054401b46bf828e30a22b7c2c1124d12462b7800110161d244078525010e1d8440d84911b4e339460d86fd0e2e1e5435f8ce70a120d745ad80f1140e0e9432689e28f2b05340a88b5a892300043b0881b06362054288867f0b96338c000881b04721fa43d58795063e124440347958002202c3a4880f0d7d1d862b7863300021d2c18d835101de1b3c557899f0cf619e40378427102a13d42f385e509522d6c40c8b55029a0e1c406876106ba05943d5805704ea0b523b0c08104721c0a388cda711dd15be3b080010e22206c18d80ef0f2a08cc18e88370cf6145433c899f0fd20f6453f85f501da15bc74e479582da059c000880b0e92203c6d38ce5183624d23b0c0010e2220741ae8759858237ba388c00106361c42005c00b13cd1c4640e86790bce206455785e516aa1d2c367899f102a19ec27a87ab031a137c5558945101910ee440843a8e07203c3a4880b0011186e40a88930fb5119604086ce80c71b0c3ea87d10d7d001e12c86130b7e2002000c001010e186c003883b063a0c7c04380ef107618fc32984b5086e018c1ae8165022a082e15987e680c7219c44c877f056611943f340078c36000418d8063063a0c7c003863f086e03bc32984b5097e082c1ae8165022a180e15987dc84171dac42e8885056611943ee4007800e0594105863f01de278c21b8653096a04541cec2b30fc1001e1ae820b0c7e001c1ce882b13c62234381439d8c5622bc007c2b313fe1f6a003c20b0c7e19446078007111a27fc15987d4800f114c38182670d7e27fc301869d06d2001c00783670d262aec1ce8d888e07218415987e108cb0984004420b8c7e2684319843701de1b3c4cf867b0cf22abc27a85e70bca11944158653096a1c0c105835d02ca0454578849b0e221c7615987a68e23)) (q (ReplayFast.packedGroup 6 0xd5a007c00f00020dbc00787ab16ca001a007c00f044e0b860008a9c844f001c18b89810cb6323426a80f18b320f42007c00713062d443d48c8d131d001e000800701e21f140078226835b15942c981ac801f207c17088cb001e233c16087e500023072170c00f119e28ec43c84370582398c3f2400f90ca22543bd8001001e232c1aa825f06ae059c1fe400f81de2b942fd828b10720d14007899f116503c600380f105c10dbe480881685c30fe4291881681e3001c078836f078a00041ab816702ca0d54160809b154e12d425d84c314c60b843db856f183a1f543e88ce6878b00043ac835486df03c44c983cd058228ec1b783e3154e130c25d809b0f6e00041ab835502ce05b41e2885510d21f4c12d8e3a878b10ac1e243e381e20b044c98c71147610dc30d436f8f960dbc40c43cd8ae60aaa1b7ca3b101a010c3a4880f0bf61494000835706aa2ff40b3825b147e20541c3839f07420dbc20a40f181e20f32101c001040503c61f187d7000203c42108a9104b20d52078c00106ae203440e843701de0594699849b102a0dcc54284b512ae150c07884f516b50f363eb83cc87c71f5c1f144a98762185a1f1c001103a2064314835706aa059c0b68d3b0e050f36000880f0e92202c101881a875b1dc455087fc8757298436742538d1a094c471439d882a0e8a003c2b7000d09d60df868480c712d44d84007800e018c5cd426799e62eda031c297000210dc077806304ce0d5c0b283d90f5a18fc32984b5022a1c72133c063000203bc17e826704ea2ff41ab835502ca059c12d839c84eb0c4c3fc8001183a0fe45f98bf50a220eac33d426785661b92031ce930f85001e00080070f8a233c1138be500c622cc00080ef17ca1df421b8c1d11960d5c1aa816504b2200c007834d068a29841f18115084e133c5468c3a80c7000421b80ef00c6089e48088bc80c714443be8c1d1196267c1a5834511ba089c08a4007800203bc00383f904ce0d5c1aa816502ce05b403187bd0eda180c12d87fb1c5e0e72031c00106ae05b40b3816506aa03bc031825b073a0d144d0834504e90e763158da708a620ac21b8115096a2a14329865717560f7431d863f105224d2031c00106ae059c1aa871d075a0e7412f82b300c50eb61d6800106aa09641ab816509520d341a283cd14c20f8c2878675084e0f442cc8612895300041ab8165075a09d4557870b0cf201bc2af85e505662eb2133c3f904ce180c3b5888510ba0e96000835706aa2ff40b383a487f3000448042678002099c3d8873d0f6a0d5c1aa816702da0acc3d383a584b60022133c001086e03bc13383a5133e0fe460e8775068a0d2c46e8115096a257c41a43f9875a144433b834b0b3a275c2fa43e3878e157a1d2c2b305c322bc60e87da84cf10dc07782e106960e941d5876904cd0eae52983aa879b0eac1d6c2b30e850eae1a5826784ce29821d2c345069614443b4882f11ba18fc15987db19960452170c67b155e268428a82750cf21b3c2f2818d0abe0f4213acacd12260eb2003c7c3148a000407783ab074a114c1e682e10ef217e41a58a6104ea109c287867506aa09640038e8310010b8600082e0879b29140f88acd068a2964176815b055e2e546bd43ab8002240445d43a5800222c428887c3148a1de4745834b14c209d4170cc1d119109d63bc826791ba23fc113c4cf044d080e1ab835502ce080a127c3ed0a89089e33b85e507a2137c5f042039836369c673400b991a196c26a8d930b722012000c00b010e080c41088990efe00040b882268003002c04382031042021c00588bf01860004105c8d30f8e0e04481883a8407021c0058203117e00044698171049e082c4ff8daf1199093e043800b0002234c748865a8407002c043800111a607564c187c68017002c0ea863305c20c6c1278a6901e90756043824f0016030c04d829700020c6c21b835101de09d4229842b0f6e1c5c133817103aa0a741458a1b139e19cc5f385910dc21c4c19684c70466091412084a116b6036c15782d503ce080c2b2883284070d440778679040617d42cf8acd060a15943df41d584ce05c40058275049e0a5c18d8351117619ec33c851505c2114c07780ed03a9099e13a800b079a0e92101c6790cf63a744d0820309620eac176420385aa3a7410182050cf2179433d83f904ce12a428f83d102be0f8c1d5cae306060eaa254caed0d9d0fe62f285bb07a10f3604d87b7044e0fdc1fc84a8840b0abc10282d483ab114c07787611d3a0b540f281d5060a0c0c1d5849915c5075656681d50b3e17d21d2c00b05c209d400580c301f2036c229824f052e0c6c4c2835101de0b5474e81e50ec22b340ea83cd14fe17d433c41d585da2b3433d86790962057c1d581d50a3d09d6127800b01860c6c0778275133e1eec14e828b105e2abc33c830505d60bb42cf815b07a20abc62c8c7684eb0c6c127808704ea0d4c0b8816d02ce002c061809b16961dac442829d14360a2c25a883113ce0c1412282410aca22dc4b388b913520e9213ac4af11021d9c13a44af895e002c6078bf9044d13b63238624895f0c6c4cf88850ed609d6113800a84cf0abc16a82050406185a113c0c3010e089a127c0010016245441c87c500020c6c6d48802844f0a741ae828b04721afc6a28a288363103c29a41998c122b14299400b8016) (ReplayFast.packedGroup 6 0x8040ed88ef0d122e3c38280f718110ede42884a9108a12fc2928751108220f442986270c7200743c68dd118ae34bc26385ab0a12173c2a9862f076e301c336823907950ede25f8ac7164205a41db462f82de00f429a808d0401142669783730b9d12a62c888090a121fb21d7c44d08a20ebc254461b817236f2306c8ad0e2116460e28e270b21180e1458ae50bff18fc145809b12be309c32883df0eca0c222fcc56f109d164e2588a108497026c12542dd850e007c4de82dd0cda164c0d280a715f9171e04d862b102916ee2cb87ec812318bc048456f858215bc3e745a18bce35da2cdc03f1a29165e2dc8b8c8b2323dc411456f8ade0adc404456f838a0a6c145855f9046148e71387ae8a1337744a044ef84ca097449a44c78c7616a432744af8dd61c121e2c1710789126e19084998c7201043138a430cda0d540cf85ff0c6911960a38c6488bb276c64b8aae87fb0c3c3c343b189ce361a198c3011a5a084c198432d82be1e8217ec041115200043d242a58b5601ca143c32705b608fc336422388ee0e42039c0730ca108161e383cf0b8d074e3358671047232aa00cc0f901fa006406580ab015218920aac1710a6205445fc8c0f0d461b8c329863f0659048e0918071056e02bc6ad880082470bf44c0407182aa01c40e98ddd0626048c17e80d308a232141f5849908c9074e03886d90a4a0ad415982b101a610dc3fc87870fda200c3f787f30f921fac315863f098e19442d485b106122f645fe843109422ffc22e8c47038e156c1b6837514621fc2091c487126101c615a82b3056205540388ddd093501c6091815505fa034c228844d08ea0fac15a82b106fe12641e48ad100e2356c6fa831b12821e1c48087fa80e30ad415982fd0562034c15283fd03a60a1c0ce89a100e202741024155868a386c4d0872c82470ad415b82b305fa034c228844d093a0ec409181551c02386a0aac2b1056a0bf40698451056e113424e83b1095e048e17e80d31bba356c1898155093204e409f8223159a048c1e788fb1732005c49f8a6d042a179c4a844af856a0acc24dc7ed0f92126c2578c27100512be3c387fb10061fac5ed8bfd098212e45ec8b4c8937131c40142fd89ce12d426984e509360bf418984af098f194c31f87ea895f1df43918c3a8937139448c81b309a6139c25a83d10b422b3453d895f127d1196091813c850f0d2c18d816505620a1c46e83570ea50a1e1438ddd069a0ad41588464850f0acc700415585660a1c15a82b108ca01e41a681551c0d126603a8016850f0adc15a80d3050e127449b42878a960ad406982b1050e152c228837d07a20474232ccd703390ff6152813e87f718ac50a43f9828e39621e6c3db0aa90e961fd8dc70bc10bce4968174844f06e424c82f281e703cc571415f8002089c007815f1c8e1f621b7c7b904070c640eb8e5f0cb5003e0af87a702be1f941fc88370c7e1d043e887d506de1f740b88357063e003c329865109722bbc1ae400f87fa003c101815f0fca0fe441b87db09361f2c1b787dd0faa1d040b88903016e0d5c18e831f08ca12341c887d30fc20f343ef838718de0e92232c63f19990dbe10184db08ca057c007820309120fe441b87e50c7e0d5c0b28d7d0e860dba232c3f9106e057c10184db0fca08541fc8837063e0c7418d800f040612240af849b0f961f846a081c90382240c3a180b908ca2bca24dc2b7001d0ff60af87e50406003c1fc88370c7e0adc3e589031a36194a1fcc15f0e862e7c11343ab980619e2101c0010fb2057e160800e826f023407281750a6a1ad425087190a15003e00088a5044e003c72287c2801f089c00787c3119e296441b863f1d29003e46782270fc60acc00088a506a203bc3e1800f02be22ec0b8813706ad057e26d827d0ef2057c1d5818d084e23fc54686750a1e2a546cf415f955e1de433c867b0756179428a8d9f01da080a09bc2270fc61f0c52c8837063e0c7418d82b3103a18fc2fd8001114a22443bc87770cf219ec2f285eb120602dc1fe88bb0ca612d409b83f900fd04de28d815f02b2367c02d813687fb19e42f5867b0756136c46e8aaf0a2a01545bd400f8fc6000400788bb02e20d5c11387e314b220dc18f831d0002003c45d85fb11221de43bb8e6907f302041d2c8e316f90e060f387f4801f114c4528381074a003c1c943c588162ac464f400f8bce1de42888d2504e6003c6cf43a58a222a0c1398a5e8703385c452422790020b043e4421f8df218f4499420b839234da102c21f00aa01fa08ec51b0239080e10281ec83ab0e3458b4167827a024c09c4087979e27442da87fe800f12d46ae4001810e001c0b3882107f222fc06180010415059e04380070002234c003808707f2075445f4001810e001c00087e7010e001c43388990efe0e92000c007010e1f1c433878111321dfc00081f1056620845728355044e188414582590406059c0b688051076238c42b89ed0ca208cc1a181bb0b46244403f436f95e20eaa170c23706a9093e03f8a610be219e2007c41b0bce15dc6e7867d0c1a1bdc127400786de0b841b7800f000e0f141c043e38ff60c640eb865b0cba13546054381922a0e021e2c305068a03d21c0c3f910610dbe1b7800f0186001c50d84b5122a197453487ac86df003c003898707020c6448a87ea862f12f450142278002))) (q (q (ReplayFast.packedGroup 6 0x1d7c012899901c500be036807700ea1df401a82b50e9601744a1848b051600bc00a8031053a02dc08881890e7d017616e803580ee01d403680350066005401888df1d3a1e04157831b065e2504020862701d201743be847109ea290a02ec0e9006200cc74e8015055e0cbc4a0807700ea01b401a80d714e200044a1846f08e611c40ce8521078e12b41ff805d14ea1cfa074c0150e7e03a43be806d00ee01d400a803100660abc197894101ae29c400089911285035e01880331d3a1e0400a82af065e25040208627005e007406b848b0e7e06244c540e9806200cc74e8781002a0abc19789410082189c18d875f004a18e407480ef003a0afc292887b0e8503a601880331d3a1e0400a82af065e25043b4831b0eae29c40748498873706ec59b40e9806200cc74e8781055e0c6c31c8015065e250402086270cda17643378503132e00043ab875f14aa141c0cf40d7802a0c144d340498092212c15d80d68093012446280e907360f2c1db87de87970afc06b439b80922314641883301d2206445082dd8c7e1642129c29b0c420fcc329423d89520d72024c0d701de012445b823d0ffa0c0c16e8177118e32344aa825314ae01ea16eccd3047b08f44194253879e117211ec23d118e012445b87fd04a60b742dc85c107950b7602488b70ffa26fc3df4253809222dc3fe88e70f7d08f6074881906421914145809b10be1dbc48182dd11ed035e11e88c501ae094c450423d8f7e1ff411e80e91032035c024839a81af1ff43ce80e91032030c06b87be8737222442f85fe84a71ff472287be80fb0c842bd404984a61e7415d80e91032191c03e809b07362314129879d0a4a212c024801c8c8f094c360457b8c8a0b7228ec47508d9142620782650c15094e129857b1189094e12980e91032147428482b90c8e0a8a284c0e91032030c2844601861e365228ec25310960004284ce6d11410e6e46085ab01d220643ef8dff00e5094e129857b118a0e6c28e88a084a7155c2bd88c50736228407487bf04a606ec6ff87fd0fbe0c642848279141239e449145098af623143df80e910321ff418c81c1039237fc03e88c11112217c3b7884b138e14243ce817112022df430d82390d0a33ec34a83f902a233040234509873622842bd8509118915ee03e88c10f7e1ff44f1863f047914763df85a3048e1ff21cdc07d1182242c074881900fa230465788c50d061aac28e81c103922e3c444885f0ede0e6c2aa865518d50e6e3df88c5086e03a440c809b0a4a19941cd831103761ff46ff87df04f2282403e82531182222442f87710ede154c36785b907a215ec4198601059a1e72367c7bf086e03a440c809b0a4a19945e5839a8c03026c3228bb9177a2ec421a8b3102de180228ec07d11822e3c2ad83770a391aae074881900fa230465788c50f7e10dc341809b0a4a19941cd831101861e745a180e91bfe0b343ef46838f7e25f4341884b0d561b0615f879c8d5703a43ce88c700fa1494024468381d2206403e88c10f7e0004061884b0d0625f44624683897e2ada21ac68d086a24d2339c25f06a6281466084b902a224d231ac0c50ce6008c15140d781ae240c419451d81d22064444885f0ede2e442ad86f906f232a221ac20b17210eb610586f883a733840e9860684a703a440c8c8310660a2c390407d84a61f7c074881900fa241c419407d8f7e0eb403e884b153e01f4197884a875b01f442587bf03160eb43df433f867e14721c1c5bf0b6e3a82129c07d0572212a09bcd2d0662084c093822c81ef026c21a40e38af2038a03ec0e910320d44292809b00fa199400e879d01ee240203ec0e9103217ec04d888910be1dbc341879d000205c430d88a106ae0d7411c87bf070620cc1458bdb0c6a231431f825302ea021407e807d026d1a0e3df838301d2206441988f71bfe0afc3ef463589ce05743fe401b853a0a34151817101f203fc1ab835d029a021400d8e5681d30ac407443cb88ba0f42182c00102ed03a642580e90c6a1efa074c7bf07961ff2024c7df1182098c40c87bf0c8e23dc0fd883303b20d1418289ad055e2b346e280e9009223b2323cdff0fbd0f2e18983ca8c6b034c06688a100021e722cac301066204ea2c8c9030516194c04d890e8a1319842848873091e16446538c930ff914263fe85c10a12164606787be8a130e5c6c244a986aa07ec1008147048231921e5c77111f90ede40c8dff05360a8c63689b1016e344a11ec0d7106503de19088330646186c000809b1112217c3b780f711821efc11e86ab118a18e40cf8a55184e16c418484a10cd6177c0ab872a847b1dbc42f88890f7e03dc460832110660c6c30d8001114205e44628977060a139c08f85950cc105e631c8d810416341207bc1190c3603dc0abc20b1a0d03de5b0835719e20d52060c59110120ad407b88510952211425f8751108220f43c681570c3e18ec31e8d5d1ba21104060817881ef1fb442884a9108a29cc42885ab10a216a411e85b101ed08f62548c57108903de07b89410b22202418980cd12d903de1db8665095221144288751108220f43c684bf1ba2173c2a9862f047a0f2c13682010a12104c5af8701171e1a7407b84fa8a1314d40b4850887971b5436d869d0e0e05a4604423d897e37441e58235046e08f2284c52f0a6a03dc5c78a071a310f2e3178dd103f6) (ReplayFast.packedGroup 6 0x65c00e417f82fe00720c0c1810039060e0c1801c8a1b143400e44cf899e0072266c4cd0039132e265801c832b065400e447388e6007223fc47f0039125624a801c8a7314e400e45378a7a007220ec41d0039109e213801c8a2b14ec00e442388460072210c4210039144e29b801c8a23144c00e450f8a2a0072283c50f00391386288801c8837106c00e44d789ae007226fc4df0039137626e801c882f105c00e44db89b600720c4c189003906360c6801c89b3138400e448b89160072244c4d9003911f623e801c890f122400e418f831e00721fac48700390f8e2f4833d0c8d0b4e1f182d30faa0b0c3c982bd1082000443e850707e90b4e169879303e218cc16788410082057c44c43f590d20fdc1fa846380860e821f1c09b07390e9e40087ff0fee340c3f8439d87ee3552136c17117f2303c2be81710136303c5fc801b017e186c1ae89010472130425c8047043e1a2c1e188ef1a0e1c6c36d872f034609ac2f08061010a05d42b580fd08b2142a023cdf1097213040b88bf9181e0d74480801b043e19cc67380bf0d2e011c1fc41d7897213040b88bf9181e186c2c5826d104a075c10f426d813618fc14588f717820eb2111c839120e1f9210ec507044618da0ebc61b02ad072e12381d71c1504de7398838803b007410e406981121b5c2f1826c80c703f42c8806900c20fe41ab826c803b007445d870303961f7415b8907102d0076031807110e2072c3ee83e30bfe22e42d0888510ba1dac319862906c204dc40b81c5151e2e942d185b10b52007410081fd04b2077430786170b96158c1c388ab1a9e1e6c6ac88ef093e18f41ce88bf0cd612842be439d8bfe22e42f28683083e0f4200ec1cb0fba018c4388137102e07142ad88f7106218a402183990f36158c231801c826f0ad42d08063039618cc314813710e21f741f185ff110a1dac3cd8043056221243738bfd117e18e46b983a7033e295424e85b1096a114c2288aeb06da0c941ce41378dc204dc40b46e1816e072c5b487dc80c7072c3ee8063016e04dc5b48816826f168406987bc80c71b8c45d86e100c60ac440b86e311761b8403181371062072c48387dc826f1fec2ff88b905020cbc17a8365026e1ef2031c79b0b422124031847511561bdc381c96310611bde31481cb0fba0f8c5fe8c27110a21743b5863f120e2f645ed8651102e1a7c2d886e70dfa22fc2818c4280c70f8c2d081cb0fba018c40b86e7117e0e9e1f183a70b411b9e2d081230f791b860e587dd0b420f8c24786e100c707142ad836d0896018c14d401d85760072371c5ff1172340c2d045ff92c620c410a83e28b43227c3de85a10bfe1b8615a88168bff3b8c16e83e28b43227c3cd89631062168448a88168b43227c3cd8001056221221c1c1dd0dda10a213dc27b04de01fa198c33d067d04de3fd830d026e0e0c19841cb83960ae4424416782ce168409c41cb83960afc3cd44af85ba17fa0e5c7fb0396000444f87bd095e205c1f1888510ba3b8430188308db316ac00082a5039207042aa861b0afa0f6c6a544af9ab61fea208c3d506f612bc2084595848a1782138c2710bea088408d85948dab07c40af41b38366005a1cac0e90ced04461ca81108397072c54446d389ce1962367c5cb18cd028607483950cf202842f645c38ac22b321f1c8bd07c61ef2058c30f0c0202c22ccc8350b32170a090c2170be604822e1c9510f8217cc2e145998b32197427184d115ed003e0078c68867f003c19f4137801e04da2cac00f0b290cc60078330849f003c12746c1801e2c92355c00f1c5d15c600785708803003c2004683801e39a20a9c00f02a5191e0078d2c8beb003c4704271801e09c204ac00f01290cde00783368be3003c37b45ed801e29822f4c00f14d5179e00789948493003c1244277801e09da2d0c00f12e10cce007833280ff003c03f4591805227222c4c501178e14c22becc270c3626c432986570536005431e8dde802f003c00b45778c4e01022b0c561141501262d080488aeb3974024424f849e01221c0c381009115ce5fb80488ae3275c02445518ac235ea2a6cd1f0091152e55a804885570aac02445219ac20122283ca0f009112a64b3804888e3348c024445d95ea01221ffca9100910fce4b08048871f0e3c02443e98bd201221e5c5f100910f1e2f68048876f153402441e783ce01221cac57700910e4e2be804886c315842c4435f8aea01221a7c5610be904462b8804881d3179c02440d78ac2154203bc54b009101d62b0839480e315841c9406d8ae6012202ec3e907da112201ac3350cf100ce25d8442806307ec04281fc805f1b4c09f40258aae008c2aa4015817e31ea007c035001e0ac43a582b90049003e00a8941006a00c40078015005d00c64d380010e760ad415f80250e9500be39f8e450e8d00964838742801f00d43be800f0ea60ac43a5828b0c7e00cc00a8031055e0c6c1b0835f06761e0414e8a55016e12d4494873e801f1df401a82d700ee01d40368033002a00c41a8802f14e200044a1800f0ef200943a582af069e01c439f4025802a29c4012805d1511009601a87570ebe1494301400f802a18cc0208737005e29c401a82b7001e1d2c3ab875f004a313a02ec90106362682017c77d056a1d2c01a863f002a00bc54488f700ba0afc3a1405d85162fbc14e809b0eae)) (q (ReplayFast.packedGroup 6 0x1f4454426d824a204c3fb88f705160a7442c866506de12bc613826c86df04944098bdb0172007c3dc88a70e2a05742928d8302e20dbc1ab42038f720494409882d0516026c3b1885913be02ac312863f0406229a0ebc1d70d9f0afc3cb41d78b060494409882d0fee09f447b828b053a17ec39d87530c2e15ac202841902e214d459a81d70e290dbe092881301361d8c42c831b063a08a434286cf0cf106763fb819d06dd1c5609288130fee12d4453828b01361d8c42c87b90632363c32f85a30b82155459a83db093e132438987150416146405584ec833b0494409882d0516228c04d876310b218fc4af88e917de1dd43b2819c8eeb20b4451812510260a2c04d885911d2257c1ef863f19ca0a7447b877516fa1dde3b283088eeb007c0928813105a0a2c04d876310b21e5c15f87d9037a375a3b8c18d00fd1dbe2838394824b04943fb476d8b0626da3adc64513c504963ad85a3024a2d8c4534125856221143dc8aad105a0adc45282b30fb21d6c31f865307be1db425a85a30b52269c4168bd90ec6216415a8797022a2f6c5fe81650ce60d7424f825902491db6416863f0ca612d445189ff02ca0ad408a476b863e31fa3b4cc2704cd1d9e1a6850f0cf51d86074854c8eb70dbc55688e910590dbe1b788a68eb315dc52141978bce184a0c1c183032e01fa39dc49f06a2228c3ad83210eb21ee445384d50e751d6e45188a90eb61d7e1ca84a91a12141a3adc7f70516026c451876310b21d6c0b8829d05360d7405c80bf038a070469d820b17b61c2c36b808502ea151c07e8aa300c51d6e3ad84cf0f711d6e42c87b902ba180c453473b914e1cec32c88a68eb318e4422819f0ca60f7c31c86270ec621641ab8355011219b45e3858d047619ca387c4c90ac21c3a3abc4e108d10bde17b818f06c91d4e2df85b7166915ae2c1856a8e9f138433d474b809608223a3c5e70fed1d0e04d820b051e1894055829c8e7f1fdc39f884506422ab4416473f908a216439f8499114d059e08f81668e7f14944b2473b8b7a1fda39bc3e90c211cbe1bd86eb04210526521835506ae12840a482610ce5163e12c85e706aa143c2c7468d890e18da169c0830d19087e169821e875b0b4c1d6406985a601a2257c2d3095d1b6616986d882f30b4c0bc443585a610d211ec2d30479038e16980e280370b4c00d472d85a634f2306c2d30c1913be16984ee8c070b4c301446585a61192391c2d316bd173e16985ce8e3f0b4c477400985a6002220ac2d308291c5e1698cec82830b4c0a045e385a6178a1dec2d307791c4616989168e170b4c471470785a62aea381c2d319551bfe16989588dfb0b4c55f440785a6101a37cc2d31aad09a616982688def0b4c6ce46f585a636e2373c2d31b011b8e1698d7e8dc30b4c59d46db85a632b2353c2d312651a8e1698cfa8d3f0b4c623469d85a61a9a348c2d3187d1a361698bc48d170b4c5b0467385a624d2184c2d30611191e1698ba08afb0b4c5bc43c385a60f0a2b0c2d30de91466169868a87170b4c37e426785a61bfa124c2d30d2108be16986a284530b4c34f406b85a601aa10cc2d30d39084616986f883730b4c34641a985a62aca0cec2d315dd051616989e682630b4c48d412d9bc62292094c41b0a75027621183b4800f03341ce848305661f3c4a085f3039e033405b84370252027410c8851037210dc0038114824b073c18984f1183d027604e87cf062604c4092856f109e23cc0604125825a04a44a081cf062605fc0c6807f042208a412c85e70be209241db8679109a214c2e98606813b25040e78313019a0514423822f0262049404e850d09650276092812d026212cc0ac819d013a06a2117c7cf1282073c066843704ce086406081b8843317cc10c822e84cf1f3c4a085f3019a133c2b78115109d08be3258b0a828b0b4c066878d08561f3c4a085f3034220f405b8437028a0adc42780c1088a133c1bc811502ca05fc0c680f901fe01fc01e8233188d051624f81290f9e25042f981cf034220f4066878d0ea20c4c05b84370c9608643308b0b0b7a05940a2884c83730adc427414585a610ac50380f9088a0f6c06f80e106f2099c47780ff0ba200f434f4129928217cc41181cf03420c4c05b85a30252211c117849f03720514169842b107a1d4431f85a90b6215bc427862b088a0de41c5422f8b4625040e78313045d04a62d18941039e0c4c2be884d025208be1db85610a9e28341e841299282073c18983b70ac208ac11785e7025204cc28c84b28afb168c2be85ab10a115f62be8940890703341ce800114e2073c24187a304322602241c4830b4603340008a710be623a43c5448385660adc241457d839e08644ad44838002033421b87a10f0a120c12c8a710be6073c189835d02ca04540dcc133037208ba241c0cd000229c40e7831309050e763c380010fd90b4e169839d11210b4e169857c8bff106c26b853c8bd30e3c695409f8a7e027c29e45a189c209ca1cec5710c520e722bec2b7101d15ae210861688d713842354549891219720e9cb9703a5003e1a8800e87ef0fdc55d42878c8a0a1a2a3c02b180115163188dd281e70d140794525891239820cec52503391276292849c8a3f149428f401d8a8e00722a0c5410039150e2a2801c8a7f150c00e453d8a7e007229dc5490039064e0c9801c832f) (q (ReplayFast.packedGroup 6 0x1d1406c8103036600ec48387eb038a1fbc3a287a918da155c14d82a306f20ddc2d18ad9087e1c941b785b31006162c53480130cbd036610181b3007607141cb8105038a1fbc3a280d8840706cc01d87ed038a1fbc3a28001040631b45fe8103053610440218b1d051a2b6412d80691cb61a8a101c7ed00021fdc01d81b3052e241c3f581c5186a32243f98a37175e00f43d483b10556168c101403b83661d141d38787054e1fc41708803184e186c01d89e3054a16ac31e81c10dc6155201dc2350fda06cc1d38787073a0a9c3f882e1100600ec40283450fde1d1404d861b02ae1cac61387c90ffe018c0bc8e9d04d613141c080e908ce0e42262c5651a7633d20bcc1d90aca079a031c6870bc100ee3f787450136186c0ab872b0e261b5c6138639198a067c52a81790b62131425084a30cd6372452185df0bc61a2c2a2835d00760214312828d00c50ffe2398448854f0a9c40182e1874e0e743fb823513221ea2153c397074e0e743c387c90fda06cc3f787450db21ffc2c1861b02ae0b840f3826b054e0d5418d832309522012153c7ef04b208e4480849908420ffc402426b8dae0e9c3c387ed0e8a178c1ae835704d60c6c04282a685c3026c30d81570e56309c1cb86d9020607240e086850d8e0b842b285cb0d0e178c2f0835d033e05e412c85a308421842343c24504760d52170c1e104820b822bfc3890aa3158c2b3824303c1101e30d8547051a34721d3c2bf0f910bce674879d142508d63e482350fee0afc1ce42358f9208d415f8786846b0e9c0d987eb05161fb43f7874505e60a7405c8bdb11ee07040b6831b06420c7440280b505b619ec283808682db2f6c145829d017202fc0d2864906ae0d540b686a30d0e08d2179c1b30fd60a2c3f687ef0e8a05c4203829d06ba201405c8bdb06ae23dc18d831d016a1d14179870a874f06cc3f5828b0fde1d14401863f074e1fac3f78602874f0a6c0e0829d0ca6222c26084b90ed10a9e5ba80fc836706cc15342ab986a2df43f642a7854e1fdc3f483a7055511be1a28550874f26743d44311884214f2155c7e905661ea415582a70fee1fa40d9891885571f243f6821d10060a9c3fb87e90fde1d143d483d902461fac40286450642189c24d86510cda35cc52a85d907be0522153c7e9056a0e720cdc4f90c86066c6e487530b121bf210ec7fb043a03bc1d3839c843b1fdc10e88110fd108762bf87c9043a20041558d030ffd087618887f10ff2200415587ff043a01b43ef421d854e1fec02181c5043a200c1c3839f06e20dd43f78745054602e439f431190020aac3ff82a70ff62cac23b86370fe211742c080710f9211bc1d3804301b6331c3f642ab90022dcc3fd87dd0f922004407821d90221fa43fd83a701de0e743fb87a9125e139c188865880db01b410e82aa90230adc400457f858220021d3c2bd10010a9e40082bd0ff603bc40087ed073a01043ee87f7100a1f242438637054e1ffc1d3806d0afe010c038826d0ff20e1c1cf87a906da136c22442a7854e20043f687fb0fba1f24407c2b70fe71fcc40142a790021fb43fd80ef073a1fdc24387dd0f9212242a482db16da0a9c3f447fd88162d14562852e8ff71e1c16188008feb134422447f399f21fa23efc80500822dca188cb6d0f921e1c3ee87ed06221ea23eec0410daa20123ebc47308d11f562d485b107591efe3f182b9109e1efc3d0804102be23423dfc2bf0fc51ef65a887c48f6f15e433942d98d9a099a11ac23505b2188416f47b590260c14410428785160c843228577080e19bc143871088d711fc235479d8486151a3cdc34300fd16163228321184115ee47b857b120515a6244866085bb0b7445185691c9e232a2b4c5690c7e16122b4c77310c215a435382dd0dce194c37584c10f361d0c2ad479b88220dea353c653098219442d487470e861a9a3abc4730ead064e24584db18bd06060c9818100fd15a643087ff0f8212bc2b442dd8b0a1e6c16e88ca8f371f043ff83190f36021c32d479b8ffe0c646e04795868a37123c9c43706091e062f6867a8e9f13843be85ed0e9d1df60c9842300391de626c865c8eeb0fd4210853a84e31f043ff82711069030606087ae8ec31bbc10847538ea614c23afc58d0bbd1d4e045852e85a713f40ba40fb81f20b4c07d474780e616a414d855b1966087a39fc1c500e616a404d838719d213dc0ee871e8d4b029407286b30d4a032a39dc4c7185a155462b83770e3d1c560e38b1a8c5b377400b45599b5e3a3432d447d8842062424a853a88e30ac4429441180460084151436f915a369c3298a5d0cae26c431d83dd075a0a6a16dc4890cb109b6270847d08d1080e2ac84110c1501f6416807d024a204c10189070fb1080e367820311460494409876310b22f6c47b861b04da0c7405ac20b0bc602d40dc426d824a204c30d88f70ec621641aa835704be082c2f141a585160b6c1aa835711ee240c30d8235034a178c00f868884070494409876310b2080c1368407115109b61b787970ebe1fdc13687530ec21f621b7c2bf0fb209b6092862c8407080c45480e90cee141c0748471049e109c3a387f70ea6184a101c3510e7d075e33c84270bd906762f282730a1e065a03ec125102620b4483819d024a204c416828b01361d8c42c87d9053a23dc00f81c10fee075c436820304da) (ReplayFast.packedGroup 6 0xea091c783005e1e94091879706a200ec24186b88a8f328c01d44ff8a1a14fa279c03b09e630dc32e44f389b21e0a0cec19d0075138e474820e895b1e3c01d8783095e26ea233cb2300750e5619d86790b96284a1a9ca95007505de270867c82e713841ca402f8e721e3c0bb846702e61e8c1a9878b06420a1c3c484ad0f06139c0698b3f06ae1e640b28a35005d12b63c7873906a61e2c143878902e62ccc3d1435382e61e8c59c817682e718e423387390f1e323c329819f0f0600ec0b983531a8e0d5a1a9c57706a614a43374173898215dc1aa835d02e614a438b858d1af1119e23387a3007618e439c878f09321e0c6a385770e2219ba24cc6391ae60c8c24c4467960605dc21b84e30f3e2e9c3c5803b14d212b41fa846719a21e42271c1770b7a0b6a26ec4a1061112b62448569197e168c2dc83d1091b15541b687f48477182c11d8604890b18a42b143c588420f12185c16503020d5c2f5830a88ef174c205840f081210fc23b8d670ce219ac0ef861f0c821c0c2b1838b006e31f223bc5d30816103c27e85010d390bd614082f506c9117626782fe88531aac01d441d8f32000444e43cb82be1e1217fc3cb09ba0bfa1e5cc3b09b2358a01bc4ff006d03660b280d8878b060400e437589822ed21accdc90ea608a2136c0e50b221adc0ee86f10851094603688210c6601042f0414798ae051a036c06d1625093e318838706b225120ebc5f5007501b615e806c81db16ac279406d80da18cc40480010daa204c0768487091a0f1440640ed81da18cc40486d500da0f1403680ed072e18cc40486d5000218dc2c3881b1bde12b42a587cb102609440eb86790a1e2d541e5824f09ae107429d82f70f5501b631982c30f1216bc161837504da1f2c319803b08ba1304036445d92be24ac41b406d80da03b4161878906ea09b415e880902e211dc01d84b90f561aac403880b0e922f6c5ec8c270ce50dd616184e30f1101b658982bd1012117440a80011026121c246880d101218cc0af8001102601b44058043070e05c423b80fd19d20e7c0ee81df06ea1a7a23bc081081a17b4496853288bb11dc242881300021e22136c78904da121c307426d8f12180413643ab850200ea136c0ed072e204c22e807104da20541c38631007606740eb8b5509ae106c2a383aa83af141c265809f813e1e020cec5e503ae0672271c81f09c6180440984871a060b6c64386758b6a1cca271c4e3101a03b4246860f9026180600085e1857a2022271c81f09c6204c00088090b8b254c01d45af859e1b5440444e380da0e5c038881f09c616bc6d885bd8b7a00ea2d7cb550bca058433c84771c610f1640d8def0789138e27186590b3b170401d457b8c0200ea2a8c2f50075151e29e819d0a1e19d42838b550b7e065a0cec5b7033903b6486880d1312206c076881f0a3f16ac28dc7ab00761aac4748806895b336c40442518cf60c6c60e40ed81da0b0c3c482510cb209562dc803a84a30af440480011026139c3d540ed8c660af4404804105861e240008813101a20844c484ad069e01e412882550cf603b474c851b16a903b628b80ed055d12b631982bd1012010416187890002204c41086770a3e2d542568ca70cba125c06a451f92d6146e271844880f701ec01d41ed83da00ea27dc4bf1ba232f439d44b1861e00ea230c5590f8d10c617a830f1071022e01f83a1011603f2070c3870a8a118421880e10ce5119e3cb84730f3110ce2198534887f13e46524433894214ca1f1c16b02e608a21d8c15106ad0ebe31483870ac6090c33385510a8e1b2c219806b08be053c6e943a7896e11021cec441085e10b438f4381848a23e217cc24103c105862f2816104e50bde0bf877085c327f432f42ab8df22882153c5fb1296160c30742778c72067c2d485b1053629543a18765042106c60b981b081e7330c079426b878e19fa11ac63f0d4d08760b484fa840b131c32785b104cd058633c81610a3d06460c882890145080e074867e8367070438f41af8c7618f41084147885e05160d785ce81eb181c07a860481b313d42a0403b81b200ec15887e905761e1c06182b916d21f22082c2191a91036606c87e9056200ea06cc0d9020a201401d831b065e1fac145809b0fde1d142bd41058fee05140828802828b051406c88050e8a1f2472188f70f52040c3f586390fde1d14353803b05ee0aec12c8b1d0f0d03d6046826881b305140a380d900760cec3fb81b30fd6080c17c80f483671f240d9803b0b3a25720d9c7ff1b4606cc2e28db08367127c145809b0fde1d14401863f053a19442d785a7042223dc4cc8db6828f00ec15c803b028e1fac0d98203900603643ff8e431ad106ce17c8c8c828f051472188f6828b0ae401d4105807625fc3d440f38e42114206cc7f701e600ec6a68da3007603643d483d310060f8c3f5863f0516026c3f78745053a19442d48625015623dc4af84a3075903ce3fb810500760cec33d85070a2e087406c88030a3609dc2588a510c6603cc3f5828b0c7e240c66c80b7075e0aec24e40f3867619ec1f1822701e5041610280d9807617ec4ae85e501b236c42d18a8f05721f2206cc0871b46138c32c408397fa1a8a01dc03b0fda06cc3f78745038a241c06c8c35146e33bc63689ff05363074208814701062b64120868b028903660d9803b038a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec4151829d184e18844f183550e7a0a3c10586d701121a2c24c82cb8bc60b2a1ebc4870f8618a4777845e810723dc0e181bd17b22f6c041430b91ae0c241eb8e9e836f374c3d9407b94d2012403d81b70cb90bfe14381a58c8a0c840d2425b82e21e0a127c627177107fe64787b6834f06ec6ed409d8002069a024c57108ee1ebc024830b0f55012623b87af00021e0c39e87b1115a012431a82ff072e093c0008579013a1a2434086850e0a1a4c02281ff04b60f8c114835702a207ba12dc25b1c1907fe13189ff03fe077c1f142ff8f6611dc3d780010f062ca4127c2bf0f4d02760de8cc8809311dc3d78437060a1f1c000878308ca1e9c02487b300e211ac12787ba809311dc3d78049086e0c143e3876700021e0c24a874f0f7601d4215848305fe01fc4fc8423013a1af429d42ff869617bc33d850705fe358c20b853a890705940c089ff069623643e0446588ee1ebc0008291857e1e0a024c46500921944310829b0e7a1ec44568657035f130c10581ae80931ec439e804905220dbc3d54291809211dc3d78437060a1f1c14b86530c7e120c3d64049890e1f0c32680490f5a0a44232c7ab08ee1ebc185c001056a1e0a148c6290516247a024c4770f5e10dc18287c7090611dc3d78437060a1f1c1a284bf096a121c3e180010f061ec439e82bf0f4e11943e08163061619ec024829088cb18a42618635097e000460e85a713fe098c1c0860d08ca318a241c34507b2120a36dc2b10f550a462838d62835b2ffc616829103ba06fc216855b07ba06b42d6c5b307861c9a23bc4770a4b0ae43d34477944a07c415887ab158227b20fbc6290ba6359c23b843f03be18244d5826503ee16942d686db07f219ca243c2c30f060af43d780010f720adc37d848704a20b0456086f70a4a350237dc7830f5e0b043d3806d16fe1f0237bc2c10f4e01b43e08cf90f890fbe2068c15163a08dc1f746f18136162437889d909f210fc12287530dfd1bc61088ad9013616241c58359075a2b5c565468d93b213e46e486fe879312d41e486531d35180e4d889048093106c0948543092a11fc24584f50f661eec3dc8305128a01243e3456b82ea0fba2acc31307a1118619782f481af1f1c06b88210c5a035c41088a9000211c206bc0d708c2234c433877f0b01035e43387c70ab2035c46943cf847227ec07f86bf007e1c2a17ec27d0ad5035e3018ed880db01b431983cf0ade01043e382fd079e15bc03686330082156416180d71c71160630d858081af18cc02087a501ae234c433877f1ab216060ab86e285fb0af415b82510b020b0c03686330ade010417e87e7090e07146a084db0f8d1606161806d0c661604167856f0d1a0bf2373c2b90fc917162e287c48dc71b9c6dd81ae81af0adc128406d85860adc1e7856f058218cc1e580d700da18cc46a40d7868a01240b1867b0852035a36cc7a30002229a362c07f0a1e1e02237c791000221b2113c2ed02b611ba06bc22701ad1b0620d83d0879f18cc1a884c482c30f3c0b044c5857a17e2208c2b90e81101e2dc87e08113026c0444355838a07040e4809b0cce0a3c56c86850dae1cac36383f701130d541ab8d3b011234e21fbc59505f215921ccc09b184e199c2ab855b05460a6c2d8836708220a340548ad90c1a1a1439589df0206018c50984c5090a15940a08399080e0d5c07e83f917fa0fda35dc3730b9d165e18d8482836f09540db4007800e1eba01dc597007518b6316803a862b0c5401d4281850200ea17ac2f5007510c6218803a832f065c01d4295852a00ea2c7c58f00750486090803a8397072c01d427b84f600ea007c00f007515362a6803a8d73282401d46b191e600ea355c9550075015e02b803a809b013401d46978d8200ea200c401007517ce2f9803a8d0f2b4c01d44f189e200ea33ecc25007519c6549803a812b025401d45e78bce00ea31bca8d0075183e53f803a8c0328f401d45bf934a00ea02ac05500750896112803a8443088401d4283850600ea137c26f0075086e10d803a842f085c01d427984f200ea116c22d0075016e02d803a80b3016401d422b845600ea118c231007516de2db803a862716fc01d41cf839e00ea13ec27d007509fe13f803a861b0c3401d4301860200ea10fc3130075069e25f84c7034e29cc32b8a5d0af2369c10f87230aa60de41c586970a6a0f8c022825b040117862f088428beb06ec64d45e191460004158884c8baf11fc29f45c188e6138429f45b985ba0acc40d43a785ba206a109c2130075032635880c8822f10b427c86430c4e19ac2eb8bcd0b120d645c783a70ea606e435d8021014e1a245ff81168b5f190437d459781a225bc00b458786d2159a18ac31516c6197426685968aef04ac3d7847d107d049609288128ac7390429943df8ca2323c329857907be19ca1f7c06b0d890c3e124870885031704187828107de2c8a058c0b100750c6618c803a8a97391401d4493805e1e321fec2c10f410c0e34a80450452383c51b40f381e61e34181849307fa326a249cae905621e22181c0f305721e32079c0f30f1600ec01787a5068a0c0c738412383761d2a079c1230f120a2c27987390f1e03cc3cb829d0f0602f447b803b063225543cf820b048f37c43b586f704be06e2079c1230f120a2c3c184e70076091c2d180f282bb057401d44838926) (ReplayFast.packedGroup 6 0x37e0368d8c81170e1c67482f3075e037c04542078ae60b520e5c305144220fa0dbc01909b205720d3c4d9003106863e780010fb1064e452807d1089052621b83050016006423e814908ba305c111418f84a220720c4c5e1074d060e4048dfd10a1058e06087ce82a70104427415188a20aa41b681a6829f1f8c0a6c06d080d050e3c281430dca0ac43e780010fb2246400c414b842e1cd2066c0cd0031052626c847c827b197426681318b76196a097c779003104660c4801881af393400c40d38702054407a40cf819e006204bc30d003101ee693813080b305bc6938a28808f17cc00c400b80f61f9c0698059104204bc429800b11a6025c03d886701ae05c4480840702320d7411c815519ca011a097c07b05721f9a005c0190632002c32e40d58a96006204bc07b0fce025c069c2bf0f49025e06980591042025c4f6829b0aae22a414585a30912013441d40d380f6025c3f380190572214c00088a901a60fd436981cb0b461232069c0591042034c05b89031db1034e18c84890376034c02d86b9027e04f4137815281a735d40e54097812e266a04cc4db0031025e46980591042219c25740898326006203dc01900b20264410407981a6006202cc05908e101be0c7801880b301244548001056a1e92025c429003101263168018804b0d44166893d0f95006603c801900921ee401280b10f8900960258ac1004a35a43e0404b85720062012c0190a4a01bc00c80490f720aec012804b01aa1142025c06f110e1eaa012c07b00961eb400c832f0c1e00943e380590c7201243dc8a9b0792358a03dc04b0f5a154400c404b8032012c2e240598f8a01243dc865b0cba16d474d404b8e7a1ec424387c3004a1f1c03c80358c4e0a2c13b40258f621cf4012806f0f56016401a80e90096006419a82bb057215441134035806a01e63d5806f8562006201ac0250f621cf401a80598f5a0164035c8f70c7e1d0c3714035806a006202cc5c50031012e00c833b00321b6c24387c3003212a433c85cb090a0e140b1812f1ac60cc420f828900961e9c02487b915822a3c2ad85a306da185c1b088f708ea0ed43d6809705e9012e00c80490f72016403587b302c604bc6b1804b00f201bc19f405980320a1403581630cf6145c1988d6300f61eb42a8831303da016410382308097160c23a8e99083226dc1dc804b00fd01ee16b802500321ec439e82c505021eac11a87c480d70cec00c402580320cf424387c3004a13843dd862b00921ee400c8d4d0a0e358c26b833b03061dd43d983950951009648e8018803f053c07e4019890e1f0c2b886290f5e01243dc87b1003e006404487c5004a0bec61387ad11d218fc2d185ab0b62194c3e084b506121284251849f17521f1c035816506ae0d7418d825902c6358c20d86130b9612142b2838503b21d5c0a6406b890e1f0c31480490f7217043ba81b70f7500960a487ad0b2e01243dc801f02921eb403d82b30f4e121c3e187af01121f143c1806b0ae218e46b980250b6216a400c86290f621cf45eb866f09ea2b243dd847308da0ab40a54149803e01ec15987a7090e1f0c3d780890f8a1e0c03585710c7235cc01285b10b5218a43d8873d0642052452a406b8f8e02243e280250b6216a42d584870f861ebc00c801f00921ee42b886290f621cf415987a70b861eb431f8bfd0ca62f6c5ec830900d60e9425084a3094a1b44242856517fe08341c281d905be1d5c18d814d8f760ce4157402581121f1447487ad002e085c0128acd0f8d009602487b90f5e007c04487c50ae2155c0dd88e90f5a180400b81a1016e01ec3c1855506da009400c87b10e7a18e46b9864f096a0f6c1ff87bb05661e9c611869f13e203e41bd86eb0bc5022632580490f72007c5a888f4803301243dc801f0032005c38e80890a9e3a6a044c7af003e01243dc808901a21e0c05b817101fe00643de87c50ae21ec439e86b10cc2127c2d185bd0aae1f040fc8c050d7e1752044c019003e1ef43e285f50551006600c878300f70ad400f40198f6201ec3d784870f86007c61380890c9a1b8c3568049052e15c4314873d02e2240400c8381029a0f7c38e40898f5e007c02487b90aae19440dd863f0f5a0bec33e8017142e34243c1407b803e15c452a86530f8e18fc3d682fb0b85007e24387c30ae218a43d787b10f56105c00f8c2700f61b8c6478dbb0d92099c1c586dd0e52096c52a89b10cae0a6c2d581c50111096e39e87b10b021e0c6dd8c8f0dc6012425a825b0c9a1a9c14ac7430205096e61383e30ae201243dc87b10e7a155c01285550ca2082c1b6872f0c3e0294225839708f20f5c3dd407b8f56007c613841700921ec403d825b0523155432b83db0611096e3d58417003e01ec24387c30f5e309c2b8862900921ec42d585b10612099c1c58a550c061b3436e87290732022604481c107ed01ee1f184870f8615c431480490f721cf431e8653096a128425186250532156c081836d0a8a112c23987ba803f1eac20b80490f721f1400f82db0b46167412a855513de358a00fc7c500f61ebc3d5825b0f821ec439e87ad120e240c47b82470f4e007c0e086890c360a4212dc0490f721f143d787b10e7a16f414a87ad120e0bfc3d387c70cb20b6c74d816306360afc12d8356882f02dc48187ad07c601ec3e243e385462b0414885710f5e)) (q (ReplayFast.packedGroup 6 0x1840ae8189020e2c9c08482bf049905865c7829f0ab62e1410841099722000413181fb146e348462b804506061a4c34c864704321b845c781db07c9008e0c98029018e006400080f302d6008c0ae81090312074408388ad0c6a091c34481c50fa1008e0638057032605ac030802900320c6400081a901e612d42978405002601f4071818917d2041c3318bab00461f3412381d10c6a1a22011c58b0cc62eac0de81c300460e72071c63702c20a0c34140238b16026c01183d50e3e10b45c7829901c6365c3e640e381c632e20b5c02900020afc079406180520004079801900c21dac15f8109838a0932030c16b0052006429884b502ba062466084b700c2000407988f71862191c34a82bf049a098c0848a368327027401480c715ba0674432877b107223dc3b588ad01c5015e063809d00ae064c01483051072002c27a8a4c80af0274063819309ea00a400c81a900ae0624139867b068a34c40ae4057805200040798057020f0afc3614057818e02740c98107005200640d4800101e607f40cc852b00ae188c220837915b238dc1ae40578052031c04e81930352000407980190632041c0cc84090a56026c33181b103fa13d41d881ff04be0d6c18d8245048219fc30385650b460f1c02b8d310cc1015e18c802903521e5402b41ff813610d41e081fe8333198c0d8801903fa13d429a816b033218242e58d5e83ff19cc21684a68333097c0dc86351c41041e01480190352000407985290a4e07fc0838263180a0c6c0cc41ff8be60d140cc8263057e1cd20fecbdd1756209405b84b5080106a63c9800a832700a40c981a90c6a22b400080f303a20afc36182470d122eac3e8852913fd07460e088f68353064c0148635115a1dec4328b09048d064e01488ad0ed623dc0c481930ef62194071819d8fca00046d2419380320c6435540c7805200043c482bf018d05ce3138a5a818f1f2c61788070052027440f8749101600043da876b0af22f641248173032606246f789ff183a0c6c0ce80c709ea14ac4da419d8a5a1b84304858d0c15031e3a482190d2608bc357880b0ffa0ba406386730b4a30b42ea872c818f10b43248b8f088212ac01080a7018d05ce3a480290af230bc403876b17b208bc38d8305013a207c0b981890327006424b86aa82e712f41dd826317d21024285860b07ba2a12080c1010015027601484bf194229744d88a79005200043c48ca1057e1f2c2d58029097e2eac3a4809c82af0c0400c410184262632014c029003102861518101053500a601487d9014204920aac8e90b6216a45ec876b03fd02864838ed680fb0d14307402980521b3a027c04f114a01b445182b704a233e455440298052002c077807d114a01b436a82b704a2228c1e58cf9009d01f66d9807c81173b5c00c4067890a09aa032c52909b900a600c80291dad013e00c8e53114d00a6020863306a20b5c0c94015813618fc1458bc08023026c325800100520da43aa836710b2343c4308015120205c41ae8259047200440278855079e27042ad855505320bc45e0864d02a9004618d886106d60da404d885b19aa116c00584f504060efc1b38011013607442c38c6d0b2a11ec0f0404f86ce026c23a802d0ab607442c3855518da06ec2e581d90b461f442c18611041210141d484ea805b11d41af85e9071e0fcc27a80db0a6603f42028a86805300540b88c0f0b01005600a83671a1e218401486210516194441285a3005a0a8c0dd8697003100b61b3804e8053005404d8bc10c7e28044124015802a309c14b80010c420a3414589b113c619441d385a30b6200a4184849f094200b4005839901d2163c309841b0ae900b604d82a3017e19444f184990eb219ac192802d17fa1a8c02fc027005607f2016c019005a10a43a6402d8136126415180bf0c3600040ab86a30e56178c3af835d010a040c07e808b0b2100a6310865113620a34613861b03920a645b581570352127c2508029001612643ac82cb0d1500a63108651038a168c14b89e3074e309c332835501d202840ce858f0c26106c5d640158136309c30d800105360054156861f0c7218f400582910382026c14b85b10b5606a41d38029005a017c03280670cce05cc22f843a855b309c32986510b621dda144c4e10015045e25b8116827f04fc00c4285861e104a12dc019085220da0f6c4d5003107ae2f3873700fd060622e801882ef18e45f540e789a6006206fc6d910a1027e03681530016027c12d80df0b4211fc2708d9f0836007429e818107da17ac30985f102ed037e06f806d02a6002c3df81f1013e07ac6cf841b1162096c142887706c233a40ec8a8f0b46185c0f685e70bda039c157428580ea027c03681eb1b3e106c12d81530016125414285eb03020f14094850f07ce223a142c06d02a6002c3df81c51aee28ba0f5c06d03d5096e14b806d109e054c00588b5065906360c68018813f01b40a9800b109e141c04f825b0f42000445284cb07ea0c4212dc06d02a6002c28384950efa1e0204fc06d02a6002c283825b114a132c142848b013d0a16036815300161dbc43b825b114a01c43ab8285109e2da4196428591620e1c0a9800b0996213c05b828509161e84196804319d60e7a142c4cb0899096e036825b10ed0a06267801884df0ccc17a425b80da2ca43df422780da185c309836107d1) (q (ReplayFast.packedGroup 6 0x1d043e887cb054a07040e486570ca2130c31d860c814701843e887d306e606ac1b18a210b52084415a87410fa21f2c2ad8655041501860308119067e02a424a84210a760074078819d0bce065c0ae89f9014601fa054c2b5015104261a983d0815304641a385a90b620d240e28553038e06fc4058749101a051c2e78109174602a425a864d0c4a171c14485d68693094c593880c868f155c0e28a2110190cfe15a833e868b07ec161433f886e062467c851e858704040b9807e84030ad4404406180c20ad40c74061813e0b0c03087e2833301fc0c2c199040105ee0c2817b00fe055c080433d826e183a19dc11f07a10ce60c5817d066b040403f42218b26150208dc11b044109b604c848b019e09b2120c59d0481089608f829100320ccc11282ee85e301e4052809908a20fd417840cb8386016c09f400d800a003406540fb81f62f1c07c433188e60a242ff8c5a865b062c03f422780fe179c113417382e60c62191c65b0cba323412a80d6863b055c1a18137068201fc0148a5500aa033c25a813e8633055c08d82ec8623063c313831b148613d42a1830f884e0cda186c5050a062b2412485b1079a08120cac19500390c16231852f071a13e43b0430381d2002a180c8470022205217dc043143d0a160af81a48103020402a8333092109ce04c847300de2d0409f4219805a0ae4428402d805210dc01682190ef6219440f80110f4618740088480814302845d2810284db0bc4135405d88e60172103c0410c660d4418d820684330354014403b900e1d343e681c5020500b6016803b005201e45a881d108a215b4330412180862ddc60a403b856600b401d802916a215a42d1848907ea354a01dc02d16a200ec01781710242327449241ef80f218641544121807600bc608857116a200ec01481ef005e01040b88c0f0c4e33543ed882f03ee22bc00b81210b7a134402641ef88ea07bc05b802f02e23274525403b807600a2016c2b505f60acc016802883df0aa41cd844e805b1e8c43c87e5005a0fd4052c07904e500b6432877b02e224041918325005a13f4299875d014a2df41308284814b0c9419180410c4e07dc131840f17162cb427b8716805b0104432877b005a07dc2b8402d91660c940b8804110f221943bd8627119600b40f78c231b5a09840528baf04d907be19283230082189c10c80eb0e0219a40f742fb856a1e8c17d8901072e010415a87a305661f9402182fb02e203f46b280a5005201e43198323064a0c8441c8601126e06ec24e8b1d08a6098438342fb80520bde03c81fb01320aa41cd845085e71144178c3eb027d03c614080f085d3067400542df82da069216dc2890fad0b5e144800a8597057c0d440f187da03c2162c11f13d50a7642681b710a10a665a889af10110a4602a801883d705fc0c681ea8443006411082ee850704a43ba837e84ef15bc060884e84e702642264271826e0692135c0cf0132112a02ec05d18b5097e0f0865c84a3172c27a800a849b074432e4223837a088a062c2a305360314146871e814701540514247823e055c09089408483016c118422383da2dc2098c1ed0261087e0bf807e841306341408542840716dc0cb420182ba069209dc3f50a72184c09d861683ff172c07180e883fb057403f413b86c203a200cc13b003104e609c801883f7087c00c41e1863200620bfc17f0031076e26f801882f705ec00c417d82fa006202ac055003104ce09980188317062c00c4185830a00620c3c18700310746273801880b7016c00c41c389ca00620dec4e90031047e08f80188237046c00c4127824e00620d8c6650bed002e33b800a835319ec00541a58cf2002a0cec50f001506661a3800a82e70d24005416d8696002a0b5c34d0015059e19a800a82bf0cec005415d8bd6002a0a0c5e5001503a6074800a826f0d1400540e19dda038208ec58906b104265d5839c820f189c13b40fb96d603ea075c6670d390396313866a81c718c450940c78c52159205fc3670e5d02d61d58270815f18e4336408d82e60102041c2b7015d02062588c5c80fb16e46fc4029860a00a2036c0291089019e2f0881a80c70bdc00c406199f22322008c01104b60044020800b120e057a02bc5070015006e075851108d9004603680570032000401480110ef6219403e801b016e0184269811d00c620e4180816680c700443bd8865003602fc0b8835d06ae08e418d861b0ed623dc0e080b50d460b74040817500fe13d454540618136015c008877b10ca006c05f817106ba0d5c11c831b0c36199400080610ed60a2c47b81c1016a082c35187130e321cac69f808d010a05d42b1843301fa13d422c8455099213b41e9806300ce0f4203ec01100ae006409b828b05ae01b402b801110ca1dec14e80bf01722f6c04188f704460704342816d0d661b1c18d831d03c2050435180b506ba020404282dd01fa039403e84210eda1b1203ec87907f612a2036c0010052002c03080d500221dec43281a480c30064008813700af000406a8028808b1e84036879e8047322443c40138052031c0c981a900ae006400080f30632018401188f703fa042425a84e909aa1d4c2978663143a101406282bf00fa01140c480e30025011600081070816098c0fd8201008a1a54349868503b6086203ec7cd00fa2eb2084c0290032000407988f703fa) (ReplayFast.packedGroup 6 0x4c2fd85ab056623a4403815702e60114080827b04e20cf406f834f101a155c0f383930245037e2058cc104a21812039c0131b4a04a40098009028204dc2dc827d028e01cc15f84371b321ce43c785a3020606ec37187430c7e037c3c54073886e01cc15f8d9880e701cc32b86510392130425c863b017e15520a3c5b904fa051c15f8d990e721e3c2d885a3046a1d1c3c581bb01bf055c06f8230828f0afc271413780da064c09b85a3039a16e413e88db059207ec3c5823100aa0d120a0c00900260afc0a084371b3216ac0398d0f0ca229f447481c90c7a18ec260878b017e25cc13841418b5604de650806c8253004c00482b30251039e0e180e707a104c632686a6825320242918086821b0acc40440df80aa0112043c851107a1d440358822809307c457040138026020c024401d8b3a0072041c1e10cb6333c32e40138092021c009800916fe012404180c983c2074433085a3151e07bc4044083809200240098751107a01b4041809d901207840988b528107071456b80c3172212f40b040138092004c06a806c8027012400982b501e5004e0418009086e004a043c1e10cb619740f6808681071e3402482b50106168c40481e10cc2088c19e89071045020e547880880930274094800100da020c02486331d09020e000806d0022063c03c81fb01060aa204ec0c90f0a0ad400480c90fca1e1404e87cb021a037c3e6410d8e821f4403540df826e055c06f811f05d9037e0ab80cf026e183c0bd80cb1759032604e80c90f460ad4432877b086e120440f40c9813a012406440d183f60344226848f08a20434065837e819304a404e84370012032401087888193002421b802110161d240648155100d0326067813707b205ec19e82ed0196047c5aa4021838a01cc2d485b1120a0a8c2ad8c8f051e00841b380c904cd0276094800901be01b404e88db056a083a06fc013056a037a094c00904ee1f3a074c2cf0f7d002600482cb0012057c0ce81d7013d028e101855881430574142409f80de025c1b2405789ae04a2005c2bd119d002604f80a300160024050801100ae0acc40f405781d2002c0508011013e10dc00482b31016146c2d185ab0b5216e417e8057101a18a403882db102a0e1c0ff830b04e2257c40340a1801202843d184ad1b3104260ab826c81d3002c00481f101420ff4008818f056e1efa054c1f10f7d027e005806d00020024050809f0275028615f8008813f0acc00087390f1e1e241b784bb098622b431a8c2703660312011c5ab004501160ab82c2804722b462085570cae06bc328400b827a011404c8023109a02a441f8331108e07fc005409b813620f4411828b0c7e0ab202bc0e90a99011600480230566252c426806d0c9617e44048183008a1e344d7883f0b06108417e86150b6e0c4c0ae8b7100ae082410f8542808b21342fc883d0ea215dc1b9865506c6156c3ea8a20804716ac474855e803b09545d6400b834a05b40b5807f084e006402b800a8033080c084400980121f3c00e878500221f2c0d0809900f21b94051809f17ca05442034009803a01143198019001201b401182d5013f02640fd8079089a0bc41fa853702fe06342ee81fd032d01860e280110f1e1ce40504023803a011400c800900da028c030809f027601b404c88cb103e07ec03c844d05520fd40dd8022827713cc3d1409f838a0b74008820a80c300740228019001201b402480610a3e0e9a030ccf905b9002621b800109e61e3c39c80df00c2027c3c481fb027605940bf818d00fe08cc080878b06ae0d7418f8261001104ee0258114813f07141294061800201843cf8437096a0a040ed83d102820b5c20e8a8506e611bc21082e90405018621b800109e6037c2d584e2803300640d381e116a6197c5b688088033011400e8851013e04ec40481fb003201b404c8079089a02a40a482f08033066403081bb028e20fc210801902fe063403f815d05bd00660fd8543033a015c2f38941008e13c42c983d100b600620a3c37300c206ec0fd883d0ea20aa405b814708890186593883f084201840bf818d00fe05740cb85a30aad01860cc843700c1066625a828103b603c41e8814105ae211c5428373107e108417481968277214404f801d0f1a011414b81c513da01b404c80a9107e155c2d188f7163a208c12c8157027605fc0c68334827718cc0cc847302760c042a1840508c60e1c18141998a7614fc213819d033102a604c877508420fd40bf818d0a7a01fc02b815d0406065c1898b70813f213467c880903f6027c036809900f2054204fc80903f635a40dd8007055101862918114808b00742fc80a900c20114036809f0132063c113c07903f6113417883f5029314dc0bf818d0bba089a054c1a709e62d4c008818e808b17e4054818f002201143d140a980c201b404c807903f60adc15484511bee176a022c01119f20112030c5f9086e000406f87a1008a0adc67c818e803b007403080a8814707842a4406180c200740518d1080c3007409e80ef052e071410583a7036e01844538b29029221e2105c263047904f642881e1027902a63f280a3834e097a00ec01d00da122c13580a506da018468783a680c3122c135809902320a0a00ec119086e01840518495003a062456180a8803b108400e853b033a015c0ed80f107a205040cb40a9856a)))) (q (q (ReplayFast.packedGroup 6 0x17400b8001003a33143f2401d89621224648801d0cbd010602085f880bb005c000805d011b3314016405d80ba023409e409b83c21224179408d8002023c10c4075903e12c42448c911866197a038c0010c4e16ac31c85d31ade034c5c9405d802e00666628000802f017415a807100321f2c0a7805d01de005c1fa839701ae00043a087d1086e067c0838287020609ac08c85a90b620a3c3e683ad06fa055c18e849f0c1e2eb2038c01900ea1f3a02ec01707ea00643c280750f9e004405287ca802f000400c80d7002e122c711805d19761f2a02ec0190002017400b87410fa20bfc03887cc80bb005c00c87cf012e011a00bc0191cee0064203814f0f0a1f4c00080d700ea1f3c71180110f961b9400b87db0fa210dc1c380e30bb2189c1858a54803700044748321011a29542d8806506ad005e239844900ba005c00d83eb039e179c1184075880e0eac06b800100321d043e8814f05621f2c01a8a6f013d01c608c8108808f04641364019857e101c00c858307ea108400082b9092605340a9827d01ae011c03a80110566205440580710ae101d620380d70572053400081530032011c2c183f5084209f441e884710d601c600086270c7201d41d9836d0ab615542d185a90b6218442e580af0aca19ac0d1850305b20be2023c2b30b060fd42108001092609f403880111c46011c049c80701ba036404640718b060fd4210800104fa20f43a88809013200d4411804782ae01c418d860f0126011c38640718002189c31c80af0cde172c27a854100c60794038409387ea34ac1d9850d1d31015e18080010c4e18e4405880d070e038c2ec830b0ca500fe40383211011006600082b9029a054c06b8627080e18e400c807703ce00fc02b83910222172c057866b063613d4157815b1c46150c25986c080af11cc02b83d1099613fa01fc40701ae0ae40a6800102a600640f3803f072204441f4806280e30d04074403f8032000413e863901460edc38640198002124c313827d0c7210dc03886670032024c15983010136004441e883f070e33a40718243007d026e00086270cce18e41808809101620346b9838701c600fe2e585d906162a642d185b10c2610141d0803f061a0382049c00108e6015c00d846909ea143407283d10b96080c28980a680330004313807104fa18e4051809b01da0c6c1a18341015e19bc03f85cb09ea109c0498197003203c425982e505ce1a1a076c09b0002124c159830101f20044076883e81f32034076cce901c607642e5806301d3084c12b409b82ca000421b809b0566037204dc0010926004404d40dd9012109440340a3800211cc00d846909ea145428680e50b96028c30940d7880e06dc000802d0dce0a72058cc550001012602480df00d902b615c806c8093101c0008029009202b43f285470f9501ce258854700e502b615c894b080e21444048b510b7a073411882a902661982024c083080e00040148049015a0ae4000885109260a642de80c305c102b615c8ae08093000401480490572252c203800110a220fc24985bd01860a9c15181e1015901261668048815b197c11181bb0b3e08aa055c0ab0107020c3f240ab800200a407485f8815306f407f40a788920f8462d408f8962152200fc6ed0de60e2c12486410a022e4a00ac06f01321dd2009c307052e0934092400d84960002004c16f007e1034047400180120ac40004009801202c400a8013000202a42d580d7197a057c00682fb081603b41b88605014e102c2d58169003e0482053c80b0e9213bc2e68134801b063c0548749101616ac27d8813101a32542d58c2d09f618fc1ba864f096a00340b48557038e15541b68d4b0526037407c80b70156112c31284750b8d007e0b4860b0a6607e400f400d8b5618fc32783750a1232f461684fb1ad2071c082800d04ba1744303871f047e091414982e3014e02b2082c16f0a5a08ec00640d78002005405040a9812e02a440d40a185721f2a022c22f0d41005600480b10002005467c804480d7049c1774045801202c40008015042a0ae421c4015802a071447b804502fa062c03f80a101ae20d2022c06b04fe0eac0228834802b101c2088015020a05f40c5807f02ba0ae413887cc820b0eac035c09702be0d9200ac01500d502a60af83ab06ca05f40c580a100fd009615e87be8027004c0f880250f122ba447b820e8027002405880010026025c01287970f121e3c39c80a900d61e2c0b380d701960bb4175811f04360f4206bc097067102a605b8903041d009615d8000802702c40008009015212fc012878512be32bc13c878b0026101a012c4bf06a200940c380950256257c65780b4815300040548785059e1e82058c0010562035c058881f020a071414d828b17d9041606b80b10dce0002058c0b10001035e00080d7114e207c15d87a316de1b9a080c0970af6323432e80ff83da2cd206bc001012e15ec64680d70cb9037e15c87d881530b3416887e280e7197432d81ed0ce9004e0b38551030a0d940d48159065900360828554800300040f08322800301cc00081290022207c1598012800304a40398001001205c4008801303e2037c16080a905661d2440585710c5204044038b7d06ae309c64786e317b634ec35686c91b760e2c3398729010a0fdc00680fe8203004461740df8252002403981710022) (ReplayFast.packedGroup 6 0x5e000800f0c4e001c18b8117006205a400b403f803a0ae43e6403d812e0cbc15c860f06320b140eb8241175900ee00e800b0dcd0076000800b086e00a400e803b013a214201dc01d007a00ec1588748807b0074158880a80770074005803b08620ac4403832f088d00ee000800f0c4e001c01881f7022e315c5dc8bbd007a191c01d81bf0d2210bc05d82930a1213b418b857c807b1b1c114803d04ca30f201dc2750c8d00c601d8001086e00a40188201092500ee000843700520074018803395c2124a018c00b057603cc3d1401d838a00ac02f801c80570a3c05e829e803b001c00780011862045c5c8855b002b0ddc062400f886e000400780290989003e00780ef000210dc01485f9001602ac158818f137204b471e82a1106d003e21b87a1001e0002005c0b1000f00540058007009d002e003800b00020054007c029057617e2005c001002a00a400385f9057a002c00080150052001c2fc806f0f7e003c19781e9137235a417a88c88033025c08d81d6801f001c41b87a1001e24540c7400f800e000400a8029056217e2005c001002a00a400385f9012e04bc0054007802a001c0458019002a001c03688590ec6000400788a7006a0b1c4094019802a001c6d98019002a001c42c8763000220b400e88a7006a049200ec06d00de069c08a4019800e00543ec8007002a02b2007c015000e069c5c04007800200ac0cf802b000218e40078d2f002a00a400c8751107a16a400381c51d522414146860c800f006400080150052148c00c8001002a00a44118809005616a431c8627001e34bc00380ef0ea220f40188033096a076c1408b7100ee2c9c62b8bb10d520072019c0010056006400a8029000e03340fd85ab0312046409c8b27107e125421082208063071c2a98bb1028900ae00381190032003c000801500520a7442881a70a46208c15a8809051607140f080010ea220f412789a3185a01d45c8829f016e02f409c811305160714000864518ae1a243428afd0d8e0b8c0f18329006206e2003c0070002006400a80290a45001e000800f002a00ac0038e230229001e00c8001002a00a40158823107a1d4401a8809000e07ec567801900020054014800f107a1d44249862718ae00ac0d58165007620fc03182330066062441186450b4616a401f8bb10b9e154c0258da70e3d012e00086450c4e07745ff8bbb006210b45c4857c807f10841af81ea80771aec05d89fa8067000400a80290032208c3ad802b8032000400a8029001e124c4288b6f062a202200cc01500560064019803b03120004037862705ea09bc18d842700aa0644521810f09ea065201dc0330032005401d85e100fa1e7c4f68066807701bc2304033857600640158001001e01bc3138015022a062407883ab013e0c6c05785cb061e184a00cc0190057003c0158b6f057604ea015c02b012e04bc163881e805700ac04b832f0c1e060415880328057003c037801500a2069c011c2b1103d003e000803b00560054014800f10121f3c3a8883d0046252c04a8063006a208c0ab85be804700ac00080150052003c4048751004600ee0078001002a00a43e7803b057e04ea01dc00f00020054014885103c2069c14e803b007e208c2df824705221e6c17640478df2188c4fb855313d900fe0158001002a00a40078809018620f41de862705162ee45c4886f112e03ec0e085c90c4900ee0158001002a00a4007880901860a7442881e10ea220f4313816500c628a411985bf10460a2c5c4886f0df20aac03d400f807601bc015803f080e003c050403f803200ee15c8082806701bc04b881f0cbe0894619402b8002005401482b105661f3a00eca0700661c7c1c5838280371d4441e8663140e110c38f88470b1606c429040178d7e31142d7871e802b000400a8041002a005c21b8001003a0264015801b091609ac068836d0076055c0cf8c6d14aa309c03485b1007e037403287588077017400a8099003603441d380cf0232122c00b8001005607c421b80470272012c1cb8421022600ec2c280928037005c00e80010056005421b849300c2006c23983f505ee202c02b849b100e055c02d401b802e0074015843700c20294405808902ae309c00d88068113029402dc017003a00ac21b80610e92202c02e8015074e00042498099033e318452a8c2717fa168c2d883090036127c25088070eb20c6c192860f082a0f4402d841b07e20db474c8c81101900ae04c8015002e00ac245826b01a20db463688088057005c00a802b03e218cc16a402b802e07c400a805d109a02641134027804e00ac702874880d30d9c636880a80bb006400ec017002a000401680c910a10056044801500ba01a40008969013201bc00e881b07560c441b240758002174c0f9855680d3006402ec015056201d200ec30700de0bc200ac017086e071400e808d00ba00541cb87730205017600b801d0132071447b808d016a0174047878a80bb026405a806f012e005c047882700ba02dc034408f865e027a046ccf9002d01a609f8055066e027a02ec1c5182a00ac14f81c50ab60d9c58e8c1513f62e9411b8ad900d1007600b81c5003a0fd4047809900ba0cac41c405d811e2b7200ec017038a04ec04c809700de0a8c05b813f027209cc04d805502b621e419b8a391829005e000801700ba007404687ce803b)) (q (ReplayFast.packedGroup 6 0xc4354005800600240078005001a000431386670029003600680030012001400780010c72189c01786671ae62954003800102e216c42d484b904222df476a86f50d6a02141698dbe800b003c00180090002001400b8493056a1d2400ac007002a000200bc001000e05c4607801598c215e476a86f4800b0014006c2bf0019001600282b302850016003800f000200bc0b88627181e000c00485ab080e16c42d485a30f96153400285cb015e10fc38b820701b6166a009c5b10b52168c0008627000e20fc15385cb090a2f246bc400f8006001c0868162801b0ad43e54009800200b442840058002189c005800300da001c2a685cb02ee35e427a82b30045000e00182b110160d9c15c8c6d0fa1000e04b8003000a005c0e882b1057a1efc4dc8b42800b000c32580150016001c0008627000a1d8c004857103ee228c0098467102612d405481c5151e18bc2c5855b07ba00640074009800a002c06f4005802a001c0008003012e07441588467000a009c2b881f70012206c03e828b0ab6354414f40058002001c00180050c4e074404b83510ae2174c2428667001a13f44e5809108ae00dc1c089a901e900360008627000e174c21f8667018e121433085a319ba26ac30383890812103c11b801e801316640268834800b192c024840703a2119a001c00500060ac40c781c511ee096a002c0250007005400380010c4e00143bd82b1103e00240e280030c5e00340fb8a8f0ab60f7400783c10033190c27c85b30dbe0472007ca8f1ab2001c00080190b1216b42ec856517d6077c0ee80eb03722e94344400d800e002400a80050562207c00081c5000618bc3bd8627001e00341e0864309f210fc10e8dc90a5e092439885df0bfa155a007c00b114e001c000855d0a5e248427a88b30bd221e40218371074500360038009002a001400582b1103e00040e280030c5e35643bd862700321624006858b0806155c2d1858d0cda2fac18d800f1072092c193804480331884482400d8716001c000862f0ef6002c45386270b12047433984f509fa301c459866d0bd208e458e887880070014158881f001200543bd800d0002001c0e281b51ab2002c264870f0e26190435a85570b1a03945f585010a52000c07b400d8002001c00282b1103e002425a862713b2128c18d800d10722db4007c0970102006c00c8a7b042e08b2004c6e7000b005400380010c4e0d440058639000a1d8c15c87d9001207146ac800f006a0072004c00500160492002c0010c720054003862706a2001400481c51ab223dc02f800f003b193c26385890c5e00742d8868d0ce62ebc11b8714801f071402f80310aad002600782b1002a001c00086270e920d4401481f710360eac31c8097001612e42608c270ac21a6c0158a431b9200e4029803b017e010c1fc867302ea002201dc007098212e41e186d10e92000431c86270ab606ec0df871f041a15542d1822b1292085c4038293016500e60038039175e0fe42b5402b800e14a400080070a0213f400585190ac20f0c35b86e90d96000c015804313f61a9407e402b8002001c27e881509ea189c0058bc9101a0dec2b3851d0ab6077c0fa8d0a80531d240008627000e18e40148a7d0c9e131c2c485b1005603946e48753021500ae3a48001000e13d427e84f90046084402183050dde07541f74029984e001c26084b90002189c31c82110dde00a44f18e808053000400384f509fa149c1c68463004720542f4880c8007000c01c8c48800b000431c80070c4e0d4401180290cce00d401d85890572001427c87530d1900160008007002a189c33380350f9a18e41a8803b0c9e16c42d184c700e2101c1d58097040a08441c586cd0dde047427e8005003a2b6405c829f037600aa002c005174a15fa01dc0010c4e199c31c86510063001c26084b9000218e400585a902620a54108402b829608aa014c2b91ced008e15880a0803b000400380350c722a6426385b10de1006e04b817d0316075c199807f042601ac11640158046002c15d8797002a0af43d040158f46005405b8079041e240c3c4401580021ce404b82b10f1200d43c5832f0c1e00540be818b0b7e01fa00bc00b0201005607380cb067604e2007ca550001002e0078437002e0074005800100521d4441e8627000e012400a8c570a46208c3228bbd005606b45d88685003616446d68229064e35c200dc001086e00a400e883d001e189c003800b002e012429188230c8a1d4401581ad18ae2ec4342868f09fa2fac00d811c8057000421b8029003a21aa00ac00b000210dc014801d10a207840078017031216f43a8883d0c4e001c0248493056a20240e2802b16d2197c70c843d0446066c220858b0029007621b800b002e012400e802316de01cc0334023857603ca00ec4370016005c02482bb0f462dbc011401b8bb21b8200bc001001e189c0038031086e002c077801d007e00ec01488510f9e0acc40480c3062e1d4408b85fb03c2011c02c8557039600f40e081c91046005c2df8ce103a6181407a81790c0e149c69d801a807f1f444e782b3101500ee00e8411056200ea01ec001001e189c0038bbd1772045c00e8437005209a45c58672807700ec00e80a0807700ec003800f0002045c00e80310c4e10dc01480c3008e0c5c02c8557037607040e4803d002e338401f8bb901e9) (q (ReplayFast.packedGroup 2 0x1e40fd8c0c800b002c001806d01aa000c0048001033e000c0048005001a001c005801100420004001849314aa00c415f8740801b001400180090b560a5c1d3800d000e058c13e80c10ea216c42d480010c7200d4043801300622e94019815700061d442d1800700021bc414780b9053e06ec338822a801b) (ReplayFast.packedGroup 1 0x16001c00080030082001441e802d001203bc006880b00420afc3e8400d856a002600080030082001441e8367001601b401780111016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287719 : (runProg 6 (evenMask 217) (s2287719,get4 s2287719 0) p2287719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h91 h92 h113 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2287719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4014 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),Z2869⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,Z1223,Z2257,Z3317⟩,⟨(R u92 Z575 92),Z1534,Z2392,Z3689⟩,⟨Z791,(R (R (R Z1762 u66 66) u97 97) u114 114),Z2691,Z3938⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4033,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1105,Z2054,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z370 71),Z4135,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u37 Z2278 37),Z3385⟩,⟨(R (R Z647 u69 69) u73 73),Z1557,Z2432,Z3810⟩,⟨Z811,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u113 (R u101 Z2745 101) 113),Z3957⟩⟩,⟨⟨⟨Z160,Z4068,Z160,Z160⟩,(R u7 Z1146 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,(R u92 (R u91 Z1429 91) 92),Z2343,Z3471⟩,⟨Z705,(R u91 Z1590 91),Z2483,Z3899⟩,⟨(R u50 Z873 50),(R u37 Z1885 37),Z2799,(R Z3976 u14 14)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4095,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1199,(R (R Z2195 u44 44) u171 171),(R (R Z3209 u122 122) u125 125)⟩,⟨Z500,(R (R Z1472 u30 30) u157 157),Z2371,Z3609⟩,⟨(R u71 Z751 71),(R u92 Z1638 92),Z2594,Z3920⟩,⟨(R Z938 u27 27),(R u101 Z1932 101),Z2830,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4019,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1019,Z2025,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z342 7),Z4122,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1228,Z2261,Z3322⟩,⟨(R u92 Z588 92),Z1538,Z2406,Z3696⟩,⟨Z797,Z1787,(R Z2697 u114 114),Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4054,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1123,Z2060,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z395 1),Z4139,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1339 u89 89) u122 122),(R u37 Z2291 37),Z3412⟩,⟨Z683,Z1569,Z2439,Z3820⟩,⟨(R u1 Z823 1),Z1851,(R u50 Z2758 50),(R (R Z3961 u14 14) u22 22)⟩⟩,⟨⟨⟨Z185,Z4072,Z185,Z185⟩,(R u71 Z1165 71),(R (R Z2164 u105 105) u122 122),(R u57 Z3124 57)⟩,⟨⟨(R Z462 u14 14),Z4162,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u92 Z1434 92),(R Z2354 u14 14),Z3501⟩,⟨(R u7 Z714 7),Z1595,(R Z2487 u128 128),Z3903⟩,⟨(R u50 Z884 50),(R u101 Z1892 101),(R Z2805 u114 114),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4103,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1203 u22 22),(R (R Z2217 u105 105) u123 123),Z3231⟩,⟨(R u91 Z529 91),(R Z1494 u89 89),Z2375,Z3632⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u52 52) u179 179),Z3924⟩,⟨(R u91 Z954 91),(R u101 Z1937 101),Z2839,(R Z3999 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4024,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1050,Z2033,Z2908⟩,⟨⟨(R u71 Z361 71),Z4126,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1253 57),Z2265,Z3328⟩,⟨Z594,Z1542,Z2414,Z3743⟩,⟨Z801,(R Z1813 u97 97),(R u37 Z2714 37),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4058,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1128,(R u57 Z2076 57),(R u57 Z3013 57)⟩,⟨⟨(R u1 Z402 1),Z4144,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u92 (R u91 Z1421 91) 92),(R u101 Z2317 101),Z3420⟩,⟨Z691,Z1581,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u65 Z843 65),Z1858,(R u50 Z2770 50),(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z247,Z4077,Z247,Z247⟩,(R u71 Z1172 71),(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z482,Z4166,Z482,Z482⟩,(R u92 Z1439 92),Z2361,Z3524⟩,⟨(R u7 Z725 7),Z1606,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3909⟩,⟨Z901,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2810,Z3985⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4107,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1210,(R (R Z2222 u105 105) u123 123),(R (R Z3235 u64 64) u191 191)⟩,⟨Z547,(R (R Z1498 u89 89) u125 125),Z2380,Z3647⟩,⟨Z777,(R u50 Z1724 50),(R Z2645 u123 123),Z3930⟩,⟨Z970,Z1957,Z2850,(R Z4005 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4029,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1056,Z2049,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z366 71),Z4130,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1296,Z2270,Z3359⟩,⟨(R (R Z621 u5 5) u14 14),Z1546,Z2421,Z3753⟩,⟨Z807,Z1822,(R u113 (R u101 Z2732 101) 113),Z3952⟩⟩,⟨⟨⟨Z155,Z4063,Z155,Z155⟩,(R u7 Z1137 7),Z2122,(R u57 Z3106 57)⟩,⟨⟨Z443,Z4149,Z443,Z443⟩,(R u92 (R u91 Z1425 91) 92),Z2332,Z3430⟩,⟨Z701,(R u91 Z1585 91),Z2466,Z3895⟩,⟨(R u113 (R u65 Z856 65) 113),Z1870,Z2788,(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z289,Z4085,Z289,Z289⟩,Z1182,Z2188,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R (R Z491 u66 66) u73 73),(R (R Z1468 u30 30) u157 157),Z2367,Z3548⟩,⟨(R u71 Z740 71),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3915⟩,⟨Z917,(R u37 Z1908 37),Z2817,Z3990⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4112,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1219,Z2253,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1530,Z2385,Z3665⟩,⟨(R Z782 u14 14),(R u50 Z1732 50),Z2681,Z3934⟩,⟨Z982,(R u37 (R u7 Z1973 7) 37),Z2858,(R Z4009 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4015 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1001 92),(R u101 (R u71 Z2000 71) 101),Z2875⟩,⟨⟨(R u7 Z339 7),Z4117,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1224,Z2258,Z3318⟩,⟨Z576,Z1535,Z2394,Z3690⟩,⟨Z794,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2692,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4050,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1108,Z2055,(R u57 Z2928 57)⟩,⟨⟨Z386,Z4136,Z386,Z386⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2281 37),Z3386⟩,⟨(R (R Z651 u69 69) u73 73),Z1562,Z2434,Z3811⟩,⟨(R u1 Z814 1),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2753,Z3958⟩⟩,⟨⟨⟨Z161,Z4069,Z161,Z161⟩,(R u7 Z1148 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨⟨Z456,Z4159,Z456,Z456⟩,(R u92 (R u91 Z1430 91) 92),Z2346,Z3472⟩,⟨(R u7 Z707 7),(R u91 Z1591 91),(R Z2484 u128 128),Z3900⟩,⟨Z878,(R u37 (R Z1888 u5 5) 37),(R Z2801 u114 114),(R Z3977 u14 14)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4097,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1200,Z2201,(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z514 u27 27),(R Z1473 u157 157),Z2372,Z3610⟩,⟨Z754,(R u92 Z1649 92),(R (R (R Z2615 u49 49) u52 52) u179 179),Z3921⟩,⟨(R Z943 u27 27),(R u101 Z1933 101),Z2832,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4020,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1023,Z2028,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z343 7),Z4123,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1242 57),Z2262,Z3324⟩,⟨(R u92 Z589 92),Z1539,Z2408,Z3701⟩,⟨Z798,Z1788,Z2700,Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1124,(R u57 Z2067 57),(R u57 Z3002 57)⟩,⟨⟨(R u1 Z396 1),Z4140,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u92 (R u91 Z1372 91) 92),(R Z2299 u173 173),Z3413⟩,⟨Z687,(R Z1574 u27 27),Z2444,Z3821⟩,⟨(R u1 Z825 1),Z1853,(R u50 Z2764 50),(R Z3962 u14 14)⟩⟩,⟨⟨⟨Z186,Z4074,Z186,Z186⟩,(R u71 Z1167 71),(R Z2165 u105 105),Z3158⟩,⟨⟨(R Z465 u14 14),Z4163,(R Z465 u14 14),(R Z465 u14 14)⟩,(R u92 Z1435 92),Z2356,Z3505⟩,⟨(R u7 Z716 7),(R u91 Z1597 91),(R u121 (R u113 Z2525 113) 121),Z3904⟩,⟨Z891,(R u101 Z1895 101),Z2806,Z3981⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4104,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1205 u22 22),(R Z2218 u105 105),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u91 Z538 91),(R (R Z1495 u89 89) u125 125),Z2376,Z3635⟩,⟨Z768,(R u37 (R u1 Z1677 1) 37),(R (R Z2620 u49 49) u179 179),Z3925⟩,⟨(R u91 Z958 91),(R u101 Z1938 101),Z2841,(R Z4001 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1051,Z2034,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z362 71),Z4127,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1254 57),Z2266,Z3351⟩,⟨Z599,Z1543,Z2415,Z3745⟩,⟨Z802,(R Z1814 u97 97),(R u37 Z2716 37),Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4060,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1129,(R u57 Z2080 57),Z3052⟩,⟨⟨(R u1 Z405 1),Z4145,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u92 (R u91 Z1422 91) 92),(R (R Z2325 u105 105) u125 125),Z3424⟩,⟨Z696,Z1582,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u113 (R u65 Z847 65) 113),Z1865,(R Z2777 u22 22),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z4078,(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,(R u71 Z1174 71),Z2170,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z485,Z4167,Z485,Z485⟩,(R u92 Z1440 92),Z2362,Z3525⟩,⟨(R u71 Z733 71),Z1614,(R u50 Z2560 50),Z3910⟩,⟨(R (R Z913 u66 66) u114 114),Z1905,Z2811,Z3987⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4109,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1212,Z2250,(R (R Z3236 u64 64) u191 191)⟩,⟨Z548,(R (R Z1499 u89 89) u125 125),Z2381,Z3651⟩,⟨Z778,(R u50 Z1726 50),Z2678,Z3931⟩,⟨Z971,Z1958,Z2853,(R Z4006 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1058,Z2051,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z367 71),Z4131,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2273,Z3372⟩,⟨Z628,Z1553,Z2424,Z3754⟩,⟨Z808,Z1831,(R u101 Z2736 101),Z3953⟩⟩,⟨⟨⟨Z156,Z4064,Z156,Z156⟩,(R u7 Z1139 7),Z2124,(R u57 Z3110 57)⟩,⟨⟨Z444,Z4150,Z444,Z444⟩,(R u92 (R u91 Z1426 91) 92),Z2335,Z3443⟩,⟨Z702,(R u91 Z1586 91),Z2470,Z3896⟩,⟨Z864,(R u37 Z1875 37),Z2793,(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z293,Z4087,Z293,Z293⟩,Z1187,(R (R Z2191 u44 44) u171 171),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z493,(R (R Z1469 u30 30) u157 157),Z2368,Z3550⟩,⟨(R u71 Z742 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3916⟩,⟨Z918,(R u37 Z1910 37),Z2821,Z3991⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4113,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1220,Z2254,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1531,Z2386,Z3666⟩,⟨Z785,Z1734,Z2682,Z3935⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),Z2859,(R Z4010 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4016 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 Z1005 92),Z2011,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),Z4118,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1226,Z2259,Z3319⟩,⟨(R u92 Z582 92),Z1536,Z2401,Z3691⟩,⟨Z795,Z1765,Z2693,Z3940⟩⟩,⟨⟨⟨Z88,Z4051,Z88,Z88⟩,Z1112,Z2056,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185)⟩,⟨⟨(R u1 Z389 1),Z4137,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 Z1325 92),(R u37 Z2285 37),Z3388⟩,⟨Z679,Z1563,Z2435,Z3813⟩,⟨(R u1 Z817 1),Z1846,(R u50 Z2754 50),Z3959⟩⟩,⟨⟨⟨Z163,Z4070,Z163,Z163⟩,(R u7 Z1149 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨⟨Z460,Z4160,Z460,Z460⟩,(R u92 Z1431 92),(R Z2351 u14 14),Z3475⟩,⟨(R u7 Z710 7),(R u91 Z1592 91),(R Z2485 u128 128),(R Z3901 u22 22)⟩,⟨(R u50 Z879 50),(R u101 Z1889 101),(R Z2802 u114 114),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4099,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1201,Z2205,Z3211⟩,⟨(R Z519 u27 27),Z1476,Z2373,Z3612⟩,⟨Z758,(R Z1656 u128 128),(R (R (R Z2616 u49 49) u52 52) u179 179),Z3922⟩,⟨(R u91 Z948 91),(R u101 Z1934 101),Z2834,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4022,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1046 u5 5) u22 22),Z2029,(R Z2906 u128 128)⟩,⟨⟨(R u7 Z344 7),Z4124,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1244 57),Z2263,Z3325⟩,⟨(R u92 Z591 92),Z1540,Z2409,Z3703⟩,⟨Z799,Z1791,(R u37 Z2703 37),Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4056,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1126,(R u57 Z2070 57),(R u57 Z3010 57)⟩,⟨⟨(R u1 Z398 1),Z4142,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 (R u91 Z1373 91) 92),(R u101 Z2304 101),Z3415⟩,⟨Z689,(R Z1579 u27 27),Z2450,Z3823⟩,⟨(R (R Z833 u49 49) u145 145),Z1854,(R u50 Z2765 50),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z187,Z4075,Z187,Z187⟩,(R u71 Z1169 71),(R (R Z2166 u105 105) u122 122),Z3166⟩,⟨⟨Z478,Z4164,Z478,Z478⟩,(R u92 Z1437 92),Z2358,Z3506⟩,⟨(R u7 Z722 7),(R u91 Z1598 91),(R u121 (R u113 Z2529 113) 121),Z3907⟩,⟨Z892,(R u101 Z1896 101),Z2807,Z3983⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4105,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1206 u22 22),(R (R Z2219 u105 105) u123 123),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z541 u73 73),(R (R Z1496 u89 89) u125 125),Z2377,Z3644⟩,⟨Z775,Z1712,(R u113 Z2623 113),Z3926⟩,⟨(R u91 Z961 91),(R u101 Z1939 101),Z2843,(R Z4002 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1053,Z2035,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z363 71),Z4128,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1256 u27 27),Z2267,Z3352⟩,⟨Z618,Z1544,Z2418,Z3746⟩,⟨Z803,(R Z1817 u97 97),(R (R Z2722 u49 49) u181 181),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4061,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1132 7),Z2086,(R u92 Z3098 92)⟩,⟨⟨(R Z410 u137 137),Z4146,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u92 (R u91 Z1423 91) 92),Z2329,Z3425⟩,⟨Z699,Z1583,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u65 Z849 65),Z1866,Z2781,(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z287,Z4079,Z287,Z287⟩,(R u71 Z1175 71),Z2183,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R (R Z487 u66 66) u73 73),(R u92 Z1446 92),Z2365,Z3545⟩,⟨(R u71 Z736 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3911⟩,⟨(R (R Z914 u66 66) u114 114),(R u37 Z1906 37),Z2813,Z3988⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4110,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1215,Z2251,Z3257⟩,⟨Z551,Z1528,Z2382,Z3661⟩,⟨(R Z779 u14 14),(R u50 Z1728 50),Z2679,Z3932⟩,⟨Z973,(R u37 (R u7 Z1962 7) 37),Z2855,(R Z4007 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4031,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1072 u69 69),Z2052,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z368 71),Z4132,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2274,Z3382⟩,⟨Z629,Z1555,Z2427,Z3756⟩,⟨Z809,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u113 (R u101 Z2738 101) 113),Z3955⟩⟩,⟨⟨⟨Z158,Z4065,Z158,Z158⟩,(R u7 Z1143 7),Z2126,(R u57 Z3111 57)⟩,⟨⟨Z450,Z4151,Z450,Z450⟩,(R u92 (R u91 Z1427 91) 92),Z2340,Z3445⟩,⟨Z703,Z1588,Z2479,(R Z3897 u14 14)⟩,⟨Z866,(R u37 Z1876 37),Z2794,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4089,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1189,(R (R Z2193 u44 44) u171 171),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z494,(R (R Z1470 u30 30) u157 157),Z2369,Z3551⟩,⟨(R u71 Z745 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3918⟩,⟨Z921,(R u37 Z1911 37),Z2824,Z3992⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4114,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1221,Z2255,(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1532,Z2388,Z3668⟩,⟨Z787,Z1749,Z2683,Z3936⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),Z2862,(R Z4012 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4018,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u92 Z1011 92),Z2022,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),Z4119,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1227,Z2260,Z3321⟩,⟨(R u92 Z586 92),Z1537,Z2404,Z3694⟩,⟨Z796,Z1773,(R Z2696 u114 114),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4053,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1122,Z2057,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z392 1),Z4138,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 Z1326 92),(R u37 Z2290 37),Z3390⟩,⟨Z680,Z1568,Z2437,Z3816⟩,⟨(R u1 Z819 1),Z1848,Z2755,(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z164,Z4071,Z164,Z164⟩,(R u71 Z1163 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3123 57)⟩,⟨⟨(R Z461 u14 14),Z4161,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u92 Z1432 92),(R Z2353 u14 14),Z3500⟩,⟨(R u7 Z713 7),Z1594,(R Z2486 u128 128),(R Z3902 u22 22)⟩,⟨(R u50 Z880 50),(R u101 Z1891 101),(R Z2804 u114 114),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4101,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1202,Z2214,Z3229⟩,⟨(R u91 Z525 91),Z1487,Z2374,Z3613⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2618 u49 49) u52 52) u179 179),Z3923⟩,⟨(R u91 Z952 91),(R u101 Z1936 101),Z2837,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4023,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1047 u5 5) u22 22),Z2031,(R Z2907 u128 128)⟩,⟨⟨(R Z360 u136 136),Z4125,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u57 Z1245 57),Z2264,Z3327⟩,⟨(R u92 Z592 92),Z1541,Z2411,Z3742⟩,⟨Z800,Z1799,(R u37 Z2710 37),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4057,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1127,(R u57 Z2074 57),(R u57 Z3011 57)⟩,⟨⟨(R u1 Z401 1),Z4143,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u101 Z2311 101),Z3417⟩,⟨Z690,(R u91 Z1580 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u65 Z840 65),Z1855,Z2767,(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4076,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u71 Z1171 71),(R (R Z2167 u105 105) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z479,Z4165,Z479,Z479⟩,(R u92 Z1438 92),Z2359,Z3521⟩,⟨(R u7 Z723 7),Z1603,(R u121 (R u113 Z2532 113) 121),Z3908⟩,⟨Z895,(R u101 Z1901 101),Z2808,Z3984⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4106,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1209,(R (R Z2220 u105 105) u123 123),(R (R Z3234 u64 64) u191 191)⟩,⟨Z546,(R Z1497 u125 125),Z2378,Z3645⟩,⟨Z776,Z1723,(R u113 Z2633 113),Z3929⟩,⟨Z966,(R u101 Z1940 101),Z2847,(R Z4003 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4027,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1054,Z2048,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z365 71),Z4129,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1288,Z2269,Z3353⟩,⟨(R (R Z620 u5 5) u14 14),Z1545,Z2420,Z3752⟩,⟨Z804,Z1818,(R u101 Z2729 101),Z3951⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,(R u7 Z1135 7),Z2117,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z440,Z4148,Z440,Z440⟩,(R u92 (R u91 Z1424 91) 92),Z2330,Z3427⟩,⟨Z700,(R u91 Z1584 91),Z2463,Z3868⟩,⟨(R u113 (R u65 Z853 65) 113),Z1869,Z2783,(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z288,Z4082,Z288,Z288⟩,Z1177,Z2185,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z490 u66 66) u73 73),Z1447,Z2366,Z3547⟩,⟨(R u71 Z739 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3913⟩,⟨(R (R Z915 u66 66) u114 114),(R u37 Z1907 37),Z2815,Z3989⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4111,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1217,Z2252,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z557,Z1529,Z2383,Z3663⟩,⟨(R Z780 u14 14),(R u50 Z1729 50),Z2680,Z3933⟩,⟨Z976,(R u37 (R u7 Z1971 7) 37),Z2856,(R Z4008 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1075 u69 69),Z2053,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z369 71),Z4133,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,Z3384⟩,⟨Z635,Z1556,Z2430,Z3757⟩,⟨Z810,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 Z2742 101),Z3956⟩⟩,⟨⟨⟨Z159,Z4067,Z159,Z159⟩,(R u7 Z1145 7),Z2135,(R u57 Z3112 57)⟩,⟨⟨Z454,Z4152,Z454,Z454⟩,(R u92 (R u91 Z1428 91) 92),Z2341,Z3469⟩,⟨Z704,Z1589,(R Z2482 u128 128),(R Z3898 u14 14)⟩,⟨(R u50 Z868 50),(R u37 Z1883 37),Z2795,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4093,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1191,(R (R Z2194 u44 44) u171 171),(R (R Z3208 u125 125) u128 128)⟩,⟨Z497,(R (R Z1471 u30 30) u157 157),Z2370,Z3555⟩,⟨(R u71 Z746 71),(R u92 Z1633 92),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3919⟩,⟨Z924,(R u37 Z1913 37),Z2829,Z3994⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4115,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1222,Z2256,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1533,Z2389,Z3670⟩,⟨Z788,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2690,Z3937⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),Z2863,(R Z4013 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287719 ok2287719)
