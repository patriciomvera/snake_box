import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2207824 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 1581121) (lf 69826438225983) (lf 17314234372)) (node (lf 117108525703317) (lf 132506252353737) (lf 3440941) (lf 117108525703317)) (node (lf 35736342700049) (lf 123709890978005) (lf 3457383) (lf 35736342700049)) (node (lf 62126769446929) (lf 68727060930667) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 9740205152083120300036) (lf 1630279) (lf 3227907) (lf 9740205152083120300036)) (node (lf 1261025489527668744) (lf 990910679573102740) (lf 3408193) (lf 1261025489527668744)) (node (lf 8265006124671624773784) (lf 69825498701915) (lf 3219847) (lf 8265006124671624773784)) (node (lf 1564823) (lf 69826572574767) (lf 1564823) (lf 1564823))) (node (node (lf 1187857) (lf 8560226109437932765320) (lf 3162383) (lf 1187857)) (node (lf 1286173) (lf 123709622509721) (lf 3342667) (lf 1286173)) (node (lf 1333091880732491784) (lf 1843297) (lf 131952670539816) (lf 1333091880732491784)) (node (lf 12617998490) (lf 1085497268139327664) (lf 12617998490) (lf 12617998490))) (node (node (lf 1220629) (lf 14832738501) (lf 3195163) (lf 1220629)) (node (lf 12819112095) (lf 122060556427418) (lf 3359067) (lf 12819112095)) (node (lf 4228243495) (lf 23891640356) (lf 1753174) (lf 4228243495)) (node (lf 69823350956091) (lf 8523833435) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 4630585349) (lf 1441187619047604256) (lf 14093884496544365527102) (lf 4630585349)) (node (lf 1237015) (lf 5839167571) (lf 3391797) (lf 1237015)) (node (lf 88521357631641) (lf 139103053766813) (lf 3506539) (lf 88521357631641)) (node (lf 1080969475564830864) (lf 7584194637) (lf 1080969475564830864) (lf 1080969475564830864))) (node (node (lf 1946296333) (lf 1646665) (lf 3350935) (lf 1946296333)) (node (lf 7969714099905612644488) (lf 990910679573102740) (lf 3522881) (lf 7969714099905612644488)) (node (lf 335909) (lf 69825498701855) (lf 3441021) (lf 335909)) (node (lf 1482905) (lf 140203907735727) (lf 1482905) (lf 1482905))) (node (node (lf 3288473609) (lf 1794253) (lf 3326223) (lf 3288473609)) (node (lf 103914654638235) (lf 119311307448473) (lf 3375445) (lf 103914654638235)) (node (lf 1342130966965370923) (lf 1585320401457250336) (lf 117659824472116) (lf 1342130966965370923)) (node (lf 103916399665309) (lf 1007699) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 29139004465171) (lf 14832738445) (lf 3440925) (lf 29139004465171)) (node (lf 14966579351) (lf 53332555816989) (lf 3408225) (lf 14966579351)) (node (lf 16040583343) (lf 195720318058532) (lf 138554572243056) (lf 16040583343)) (node (lf 11732696719070832476190) (lf 2072701) (lf 11732696719070832476190) (lf 11732696719070832476190)))) (node (node (node (lf 4630814725) (lf 5704851525) (lf 17114710238) (lf 4630814725)) (node (lf 1252017190694215698) (lf 5839151123) (lf 3522869) (lf 1252017190694215698)) (node (lf 88521223381137) (lf 139103322218701) (lf 3441009) (lf 88521223381137)) (node (lf 1482805) (lf 8389501005) (lf 1482805) (lf 1482805))) (node (node (lf 112710479126669) (lf 1477220814650114056) (lf 3514795) (lf 112710479126669)) (node (lf 50031738724379) (lf 122060287959238) (lf 3375433) (lf 50031738724379)) (node (lf 3557072901) (lf 123710025195735) (lf 3359103) (lf 3557072901)) (node (lf 105565197238424) (lf 1657386792662171696) (lf 105565197238424) (lf 105565197238424))) (node (node (lf 11879456909) (lf 6241787981) (lf 3211543) (lf 11879456909)) (node (lf 8117414157133615939724) (lf 1008925627771322520) (lf 3490133) (lf 8117414157133615939724)) (node (lf 7315267597) (lf 123709890961617) (lf 131953878499386) (lf 7315267597)) (node (lf 139101174472885) (lf 1040503) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 46731190542357) (lf 62128917192777) (lf 3227943) (lf 46731190542357)) (node (lf 35736342749213) (lf 68725987057749) (lf 3375461) (lf 35736342749213)) (node (lf 62126769446959) (lf 132506789159081) (lf 62126769446959) (lf 62126769446959)) (node (lf 17114341567) (lf 1711436586065690716) (lf 17114341567) (lf 17114341567)))) (node (node (node (lf 22541666230281) (lf 11953868503918762827780) (lf 140203706269886) (lf 22541666230281)) (node (lf 14429708439) (lf 1531270608053633044) (lf 3244351) (lf 14429708439)) (node (lf 123705863905425) (lf 139103053717661) (lf 3359091) (lf 123705863905425)) (node (lf 1387137825643986964) (lf 16108069068) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 1302673) (lf 128107668906183) (lf 3227913) (lf 1302673)) (node (lf 120409073885339) (lf 123709622509781) (lf 3162443) (lf 120409073885339)) (node (lf 161631296618535) (lf 140202699612375) (lf 3539327) (lf 161631296618535)) (node (lf 11585104751532957843482) (lf 132507192107217) (lf 11585104751532957843482) (lf 11585104751532957843482))) (node (node (lf 7674638256168252833928) (lf 7315496973) (lf 3408153) (lf 7674638256168252833928)) (node (lf 2080595991) (lf 104576584825608357357961242) (lf 3424599) (lf 2080595991)) (node (lf 1433647) (lf 1013431976714698912) (lf 1638472) (lf 1433647)) (node (lf 1135012671898681500) (lf 8389615723) (lf 1135012671898681500) (lf 1135012671898681500))) (node (node (lf 29139004465157) (lf 12396716465226405969936) (lf 3522857) (lf 29139004465157)) (node (lf 35736342732825) (lf 68725987057693) (lf 3506533) (lf 35736342732825)) (node (lf 4362477585) (lf 7449960491) (lf 4362477585) (lf 4362477585)) (node (lf 12819325087) (lf 16980345020) (lf 12819325087) (lf 12819325087))))) (node (node (node (node (lf 872488965) (lf 1441187619047604256) (lf 14093884496544902529118) (lf 872488965)) (node (lf 117110136316053) (lf 123709085524113) (lf 3457325) (lf 117110136316053)) (node (lf 53330676293657) (lf 139103322218715) (lf 3506535) (lf 53330676293657)) (node (lf 132503030849705) (lf 8389501035) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 110511187435657) (lf 5839069255) (lf 3252619) (lf 110511187435657)) (node (lf 10268893333) (lf 120960776315028) (lf 3440961) (lf 10268893333)) (node (lf 8265006124671490523280) (lf 53332690034719) (lf 3375485) (lf 8265006124671490523280)) (node (lf 1556630) (lf 8523735147) (lf 1556630) (lf 1556630))) (node (node (lf 1140957193) (lf 8560262142083443769480) (lf 3211535) (lf 1140957193)) (node (lf 10477894764999764770828) (lf 119311441666201) (lf 3178833) (lf 10477894764999764770828)) (node (lf 3959808043) (lf 1585320401457348688) (lf 1376296) (lf 3959808043)) (node (lf 12752216218) (lf 1007735) (lf 12752216218) (lf 12752216218))) (node (node (lf 15944596496403) (lf 15906480325) (lf 3244315) (lf 15944596496403)) (node (lf 14966595743) (lf 1810525) (lf 3277149) (lf 14966595743)) (node (lf 7449468967) (lf 195720318058532) (lf 138552827412566) (lf 7449468967)) (node (lf 69823350956079) (lf 8523833403) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 2483134469) (lf 175926222913568) (lf 14093884494345342271550) (lf 2483134469)) (node (lf 17044108140563) (lf 6107603027) (lf 3424565) (lf 17044108140563)) (node (lf 123705863954589) (lf 123709890928845) (lf 3285391) (lf 123705863954589)) (node (lf 3959857203) (lf 925805) (lf 3959857203) (lf 3959857203))) (node (node (lf 1946263557) (lf 44535120453701) (lf 3416479) (lf 1946263557)) (node (lf 1269787) (lf 1761367) (lf 3547567) (lf 1269787)) (node (lf 29139809902597) (lf 69825364451415) (lf 3473789) (lf 29139809902597)) (node (lf 1581225) (lf 16108085422) (lf 1581225) (lf 1581225))) (node (node (lf 5435957257) (lf 1786060) (lf 3391763) (lf 5435957257)) (node (lf 121508719730843) (lf 123709622395033) (lf 3391829) (lf 121508719730843)) (node (lf 3288686605) (lf 1585320401323032608) (lf 1474612) (lf 3288686605)) (node (lf 139100906021045) (lf 1007667) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 46731190509587) (lf 1712209) (lf 3490077) (lf 46731190509587)) (node (lf 14966841503) (lf 68725718605909) (lf 3490145) (lf 14966841503)) (node (lf 1450033) (lf 196820501119046) (lf 2064508) (lf 1450033)) (node (lf 106115691405487) (lf 1711436586065690716) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 1122313) (lf 46734143692805) (lf 17114710206) (lf 1122313)) (node (lf 10256777031044749778962) (lf 1744981) (lf 3359035) (lf 10256777031044749778962)) (node (lf 123705863938201) (lf 123709890863261) (lf 3457393) (lf 123705863938201)) (node (lf 169328347856932) (lf 1024109) (lf 169328347856932) (lf 169328347856932))) (node (node (lf 13691388045) (lf 110514274869385) (lf 3547567) (lf 13691388045)) (node (lf 10404368998033204142098) (lf 122060287959190) (lf 3408201) (lf 10404368998033204142098)) (node (lf 434213) (lf 140202833862875) (lf 3383707) (lf 434213)) (node (lf 1531963) (lf 1657386792661942320) (lf 1531963) (lf 1531963))) (node (node (lf 10805715081) (lf 6241755205) (lf 3227927) (lf 10805715081)) (node (lf 8117414157133615890572) (lf 1794139) (lf 3539285) (lf 8117414157133615890572)) (node (lf 1351139265060618276) (lf 1013431976714764496) (lf 1523770) (lf 1351139265060618276)) (node (lf 139101174472861) (lf 8523800663) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 29138736029701) (lf 53331750363153) (lf 3408169) (lf 29138736029701)) (node (lf 35736342749209) (lf 53332555767837) (lf 3391845) (lf 35736342749209)) (node (lf 4362477609) (lf 16108036264) (lf 4362477609) (lf 4362477609)) (node (lf 140200686117039) (lf 208915598770268) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 40134926016521) (lf 117111747322053) (lf 3162371) (lf 40134926016521)) (node (lf 117658348617879) (lf 12544200348022960848916) (lf 3277119) (lf 117658348617879)) (node (lf 123708011454617) (lf 139103053652125) (lf 3252619) (lf 123708011454617)) (node (lf 169328347742228) (lf 1957999) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 1433745) (lf 128106595147913) (lf 3178765) (lf 1433745)) (node (lf 102265185861787) (lf 119311441764553) (lf 3195211) (lf 102265185861787)) (node (lf 1384489) (lf 140202699579551) (lf 131951596797976) (lf 1384489)) (node (lf 105016045559963) (lf 1085498367919587536) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 3422724115) (lf 14027432133) (lf 3424537) (lf 3422724115)) (node (lf 4228112407) (lf 14967087323) (lf 3473751) (lf 4228112407)) (node (lf 4228259887) (lf 1013431976446263456) (lf 131955623329876) (lf 4228259887)) (node (lf 1564735) (lf 8389615707) (lf 1564735) (lf 1564735))) (node (node (lf 46732801187861) (lf 123709085556937) (lf 3162411) (lf 46732801187861)) (node (lf 53328528777241) (lf 68725718556749) (lf 3539301) (lf 53328528777241)) (node (lf 7583834161) (lf 13355992209000642732074) (lf 7583834161) (lf 7583834161)) (node (lf 17114325179) (lf 139104060407996) (lf 17114325179) (lf 17114325179))))) (node (node (node (node (lf 1409359877) (lf 175926223028272) (lf 14093884496544902529086) (lf 1409359877)) (node (lf 117110136348821) (lf 132505178546321) (lf 3522861) (lf 117110136348821)) (node (lf 53330676293649) (lf 123709890977949) (lf 3539303) (lf 53330676293649)) (node (lf 132503030800529) (lf 893035) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 110512261177481) (lf 1638599) (lf 3285391) (lf 110512261177481)) (node (lf 14563877015) (lf 118761551593620) (lf 3473729) (lf 14563877015)) (node (lf 3557105701) (lf 69825498701911) (lf 3391869) (lf 3557105701)) (node (lf 1581237) (lf 69826438324271) (lf 1581237) (lf 1581237))) (node (node (lf 5435957261) (lf 8560262142083443753096) (lf 3244303) (lf 5435957261)) (node (lf 10478164982626875818004) (lf 123709622493385) (lf 3211601) (lf 10478164982626875818004)) (node (lf 7181131819) (lf 12986944728738600452128) (lf 138549740404776) (lf 7181131819)) (node (lf 106115557187741) (lf 974931) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 29138736029715) (lf 13758931085) (lf 3326235) (lf 29138736029715)) (node (lf 10671579287) (lf 53332555817045) (lf 3342687) (lf 10671579287)) (node (lf 7449600047) (lf 23891312676) (lf 1835104) (lf 7449600047)) (node (lf 69823350956063) (lf 8255266875) (lf 69823350956063) (lf 69823350956063)))) (node (node (node (lf 4630618117) (lf 12953559201) (lf 115457101795695841518534718) (lf 4630618117)) (node (lf 47830433718291) (lf 5704933395) (lf 3473717) (lf 47830433718291)) (node (lf 123705863954585) (lf 139103322218709) (lf 3375473) (lf 123705863954585)) (node (lf 3557187603) (lf 68727060930637) (lf 3557187603) (lf 3557187603))) (node (node (lf 5167620109) (lf 44535120437257) (lf 3449251) (lf 5167620109)) (node (lf 32437673631771) (lf 12618104422856248672326) (lf 3178821) (lf 32437673631771)) (node (lf 3557105701) (lf 69825364418591) (lf 3506557) (lf 3557105701)) (node (lf 1581209) (lf 1974385) (lf 1581209) (lf 1581209))) (node (node (lf 5436088337) (lf 1679437) (lf 3490067) (lf 5436088337)) (node (lf 103914654638229) (lf 1008925627905638600) (lf 3424597) (lf 103914654638229)) (node (lf 7315267627) (lf 123710025212121) (lf 117660227125306) (lf 7315267627)) (node (lf 139100906021021) (lf 679987) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 46732801122323) (lf 53331750395977) (lf 3522845) (lf 46732801122323)) (node (lf 1318945) (lf 51133398294557) (lf 3514795) (lf 1318945)) (node (lf 4362477615) (lf 196820500791334) (lf 2080894) (lf 4362477615)) (node (lf 106115691405471) (lf 208915598884972) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 22541666164741) (lf 4899512325) (lf 17114579134) (lf 22541666164741)) (node (lf 1252047977422446610) (lf 1531274456545771588) (lf 3391803) (lf 1252047977422446610)) (node (lf 123705863938193) (lf 139103322218653) (lf 3482023) (lf 123705863938193)) (node (lf 169328347856916) (lf 893005) (lf 169328347856916) (lf 169328347856916))) (node (node (lf 13691486349) (lf 119311039013063) (lf 3178761) (lf 13691486349)) (node (lf 10404369013426501148690) (lf 118761685827734) (lf 3457353) (lf 10404369013426501148690)) (node (lf 3557072901) (lf 140202833862871) (lf 3408255) (lf 3557072901)) (node (lf 11585104751532957909034) (lf 1657386792527724592) (lf 11585104751532957909034) (lf 11585104751532957909034))) (node (node (lf 11879587985) (lf 7315497029) (lf 3277079) (lf 11879587985)) (node (lf 4228128799) (lf 6376104027) (lf 3359063) (lf 4228128799)) (node (lf 1351139265060618252) (lf 8302034753247350751392) (lf 131954281152576) (lf 1351139265060618252)) (node (lf 139100905971869) (lf 974935) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 46730922074117) (lf 62128917192721) (lf 3424553) (lf 46730922074117)) (node (lf 53330676293663) (lf 68725987057741) (lf 3424613) (lf 53330676293663)) (node (lf 3288670225) (lf 15638003880) (lf 3288670225) (lf 3288670225)) (node (lf 140200686117023) (lf 16980476124) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 40134926082057) (lf 13691846853) (lf 3187075) (lf 40134926082057)) (node (lf 1253401) (lf 1531274456545656852) (lf 3350935) (lf 1253401)) (node (lf 123708011454609) (lf 8265136760400524181660) (lf 3449251) (lf 123708011454609)) (node (lf 12685058197) (lf 69826572574827) (lf 12685058197) (lf 12685058197))) (node (node (lf 1433759) (lf 8560262142083443769540) (lf 3195149) (lf 1433759)) (node (lf 119857371906203) (lf 119311441764505) (lf 3244363) (lf 119857371906203)) (node (lf 22542605918217) (lf 1008928926708973726) (lf 1245208) (lf 22542605918217)) (node (lf 12752224443) (lf 1085498367919390896) (lf 12752224443) (lf 12752224443))) (node (node (lf 1812127763) (lf 14832771277) (lf 3490073) (lf 1812127763)) (node (lf 6375858207) (lf 14832853147) (lf 3490135) (lf 6375858207)) (node (lf 4228243499) (lf 1013430876934635680) (lf 1736788) (lf 4228243499)) (node (lf 35738356244527) (lf 8389615675) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 46732801122309) (lf 132506252353741) (lf 3375405) (lf 46732801122309)) (node (lf 35736342732817) (lf 68725718556701) (lf 3359079) (lf 35736342732817)) (node (lf 35737416572945) (lf 1941613) (lf 35737416572945) (lf 35737416572945)) (node (lf 17114325167) (lf 139104060407996) (lf 17114325167) (lf 17114325167))))) (node (node (node (node (lf 2483101701) (lf 175926223028256) (lf 14093884496544902398014) (lf 2483101701)) (node (lf 98966516727957) (lf 132506252353681) (lf 3375413) (lf 98966516727957)) (node (lf 87046200935750735069642768) (lf 139103053766869) (lf 3391851) (lf 87046200935750735069642768)) (node (lf 1080969475564880040) (lf 8389533805) (lf 1080969475564880040) (lf 1080969475564880040))) (node (node (lf 1155085) (lf 1753287) (lf 3326211) (lf 1155085)) (node (lf 14563877013) (lf 120960574849172) (lf 3506497) (lf 14563877013)) (node (lf 2751766533) (lf 53332690001951) (lf 3416479) (lf 2751766533)) (node (lf 1482921) (lf 8523735087) (lf 1482921) (lf 1482921))) (node (node (lf 2214731785) (lf 181426532859980) (lf 3260687) (lf 2214731785)) (node (lf 10478164982626875768844) (lf 123709622493337) (lf 3244369) (lf 10478164982626875768844)) (node (lf 58827831894059) (lf 1585320401457348640) (lf 102266661453876) (lf 58827831894059)) (node (lf 139101174472891) (lf 974899) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 46730922074131) (lf 15906611405) (lf 3391773) (lf 46730922074131)) (node (lf 12819095707) (lf 68725987057755) (lf 3375457) (lf 12819095707)) (node (lf 12819243183) (lf 195720318058532) (lf 1966192) (lf 12819243183)) (node (lf 69823216705567) (lf 8255135803) (lf 69823216705567) (lf 69823216705567)))) (node (node (node (lf 4630683653) (lf 1613893) (lf 140203773386943) (lf 4630683653)) (node (lf 47830836387863) (lf 6107619411) (lf 3506485) (lf 47830836387863)) (node (lf 123708011454623) (lf 123709890928797) (lf 3408241) (lf 123708011454623)) (node (lf 3959840787) (lf 8389533805) (lf 3959840787) (lf 3959840787))) (node (node (lf 9887797112474236461060) (lf 1477224663142154308) (lf 3482023) (lf 9887797112474236461060)) (node (lf 32437539397651) (lf 12618104422856248672278) (lf 3227973) (lf 32437539397651)) (node (lf 2751766533) (lf 12913288357382577635358) (lf 3539325) (lf 2751766533)) (node (lf 1384601) (lf 62129856946257) (lf 1384601) (lf 1384601))) (node (node (lf 5436219409) (lf 5436448837) (lf 3178773) (lf 5436219409)) (node (lf 8117414157133615939732) (lf 977398781112287384) (lf 3473749) (lf 8117414157133615939732)) (node (lf 7315218469) (lf 123710025212113) (lf 123157785346106) (lf 7315218469)) (node (lf 106115557138589) (lf 1666398940255895602) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 29139004497941) (lf 62128917192781) (lf 3178785) (lf 29139004497941)) (node (lf 18144022470681) (lf 53332555767885) (lf 3539297) (lf 18144022470681)) (node (lf 35737416622121) (lf 1612353545167224870) (lf 35737416622121) (lf 35737416622121)) (node (lf 140200686117051) (lf 208915598884956) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 40133852209157) (lf 5704818693) (lf 140203706269886) (lf 40133852209157)) (node (lf 14429659287) (lf 1531274456545771540) (lf 3522875) (lf 14429659287)) (node (lf 123708011454621) (lf 139103053717709) (lf 3539313) (lf 123708011454621)) (node (lf 1387137825643986964) (lf 139104396091597) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 148437157003280) (lf 114912455614601) (lf 3211529) (lf 148437157003280)) (node (lf 102815008792731) (lf 122060220711062) (lf 3490121) (lf 102815008792731)) (node (lf 3154452519) (lf 140202833862815) (lf 3441023) (lf 3154452519)) (node (lf 11585104751532957909018) (lf 132507192107241) (lf 11585104751532957909018) (lf 11585104751532957909018))) (node (node (lf 14027071633) (lf 5167947789) (lf 3375385) (lf 14027071633)) (node (lf 6375612447) (lf 6241869851) (lf 3408215) (lf 6375612447)) (node (lf 1351139265060569100) (lf 1013431976714764448) (lf 1572928) (lf 1351139265060569100)) (node (lf 864795044787683484) (lf 8523849851) (lf 864795044787683484) (lf 864795044787683484))) (node (node (lf 46732801155093) (lf 12396644407632368042000) (lf 3457321) (lf 46732801155093)) (node (lf 18143888220177) (lf 53332555702301) (lf 3457381) (lf 18143888220177)) (node (lf 7583703081) (lf 7315742763) (lf 7583703081) (lf 7583703081)) (node (lf 12819325103) (lf 16980476092) (lf 12819325103) (lf 12819325103)))) (node (node (node (lf 9740205143287027277828) (lf 14228750533) (lf 3195139) (lf 9740205143287027277828)) (node (lf 1261025489527685140) (lf 120960776315076) (lf 3375425) (lf 1261025489527685140)) (node (lf 7084274890716363292816) (lf 1826911) (lf 3187075) (lf 7084274890716363292816)) (node (lf 12617949332) (lf 8523751535) (lf 12617949332) (lf 12617949332))) (node (node (lf 11678236816) (lf 7969930299079227113608) (lf 3244301) (lf 11678236816)) (node (lf 119859250970779) (lf 123709622509769) (lf 3260747) (lf 119859250970779)) (node (lf 1333091880732508196) (lf 1144037465621479582) (lf 1277980) (lf 1333091880732508196)) (node (lf 104466222637210) (lf 1085498367650955440) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 82814444134824463330082835) (lf 15906513101) (lf 3522841) (lf 82814444134824463330082835)) (node (lf 10805829783) (lf 14967070875) (lf 3539287) (lf 10805829783)) (node (lf 7449468971) (lf 23891640388) (lf 131955757547606) (lf 7449468971)) (node (lf 35738356244511) (lf 8523833451) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 83418980732527781374738436) (lf 123709085556881) (lf 3391789) (lf 83418980732527781374738436)) (node (lf 53330676293661) (lf 105181121531399715726917660) (lf 3424615) (lf 53330676293661)) (node (lf 62126769446953) (lf 7584194667) (lf 62126769446953) (lf 62126769446953)) (node (lf 17114325151) (lf 2089087) (lf 17114325151) (lf 17114325151))))))
set_option maxRecDepth 524288 in
private def p2207824 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a962f183648d470f8c34e46a1891a161c23583608d3f0b9417782468d07041409586828d2b09cc13686948c270f4c309469d87a20e7c202469b825a1a6610883648d2f10bc32e469586420ca42e64693803a05020bac1750052055a348c28d052d18ce25085750b4918ae03b8194817f02fc068453382e60812293c12906c114861da84750a21147e09486448a3705ec1da451586fa0d82289c6330141142609481408a0f0a1c1ae450182e20e042e644e588521392276c1fb038513860c684228977099c13182a6893b07ec0de442b825210aa232c49d08c911c628d847088a7146c22944ab8a4212ea20fc521083d10f6290843c806f147c01b447b8a3e11ea23cc4ab08f1121625584848897149c22544418a4e110224ac5270929017e276805e89bb13b426e44b789da12da25ac5150a25114628a8500889b145425a42d98a660b621bdc50906f5112e283837a85b3138416c405f889a017a220c44b00bd00de2208036888b111401b4447888e00da000c0010c561142347c0770b3d107e20f80008d1b161c1b444978956125a249c5330925038602a80e08d170ccc20a45df8582177a344c281057e0d4a343c59f0d0b121c1e7c533079d1a0e036858c884302cc000842108c51a0616d84148c37186c0ca467f87de16840cd4419866a10622f4c5e907dd13f629984fd06d511be237803684570d0c11582ac88df110428f846e8a170f5c1f744478a16111a16ec2dd037d19f614482968cef088433b467b8782099c125467984c2097411e4677841e08f233ac1fd03fe00fa336c66d06cd19ce09983608ce30fbc1e482948cdf0f1c1e286648cdb083c122466b863e0aca334c3d7080d106e28f841b000112be28d84ae8873146c21c4667872e0fd2332c1950cc716ac14b466186320a9a260c2f907dd091e26082468cbf01dc22e465d825a050222ec45d0141195e32b806f08bb1174276848f0329196e18382e08cb30c3c16282a08caf01bc05044f789ee0d8232ac28904220a642f5835e8ca70bc414b465187920a5a327c21106bd186e1e682968bcf0c7c15b44778bce11da2f6c3f10bd3186c14b44f78bda13da28ec5e908b9117e1c383ec88b7147422d44338866117a221c443006d16be2d780a089e7088c1b5442b871610ac250442f885e11da215c42b09e516462c8814088eb147423a45918b2211d225ec4bd048d193607c82068b5b0b4415a44cb8b5a132a325c0970569192610883688c8f040c04f463f85e618fa322c38b06c1190e0bf820a8c8308442f0463f84220a7231ec17b041518ee00e80a08c7301dc14c46378266187c1af44bf824e0502212c247084a12fa31ac4ed08b918ce2c8845a89e713cc1b045b187960f1c2d84631860e0a9a317c0770335135629984d4889f00dc0f484470a16126a03fc00100fe106c28f844e8c5b0cc41584183830600fa25cc3970495107620e84b9048d18ae290841e82470f5c1f640e781ce02ea090c1210072048a314c289055d189e118804b045d102e03b8195079a0a62204c40b07861022312c3e30369188e1e383cb080d18861b2861f8b12064a30ec12d0a95186e29484cd8a3a133230cc3cb07dd02de05b81f9037d0a6e14582eb053512ee25d82468c2f0214300446b86fa0fd2218c43108d518560c5819883db0cd420a41eb83d607b2309c325080d184618c860f839a0fe2306c1d507f1182e2fc821e8c130c64303c1d307f1181618a811305020b2c1ae41f583e607d401f450d8a1a13f2301c5ab0531180618c82a28bff0d9427b842f091a066a233c52708cd17f62ec819a8bf70d4c1ae80e3023d17e6131826107e917060cd8489891210ac2e045f787ae17d61c983ec8be716741b445f185fa0f741f745ef87920fba234c4cd0a3a11a22f6c5150a5507b60f6803e8bd713dc28a84ce8bd313b429640e182ce038401f45e7885e1232236c43308d9120e28a84828bcb143c2f1c52709e5178614482988bbf0cd415945dd88a21186290846088ff149c23f459d8b3a13ca2edc197091a10bc27b83648bb315d425045d78b3a119a2eac2c90ab9174e140835c89eb147427a45d183a20fe2154c083055110b621684f506cd173e16185608b6316c4102450d8a6614322e6c037048e110c29084ba8b970c3c15145c986320fe22e3c30d054517162cc820a8b87129c275c4ed09d51706250820a8b7f149428745b1880a14c62d8853089ff147427f45bd85e603fc1a345bb815606da2dcc5330a6116de27f851d0a6d16d605c82e08b6703e410544d98a3a13622d8c533093d124621984908b5f12242d6c52708b116ae268848e8a330bf41f743cf8a320f3a224c0370042110428f8434885300dc21484488b5304cc0c945a78316169609681928b47040c10345a1891614a2268c43109a1167e0c581948b3b149c250459b8206081c1f785998942149629385248b2f0a1c1ac459581760b822c9c53309f9164628e84a28b1f031c062802b015e02b42c6c001006e107c290844288470004210c4230841162e1b08589891a161e28a84f68b0b062c0c944a9886612a22c1c1f103f6075a2c0c527099515fe030819e8afb000412384210a3612f22bdc30d07e9122e216848a8af30f741f64577850e06141df4427800210a421345758a4e12222b9c115021600fa2b8c3090636092a2b7c17b0409) (q (ReplayFast.packedGroup 6 0x1e0636786da80ff0f1c03f814089070f1c241820a8eff157429f83190ad509461a3825106911df622980948ef7084431c4779820a1c823bbc1c7037d0ab611182ac8d230e1c3484369841e0da2319c2510b99184e309819a887310e400f45b18b6218cc10246fd873e05fc37e465781f6195a3b0c3150ec11dd615c82b08ee70784103477182f217323b7c58906c11db60b9812502a51dae09686b30b1316242c2461f825a187c35945b5861216d22f2c17b071617943a74599840a16642fb476981b6027a3b3c39f0ad916862d083608ecb01b420f476380ee14f237bc567070e15aa361c06f01f21702228c45107ed1a461e183ec8c3315d42928619032918a610582070336064c0be86ab0c2701e427045f580ce1a422d0c39f0bc9140624585290be911de09884e088df0e4c09983dd0c2a16841f84455817206fa1e9c44708aa02521a1c12b0845041e237810684570c1c1fa418980e211da026c2f107ae0fbc29185b90dee135414483d3064a14a426682950a5a13ac115861302ca18a406d834706860134127803709860e7c13c4187830e00ec0c444cb8302140216ac3e705a911de17e84ca80ff11dc0c94005800a01fa10ac2150d8519ee143835b06a6015433d4239856e08e41594761839a0ff231fc0710c7d1d7e139810506951d760fd84128eb70c1417046718b0214943384759844608ba286c50d0761037e06f809a8eaf0f440f183a70809113607f82f308991bf61c386fc8eab072c0df43eb89a214a41f5444d889a0d1a11ec5810cf9074610f823c80e7072c0e8855303c2155a00bc073002e02820a3c4bd028e11122e3c2b90b8d1d4e27a836089830f5c26044dd84460f4c19284dc8e070ae418687028ba70b142e943eb8ca20faa3a8c2e906420d1a3a7c38b0ce513de27b85f68e8304cc1c987410325106e20d84ad0431013e0ad834b068e013c06e84448e9b01a40ca474b86360e5c1fe474985020efa1c1c3d9070517be292858105e217bc32947478a62168a3a2c2f1068d1d0e0338075083d172e04285ca8e830f2c1f645eb8bd6193a1c6c38d07e51c760be871c8e7f161c232465f863e197a39ec06f01f216be2d7819a8e77066c0c9807309c11ce62218445083e138403281948e6f0bc4331c0770cc614bc2948491099a186a331c0770c320fbc31583c90cc51cd6096813e8e67083c153436d84460f541b6438187021cca280c1710a021734399c3d907d91cc61c383b0873b0e841ce85cc889b1134274472587a21c92397c3d309e70e7c27946438206190a396c2e307dd1cae096858a8e53178c232472784e20d22392c39f06d51c8e01b843b005d1c860c0820a8e370f7c38d471f85120ab238ec10504151c6e1f085cc8e330c1c15146498266192227ec4fd09e1140e1ea84f289b709c41d944d787160ec2228c26707f111362c0829684630b8c1fc413d89ae136c2f1844d08a20d94118813d06d913761b5850309fe137429b82ad07921bda38bc5eb05291c562c5819a8e2701dc388c13303351c3e03d819a8e1b0da4385c20f053d1c26346848c899703e414b84cb013d115e1578457013d1c1e18683f88e0b05fc34946fb8bf2087232fc6fb082116462c8820a8cab12a42d1460381ea081a2d5c6530b560652289c1030cbd065e10385d90d1d001e03985c10416001c289400980e6002405084590aea16040cb80110c71002600380090c05060e0c28182875f08441ea82230caa178426484cf0b2611341b583af045d102e2ba85810815180e30181968d4f0f143534703843a0a7a380c30b04fa0d72148c3850a4d0a3e14782910af91bfe047808d0b19014602880be8dfb048c2dfc5bf07611bbe1c3812d0c5e12342ba848b096a128429486ee8df70e6c1b546f988ca0e4c2c3852b07d91bde1e98325080511961c9852686ef06d40db83770166119412345b382fe16ca077c0ad01de03122cdc2f10b351bd613b83b28de704b40cd46f182e61b7a0b7c16f03c60812377c17f07621ba41f683f3041608141ec83db05f603cc0b285cc825f085c097836487070e0c1f646ed85160a52375c3a508091ba60be86e78202082a22fc52508bd1b960808444897f005425f46e387920f941f38253048d1b8607982068dbf040c105412782a60554093802e8dbb078436dc17f04091b6612583970aa91b5e13e835881ef006407b80a08dab0a041ac46d382e6082a368c4e109791b3e0ed81a28d9b108c35546cb8032040405046c981fe081a16cc25305b11b1e0f0853289c70b941a342ff84a2093c14e4253852e094c14c42d9884a138c17f42d5851602c417682d905160b5414b4001800202520f3c3e30652079a362c0770d5d1b0e09a83648d83078435fc6a90a62081a35ec129027d0dfe1bf83608d770a2c172829683cf079c20346b9804e016235bc3d30ac11a8609286a10325120e2ec819280bf0494317848d0906123c0ba815702a600b4015805e8d6b055c0a9802f028a107421d4645891a161c34c408b824a191202fc0770316050c0a284bd048e108c214828d015e022c02f443f895e10fa357c59f03c21aba359c12d06c11ac623b8140891312242cf46af8bb2081a356c1250b811aae0f181e508891a9610881410d4a11ca259c4b304611aa61f181e10c25115e26a84568bcb17941d846a780e20bcc14b44b38966) (ReplayFast.packedGroup 6 0x18041df8566829b006c1af814d0476192a0a6c01b012e06a405480ed0212044401f81a303ee150c2a9861d027b17643b9401b835e006a095c14d06c10416108871706c9006e0d4855700361592052c6850b09006e00d854a80fb084409e401b80fa15b409585d50aba15ac2ac82bd0ac2150c26e83a707460c940528173024a08ac21f81e505ea0b9c2e6810500361642095c5430ad60f5c02682f10b9e142c2ac85230a5e14a429685b90952133427587570c061d7c2d58443088a04ac1a18765051a194a03ec56d0a8601f42ee853f0baa15742ac82bd04e61582161c6c10aa502de2ba85810c3501f603e80b70ac20b0c2a983e303c2062c35485390952125c3b981b701da02ac2ea80c107d20b343bf83c50102033a161c5d5039a172205bc07d016e173c192822b03b602940d1422b82e6177a05bc293059901f615e82c30ab21574226807d0aa607841f182c30ab20af42ae8225012e02dc2f38406816f08ac29a407d857a157404b80b702e604940d181db03ee14cc2d8803f093e12841d380410b7215d42d2819b031a188c03e841f0652110a337c3e303160f3a023c047020d198618480ce82fb05f4355465d81e203f422246138686184a32cc17d00361972301c1e50c0518de192871e8c4304cc309c613032517262e482cc8b3f1a0c2cf40f581ea0d1a139c32504e5180636e85d98bb216122efc205093e12842dc85750c461692298c1e10d9214c4354427381fe05cc092820b0b82127c25084a700f216e42ba84eb0b4a0d2431184e104e61aaa18bc54b0aba0a2418b405b824a05cc243849f0b4a066c102805b00fa1b3221fc17307ae0fbc29784a9087d113622685dd8a7e171e07f807b0b5b05cc356444d8b5a15ac0e68553024a11322d6c2f107ae0fbc297852d095213ac0b7875f024a16ae1eb82f107de14bc24885230b72064c0cd805b00fa107c21184430d560ca4334444d8b0a1764363443582e605021e3c6b70ad90f0e163878a862f01ec226422b8bc61a6a00fc2eb0d690026004853d035a007a03fc3f504560c5a00fc0090a7a06bc2ab80090a7a1de43c880970b8e007c2b5854303221874004853d07860f1c0c9848b0a5216b41f7401f801214f404b85430b8e002429e809703220f1c30e85ab0c3e064c2ef837d091a159c2c3833b0bba1a6410b800900820f1c0c9848b09461234217817300fe04fc00f8137086a068c01b81db01ea080a2eec0090a7a157415e822b062e17722efc3c70326122c25187808b8f177c2b245ad85e2157415e82f88b570f1c31045a9804600fa26dc17f09b515de0d7853c887f1b3c10242f985c60be415180810a7d0f160e686c70aa50d7e112864a830b10fc10c400980120f442b68791066a0f141e183c70aee15ac0c2855d0c56123c24584d10a521dec34885590ace0afc140872d06a506160c2857700120f442b68791066a16ac14982b90eea0acc1af809907520dc4140803f0cf60c041a941858aee15ac00483d10ada1e4419a85ab078a0f1c2d4855d0c56123c24584d10a521dec34885590ace0dc40c245a98aee00241e8856d0f220cd42d5829305721dd4159809906be060c1b8874886bf15ac00483c70ace1bdc348852f0a52124427a819506be0184037820f0cb214fa2bbc00907a215b43c88335013a06441e283c70b8e07b42ae86750c56123c268877b0ab20afc14183530a030c441a2c30304950b96345824a830b105c2bb8674816715cc1cc825f06b100262d580090356155a004c79105561de41a2855d00ee15941e183c70c5619bc243848f05e60b9424986350f0e00240ed81fb0aa606dc06c80b2801315941a2855d078e1de4315848f0c6a1e1c0448791013a002411285ac801316ac39b856b027608a40048567067606141428371082a14041e04345868a06ac2d54501867212e2241c1fb03450d161e383450b520f0c280445d8dee0fb21a2c293078e15ac1a2806100de14fc3bf866107ea083c1be8636868b15942b5877907aa158414985570906159c19d8601044a16ac0c28103013a0f1c0ca845d091e004c31a843109d6027c04482b7063e0ce425c83f505c61dfc18c8345018e048413586b88c0316ac0c283c705760dc401282850c020f04122819506fa083c24681330d19120e24185648f071dfc15145ab8b56150a32bc1ed0ac116ae2d587830ef20f5432b85608ef30f442b6465783e207b22d5c5650cae1e0c03b83c5078e1de42d5856a8ef319bc17182f307f21cfe0e9853e8caf15943c181910aba1e443bc8559003a187432b856b078e1cfc0c946578f26172432b479383a6195e32b853e8ef315743c987790ad51e4e15d81910c3a1e142ee479187aa15823c7c3f908a20c1c12545c7866a0ae418685c707f20d5c06680868eeb157411283d50ac20cd43ba4783813a1e0a19dc675082a104c19d878d875200fa3bcc3c70e7e169232bc3c70cad120e08184828a2705ec36f407f824a01fa004c3c70c56122c251848f0c6a01dc1e281030a26191c00482070ef2082c06d815b08911bee18386fa80ff05cc03f478b861a1bea28ac5150af5120e0bd813309051e261c085cc8f0f01dc323460180c201bc300853e8f0b0c1c18bc31704951bee37d829e8bd717ac3bd473f8e7e12322eec3c7053e0a8c030820f0bb502ce02e80b30bba02523c1c1910361))) (q (ReplayFast.packedGroup 6 0x204269807b02fe07940f180230036082c243845301fa041c091809101260ad2083c3c9020d048e0bf81a90a96082c07e808100f6076c09181670ac1048e0f281e3006e130c26f84d305120abc12984010a2e14140bf804b068213cc37a40d781ae15aa083c2530e3503c607c8071013d035e2b38171074e03c409183d70a4614bc2dc84a90cd2101410380d70742041a078c171074e012c1a0812301e214ba0b8c1e503c60e9c0b881af0a7a041c091c6f70245041e083852e874f05c40d3854a873b0f7c1f080e38792038a1bbc54b06bf06a429e417182e2151416c856882e305c437e854282e30f5c37c8540826b134c2488712820f12a4248813481e303c4083416f81e605ba09ac62f0c5604d4270873905f21c82078c4a909220814103818102e203c209cc47102710d16099817b0d850d0e34e85b70e5d0cfe00e817302521a9218bc1cb07f211441a242ff862a183a177c0f900e20bbc28c42f981e61b92083c3d70a4614bc2dc84a9080a19a410282070742035c0c08106853701dc175829b0cfd0bd610584a1000e0a8214dc07705d60fbc297852909221334315829b0023004427042138cc60bec03b840b04260a82177c51d013d0a86292838105410b9e1eb86f885b305fc118414f842212542f1814f03690b3625c824b055b0c441fa414f8c9e053c1b242a58252054a13ac3e30aa6072c136c3f907ee0c0c25c423b85120ab211bc2eb07dd08c609482ee841305b4166416f8202110a025c56507fe080414982e70a9603d409483ff04020a4c025407580ea0a92025c2e70a96069c025410988ce1162025c005009614f42a1810302e615ac17885c50a15012e025856481c70b64328404b85f2012c17a81d50a7e01cc17980e281eb069c2a1404b8096078407a82f30212154a07ac2f50206012c0f081db05f2154c3aa80ab034e150c0b9816f0a7e01c407a410982de14fa07ac20b0bae0312025c04b0a7e0bcc17a80e380e2040c364849f0942128c25385b908ce160422d84eb018e0a7432880a1021203d41a58257005208b411b833e80970be417a804b0ace05ec081820901c6040c25384eb047604242508581093e16e41a58275046e0f241ef85f5052e091c03a8426809708c417a874705ea0be4136831702060eb408480f50696168c25084a30b02116c025857f05fd012e081833f009615fc050426d85ea0c5c17a81030182042407a8347069609b42d1849f0942128c24985810686154c1f185f504220a5421683cd06ed0d0e18f85b50e96092a19fc279098a130c255803707be1baa194c1730a110c5e32a84ee85f30b9c2a542f5800a14f2177c38b0b410b9e0278556846f101411b8406859b0e0c3b842b5831a0f3a152c01501410a862ba8619032a0bac368428582661612139c173024a17f4101426f8d1e078424584a30add091631584770c5d090e2ba871284770bbc137834a846f0ca41ce404f8aba013c00285650a7a1cdc2b5404f800a14f42b2855d02061b142a9804f05c60bcc115c60f0a7d025610b86388043107c21b8020809f001429e85650aba01dc08180b70942116427486030b46082c3238347009e0c94229809503ef06340fb40f181e208aa119c48f09a21902115c6210889087e1c582710a3503d619480f483ef01b40fb4193839a064a049c289051a024a0fcc26b0ced07de1468664832702e433040e385c61832002c0050ad9003e0cd819306ca0d840c6800f01c506862ce874e800b06bc002417d873e17920b7c1cd0ae20fe2054c371015102960c580a4829b081c24f84a10b7215d4311819281530a1412140a381b60aba040c4a90922008a02dc39b0811001600285648047006c309818d0e99006e0b7865d040e05f410540058aae008c00d855d000a154c1f181e100b6028c040853f0d92127c2dc86a9080e19ac2b0405b8aa6157400d80a90ad6016c2b081a10d5102a62a981e10aba02a4364849f0b721aa402d8560815315741f48782800b008c2ae81a90a860014040853f01fe152c03086d3009b12842ba861d0335001601181a90a96150c04e804d012e02a42b5814d0009068629a852505f2142a002c54b0a8617dc297849108f20012026c0230aba006c02680a9022304442b5414d81fe130429784a909221874314411187ae03ae37c85428153008c2ae81a90a86006c308853f01fe1b4c25084a70bc613ac2b080a90ab9038e12a841a815303fc192834705c60a84107861d06c9016e04b804d856a089415982a3054a0b6c119833f01c602a2002c173024a16940a0819b031a0012011c5570352152c2a1802301460184092819b0916128c36785328047155c07583250512008c04481a1055e137c26a84d90952139c29b85bd009a1aa42b585430a7e154c1e281bc804703ac19281a90526008c18b853e804703ac0d4801b0a86152c02d85530046068a02dc6a90a7212a4248877302de180c2cf85848047152c2a181f903ee00fc02081110152008c2ac82230c6e135402d40eb8ac206a4075854a82130c8427140eb81d617742a140eb829a006c084809701d6059e04b81a28213006c1af81090266059a084c01b06be025c14980a901da0424088803f034607dc159831f067e092410f824504d60d2427784a90ee6154a075c0eb0565059e04b801b056a16a411b81a302ce05a40fb85430aa6) (q (ReplayFast.packedGroup 6 0x152c004804f00ee0d0415f85610512025403e80fd0c5e14fc243848f09160c542dc84d10946048c103840701da0c7c36a4095810e006c2b38017045200140ed81e103ca078c2a980950a7e04160e6876108aa12e204ac0f900ee04cc2d6862f0d861cf4247817909a20254224404b8aba006c2b380870256012c29f81d50209012e00d8567010e005c00280f900e2081c24f84a10946160422d80a1013e04d42b286a7009504d62c085b900e20ffc15f82750ac20f1c20282890cfa1784046825305da085c2be83a50dfe006407a412b810e157400d856700e6041613680c387a2012a043c0050ad6021c2a58137020902d62e5853e8153081c10280f3020205b410484450a5e124412240878ad60b9c07a4081839a021a032c0b50185016e14080a90bf501563858230804705fc102845f0941005e002855900aa152c004812b0aa607841f1818b0046159408185a3093e128c25384930b72116c27581b70c4a079c2028407002e01941bc815f06421a541a5842108460bdc25e4023810204d4011805a825701542a580050102008c09a8133037a076c07e86110a7d0196032805d013d008e02a854b004604ac2a9402380aa152c0028081039a14fc03780f9026a008c15581330336123c246848b0c6a10c42c384a3029a15942d186c3013e078c0bc8195018605441b0414d85721e2a09ac0550a9615742ac8005014b01dc09982110bfd01560d3800500aa159408185430326156202ac055010209b42b3801b0aba016e01182b9061a0a7c137870280ab02040ea853f0396154c0398023000a0274100864d093e16e4052830d05721c0c14f825b04c604d42b387010bf60d4c02a831f00b60ef209ac08103aa14fc0e5855300e60014326849f0b721a8a052c0050c9a12842c083e30ab21574108807105320f340a7409183c208ba011c561000a02942b28103058615840528565064a001408180910a96008c099814c804715640ed800501021584048854b014a15940818133035e008a052c091026a154c1f181e10ab215842a58553031604cc2c28487092606d40a281330b0a12342c38361014a08541ca828e8257062c1f181e102661614243848d0916124c2c384a3036a04ac10241f983c204cc2ec856e826b02042b080910a9604d42ae8707010200140e6853f026601bc0cd848d0b0e145209ac0050ab20a2409a877a8123069c2ac80050a8600740fc80910ac907e60408559000a150c00e82a70aa60784157826d03f2152c0b9823e83f300740ea81f90a7d0abe153855307c607842ac85610686159a153c0810ab2150c002801d054e152c30e873d05fe14fa153c081055e0c342ac85430ac2072c13683fd0ace0df40bf82b4843b0a9c25d821c856b1cbc1cf850c855f150c2ac8005067e15720fcc0f903f109be13183fa847f04b435885a6845f040c35f422d803a07e610384a308ea0ca2048c103012106be192806f0b5e066c247848d09d6161c1a4822d06c9064e00e809080cf18ec03a8067084d0446175828b0bd10206088856b034e02042a541058bee04cc2cc852f02da041425486e0826f078c0f285f7026614bc08284a90922082c39d82f8812304a4048409381260a9a082c5f702f214bc22284910e750206099808081fb03e403785fd040d02460b9859081030e4c27b4005800a0d7c03ec1330a95001629e81af01020d7c2a580fd00fa00241ff82010a7a0014048830d058e04142b382810ba60d4c076831f0299041604080fd0a8605fc1af854b0a7a01f400483ff0402001416386db09520412040c0fd00fa0d7c2a5800907fe080429e800501220c3416380810ace08ec2e9806101da0992040c35f0a9603f42a1807d00120ffc100853d000a0b1c1a0817f0102041628b850509f60eb41ff876706e61c941d981f906c903f6048807d06be152c00483ff040214f41e18004812315dc088408183c60794254847901020244105407d8a7a06bc29e835f0a9600241ff8201000a15742a1812d00fa006c2b382e70ad60414246848b085e161c251812f06ca083c10885590326181429e80970a7e05cc0a0813f026e068c0ed820301fa10e432e419386be152c00483ff040214f4002855d0036159c1408227047e004c21a41058b0a066c2a9806100f614fc0898761032612e203ec2cb058215642b0822304220a2403e8365020a041c27884f906560cb42c984b706da0dac1178627026e0e8c319423b8e3212e42bd423182520e2c2f9853281af12e41fa4091808e0502014c7290941006e0488029003609bc2a940918462152a014c0290462006c2a58077012100a60ed80290046035a0cac0d900ba0f4a014c01b00e208c42a5823b093e12842dc8575032a0f2c34e82310a96006c11d84a10aea119c0d981e500da01c407c824508c61aac01480c3018e0bb405a423b8476006a132c54b0b5a150a11dc0f90c7908c616c80f483830afc11240d7875a0f4406b401b803600241bb41a18b5208fa0b8c1cb01fa00a42bf80c30156070200dc53d075a006c0d4854b034215ba0b3c177046102ce18a80b282470f5c1ce40a580120292083c3d5047502a601280a88127099410e40918ade12842ba871080db01b40c681948037035c29e801b009b06bc2a1401b83c2154c0ed801b004714fc0e681bc803714f40d4854b00f6013429e81a90a96) (ReplayFast.packedGroup 6 0xc4025408785e60312025c00b03b6021c2a9854b03b60a4c02580b5801615aa025c1cb082a0fe4228804a810f158c2a4854d03960fe422882dd0495012e19c8571063900c60f685630a920c5c2a6400b800a15b4018800b0221000e00184488063048c004807700960a2404c866305fa0bec175803101d6021c0ad838f01760e0405a409981ba036a043c005089e021c245868e809700c4091804b0dde150a025c1db0682035c2b083350062012c2ac82bf013204ec1cd83ad0246002c1f481db0402092c1d582d30c5a056411080bd03be154c0de84ed0172076205ec009000a021c24584ff0d1e07a41b781390931021e2518529010d026601883ad03b6092413d83ab02b200f404c81df0aa606f427680bd019603241aa4099849a0924018812300ee04d429f80bd01f213b404c85530302122209ac24d00ee0014189835501da02640c0820b091212840f48575048a126204cc077000a111422783dd0d1e122414d848b0a52132a025c3350246084c287822907360894025815b0e61012e03b821308b204ac33182fb05d603ac00480050132113c02585cc825703543b4404b87b2012a04cc66305f60bac03b83cd056e18ac044848b013e14a407987888063159c091800b03b6198c17182fd004b104c1d48415066e07b4345829304020274125853f013215cc13e80310a0e0b3c01281b08247002c2a541118a961cdc2b240db81aa036c22b40eb8cc60bec03b810103020bd2066c24b049a173205fc27d0626105c1ac83a90ae5026620a8413066e1e32043c3810102173426586e68017002c002856c808b027404d400b810e154c0ef81dd03b6154c002800b0a7e03e403885f105fa14bc294852d08da133427580c7018a19f405886570aca02641a5832f008a1392005c55307ba002c2b2810305e20fbc2978529095210cc26685f5034e150c38e80750b19002e0058552812b1054209868b066e02fa005c0c107ba0a4c04e81ed0ac20a2404a838f02f60fb400585c4812b159c20a84130d160ea419b8573049600fc13e831300620d7416780eb004b060c012405582d605cc02a805880170f741f68529099a14bc242810102de10f404a8155019a002a04ac3dd028a1d0c04a40bf875215cc01f824b062600c405f4105820a02ac0e141058a7e159403882fd0cae0314234867c81fb14bc24282a4819b0bec12b8294810f021c07c80cc816b057405a40bb82ca0e3c2df40b5883a10ec005847f0a1e02d2005c15502a6002c01740b582ca0ec2043c0cd05fa01c405d80cd036600140ad80b501b6021a06bc56508321582066c1db037a030e0e4853e8177082c25085810a4a194428c40b585de0f240c4408785fa01c40f4849b010e11640508049088d02662f784e90e89025608882530b99024617d839107e5021e292806507de0fcc33883d904aa1092040c2fb071901961ed823680230044317404f8e26151a012c02500b1012e0c5868680370bac376401780f61c42002c04f0aca001408180870036012c29f80170a9604cc09e86110aa5005e025853f009e1594043801b002e001430885530122158415d8616809f021c00d83e90526012c3bf853f009e152c032826d02fa159a032c01700360b1404381cd0aa607e42b3823b019a174a027c01700360b1405a804b80ca012c027854b000a03e403786af0aa604cc07e81db03790196025804f0a96159400280f900de1abc2a9801b010e027409980650f0a02041514065800a03e403785c102f205b407e81e5088611840cd848f09d610c431a85ad0d5e006c00b822905761cf43a8809f0ac21124046802b00c901ce1a28566809f02542b2800501f20304043801b009e01cc0d3854302e604a410584a10bc61e141fe837d0e1901ce2b280870036005c00280730396081c2a9849f07c602442dc856107a2101c18f82b3013202ec32d8785053e086c125404f875a001407c80870036005c11483ff057615841e383250a62154c0d3854302e604a4105849f0942129c2dc846708fe13ac0b883490ea209441a3827905c6131402784ab06fa0f7c0a98379080502562b28567000a069c289842b0a85012e043801b002e0c34162804b0ace08ec13680610af60df414f820f033a152c03e805b8e12066a025c00500960d142a54055804a150a025c04b002e021c00d82c5061a069c02a8542809f072c1fe404b810e076c0f08073037a154a00dc55d0036159c0438017000a0ffc100804b00b602542a58009009e01dc1a0828100fa18bc243848f091616e426884a3018614fc18a835d06a603b418f82730406150c0b58371077e0e6c091840c818700142ae80950a96002410083ff009e006c2b38017050201f4317848b094612342c3807700b6012c07c82030e7a004c13981050a860df41b8866c812b15740618017010e157400d85670096016c14080950ac214041a9833101ad04160b5817307820dc42a1405b800a005c043855d0036159c02581db03c2154c095854b001208041ff804f00ee01f4082853f0502152c04e8201018203e4361826502d60dc41e084b906060d4c02d8331044d025600d8567010e09d413681cb03aa154c29f80f5000a01c407c828902e6080c24f84a10946160422d825305aa03c43658075011a1bfc2be8143070a0e94225404b8aba006c2b38087002e00141ff82010096)))) (q (q (ReplayFast.packedGroup 6 0x159c012833b055615941798201013a048407c8043082201141cb83b902da002c269863f006a1562022c01b003e008420a81fb0aa610441cd816b0182009419d80410aca0bcc100809d024201c407c8293009e092c1698045011203c406b84590c6a02b42338581018e194414e82570091011615982b7008a0b4411a83c0809f05ac02082f300e203e4126825d04d2016400980a108b218d42338581010e031c0778651016201260b6815102960dec2e6404382d6006c00f856706761594179820101820274090807101f20a4c19c831d04ba09a402c80130142116405b80238046152a01ac03500a900961fc83f509720ce417084150376039a010c56500e2001c02184a10d91007e0248675008207f4012856105121e4400d801f075a01c407c8007075610441d7817b063e080c22b84a1094602342c085e308b6178428f80a1042e0082024c0250ac20a243c8801b00e203e420a831f08ae02240d14025803e0eb40f681fd066a0eac208401f803603042b3801f004a0b32018c203047a1282012c025044e0a4c04e830306661a2c1fa8099082219d41db83b900a60d4c167860b04810096064802503da07fc1668303009100960fd82e4803f159c00f801b01f215ac17e80710ac219f4269846d018e001c2548203051200942a983dd02a217b2012c01b0ad60d0407c80c103f6041200fc33b03da07ec19a856b003600941e681890112007c15b40258ad6154c02082ab01f2001c0128203006215aa012c3dd05fa01c407c84a1004a119c29280c704b20fc2018c2fd00e200c2024c3350b29011615b8239044900c62a9802308de152a012c3dd05fa01c4003849f0942128c249846708b606d407780f10b020a5c2fa828b0efa051a011c17301e9007e0e082b2803714fc011801f003600c400380250d1e122c25185a30ac900c60e681fb006100962a781030049008e29f801f00ee006c17f80230aa61a3c0c58487091e122c24984d109460d041f4800702f6080c07680f3020201142b082890cfa094c02781b5036e05140a182d70b99011618a834107d207b419a867506b209fc125804f0b761d6a011c01b05fe007c0228487091e134417f834100ee00241f48023009215442af818b05120f3c027c3e507ce038a024c31501ba092c0658675066604542cb4023862a0fd40f6833503fa1044059831500460fd2022c1910d1e013a012c007032e154a00fc01f0a95008e1d483b90ae60d6200fc53f01b6006e2b5801b0222006c00f854b0ace01dc01184a10aea1494317808102620a82011c0070add007e2a58077003e12842ba86190d1e0b8c2a981fb0049007e003866305d60bec054401b80a215ac003853f0392154c1ee80f50036008c2b3401b8a7e07242a980f5000e0f742cd8565008a07f433a80490666092c00383dd008205cc12683930252007c079801b07e20bac032814302a611f4240849309ea06d40dc818f06ce085c210406581e60e4c0b9816f0b9a10f40a28127090213d4232401b82520e4c297852901fa121426681450286055c0668723042e006a00fc17307ba001c10184a1094611fc292845b00ea007c1f84045800e14fc0e4855307ba166c2b2868b008a02fc1254045800e14fc0e4855307ba166c2b280f500ca0aac19b80450345019600383dd0b3615942b083350a661284251852508b601941c1809107da0fbc123838f05c6159c344855900ce03b42cb833a80a315ac29f80f5000e027c24e855307ba01b42a983dd01ea02540ff81fd0cea15cc02482870666103c29984a10a4a0fb41f7837d05c601441de406d800e01b204fc0070aca166c1ee849d0aa501b62b3817f00da0812024c5730b2e0c1402440998daa0b3c1ab406d8942149422e404984960c4c36b40438ad617bc2b2401183161992003c005000e15b2005c0710866028403880f9086611b407880c5018e010c0ca40078022040c080800b00ee001c00482890132076c2b28415066e01242a981dd0d1e062c2148487091e134404f40498556027404d84828023002c003807700120a2404c80050092116422d85750b02128c315868f0bc2082c008815b093207a2024c00b00ee001c004828901320284036855303ba1a3c0c58489090e123c02484d10852027e37183ce80db002c03b809f0112120a003c1db0cae001c0818564800f158405a800b000e090c22c40078016002403b80050256027c050800702b6012421483d3089e01b40c6828d03ee121c34f83e5079d001e003820b094215d40368000816b076c025c1ed0ac9002e00580b50096152a06ec39706360fd2018c3f90d0200c2025c04b013a076c155817b082a03742b2833701d7026c0d140dd81b614fc07c86df0b8602f206dc5710c19035e081807101e20424043404b83b6068c044856705120aac02584150f2214fc18f80f900e2115a005c00b0ac1032e34582cc81930e5c156404b83aa0322005c0b50016152c0ed81dd009503263a583f90d02092a025c1ed009605ec2b286df02061284251846708b6069c2a180c90a7e01c417980f1018a03dc0ca40c983da15940bd86df0946116c08181d5034602242bf809e817b105418f83470b7a0b8c05dc60d0a7d012e0f685650ace040c19d841500820ce425c83f707ea0754171853f00e2068c04480f108b2119c2c7403188a2092a005c1db0016) (q (ReplayFast.packedGroup 6 0x2642b680e30aae018402480890a7a008400e812d0e6612ca024c0e3054500e62ac8211052600e424384b100920184091807b0a7e025407880550ac20164087826b0eb1016607880b505be15b40678099038a05ea02ac0f302d901262648559006a15ac3208561009201dc29e404981e6036404b82b28073156410880350ad600e4078853f072604cc38480168073029429e80390aa6012406e80550a7e02e40e28067019e032c053810880ab00d402c856a809302642b6813f020e158201cc285032201f432240358142039c02e85d100aa01d429e854b0aba04cc02485530d1e12342c380350d32156201ac0390ada01d429e80550aba0284073805d0ba2152c02485530d1e121c05f8035051202c42b040498142039c024805c816303cc06b40758142039c02e860700ea036405080e700ba04542e88055016101d605080e700ba174402a80dd022a01d408682490212032c16f80cd016314fc2a585610ab202c42ae40cd83a600cc06840b180f608cc00b405580ba02840738055022a022437d405580ba028408b81c70c1214fc09a837d01ce174429e854b0aa601bc09980550c29017601c80990ad900ee03882d48073056c1cb8127007600e402e811d082900ee0ad8397023100e601d80b1007100ee1cb80398072092c05a80e702bd00e601c80b5097200e404683f4807300e4066841107720fd201cc415027a00ec077811b021e04040fd811b00720eb41fa85950db103be09e80ef000214f4082811b021d03be077807f0ab903be09e803b072e092c0a0810103f6157408b80730296075a04cc0050aad0216042853e8097012c2b640598266016203ac0e702c100de04c853e804701d429f401b82ee008c25284b5094611d425085e308fe119c00081290716087c25f803106c6006c0b2815302ea08640b18379095a106c095847b006e018c17480ef029100b62548485040605d40ab815303be0774221802d028a12aa036c01d00d901de03b821102660e4c2ed83cd0bd505ee142855282f30df40b8c76b0aa501ae146806b052d05be0b781a90a7505be2ad8001034a15520b6c0d9021905ae0b483aa80b30e4c02c416582ee135a0b0c0f30219057e02b813c82b7046c1fa40a18496028433341598166105a0aac0bf02a904fe059813e822b02fc08a40a3864e028a0aac0f70221041e1ea822309aa164c32f8106805300a437841518396045a080c0fd0201053e2908692829b1aec2be40f58196043a02ec05d01ea043a0a5c081022e04d40ce821c828f02fc08540e5860e0a7a026c0e505c1004600881ab0a8500462ab804d0a7a0014008856c828302d4073810e8263036c09840f7820a03dc01f413f81b2012c02b8674827b19d420a4139820a03240884045808a0fd209bc073017e042209ac08107e9009625a858706c600941da4101812200fa058c0a107e902be05780b10af9035e06b810a81eb03d4080803e826302cc15840038006169a032c06f00c904ae10c84af0979049e05a824a82471d8c2ae4121815a0422032c17700c902a605680a90215047606581f480af043402b810a8237028408cc0e70495045e04083f8822b035406e810882270e2c324411186b61592087c3590ac904361ab856482170d4c2b2410986ba1592082c1190ac9040608e856481fb042c2b240f7821a159207ac10f0ac903ce198856481e30c142b240e786061592071c3010ac9037608d856481b70ae42b240d98582159206bc2bf0ac903561658564819b0d442b240cb850e1592064c2830ac902fe1408564817b0d3c2b240b7866e159205ac3330ac902ce19a8564815b09f42b240a986161592050c3110ac9027e13d856481330c3c2b2409582261592048c1150ac9023e18a8564811b0d342b24089858e1592040c30d0ac901d608b856480e70b142b24025849e0864012827680db05cc284872908e5019e0f581be80cb1bcc00e8697091901761d481f3082d016617e807b00b20664247848b07d501661e583cd0bd90156099858a80a701bc379405180de1c42027c17f004501260e383f8808f05dc25f404586fa0da2021c4790952081409f814101aa05840234035801219ba003c387025a001a018c39502ae095c1b14027801213f43594025895e131a011c0ff04150086008853c803f063c220401b82ee1af2008c0110a86006c29f80010aba08040d3854b00e61e3c2c181d7082a1e141fa84b905be13b200dc56b0022150c0d3854b0a7e01bc1c981330e29004e09985890e9d004600085430aba004418c846b034e152c0998013000218442ae40138ede154a008c5430ad6069c006c54b00170e4c099800786c2162c27a85290e81000e2468587072619ca000c0050ada080400d80c1013a007c090807101f2001c2b282f3004200041d682070942128c2538467016e116c27580c70a9602841a58027017a004c135867500b2069c0c340018036007c2b282f300e203e400380010ac200c4000856100060a2400d801f0aca0bcc038800b082a07ec2a980110045002e16d833d03fe03a40d140038036007c010856505e601c407c83f506fa19f40b9816d02f2134c267843308da161c07880a1018e193c04780028003006c00f856505e601c407c80070556002c10184a10946119c2c0845b010e031c14e80f101b2017400680008017006c060801f0042) (ReplayFast.packedGroup 5 0xc00380490a7a03e40b985670086119427884fb0b2612a410181db01320e6c2b085670a06156403980bf0346026c06f8097022101261c3817f0a7a16cc25084a50a4a12d42bc83b10aa60e6c03a40218042152a003c007009215ac026c0350acd01260018007009a020c2b58049010201b42fc824a809b155c00180070a9605fc096856b026a0df43a984a30a221b6c06683b0800f06a400340038aae1574000853d03521574012854b025a1c3c001848d0b0e1d3c2b340078a96000c003404380aa033c06d80a90496038c026810d00ae0312012c5430116155c047856b01160094069853d0aba00dc028813701720244021803e80a301442ac404380ee0252012c08b0aae00842a5809d0aba010c04280250aa6030c0cf4025872604a42bc852f0a5612a40128566813b0004021408f811e14f405d80670a95022e2a1809d0166000c059856b01b2154c142848d0b0e022c2b340b38a9615ac04780ba813b155c2a1809d008705cc094846509f612a4021820a80fb01f405981bc81b3023c11540d784e2053a06ac67903a1025604a8098814b015405240d38a7a00042ab40a180f60282026c0e90099011618380450c61034617182f30e7e0fea067c0db00aa0aca03ac075013103361cd81db0131032e228839907ed031e052816b0141030606081d6818b030408f40b981fa14fa048c0910a7d023e047853e816f0c6429f40b5839a14fa059c1c50a7d02c60ea853e815b073c29f40a7863614fa052c4110ad9028620a856c8133104c2b64097816e15b204ac1fd0ad902260ff856c80fb07bc2b6407b83e215b203bc3a90ad901d60fd856c80db02241544007800e159a033c09d0043080401040258dd210bc0bf86430e0a12fc012402b818a00ac063405d83161e14350402b805602ba02cc07b002204942a98615091a122c2c3852900b217c42b54059806a044c2b34055816615b2028c06d0aad012604480488073034c29f402780a2152a00ec3090a7d000e04c856d003a008400180d90166092c0568111021603dc13383a9077a03840ac4003813215b4008813b003a092c0568561006a15ac001855906ea009c1cd875d02f20eea013c2230726009a001c227003a092c0568021013215b406a8003075203dc0aa8121016e09840d04003813215b400880350ad61d740018552804306442ab80990ada008409d81b0803b02642b68557016a007401c853d000215740718073028d00e604c856d016a035409c813c803b02642b680b500721574071801d0112057a00ec0990ada156401c855d044a04c402a80e3016a155c29e8021003a04b42d780ed01ea04f202ac5610446))) (q (q (ReplayFast.packedGroup 4 0x149c30f844f09e20f3426a80a28033152c006801907ea0fe41be80b502e10066006801d014e092a007c12d01fe05fc02785c10942128c25284a700d201e42ba85e308ea1d4c25a84eb0b4a0dfc0078735071213842be865909b61c9c0b18323088900362a1800d0ad5005632185910942006400a847f0bc6055c1b18031030a00ba006c00d0aae00a4001400d8ad614f40d4800c8007000c0d5801f006a000c0d681a50a7a009439f81c7041a154c0118027026a0e6412f810900e6150c2b3854b00ca1562013c5430ace152c2ae802702ee0e2c243848f00be134401d4023803e02040114025803e00d406540238006007c05080bd011a01ec025803506e6089c06a854b0aba01642ac401f800606ac00181a5003e15ac01183930a86152c39580268047000c0d6853c803f000c011801f006e009405680850072024c03981090192027c01940258a960086005856a803f000c0d2854b0266150c2b5855d0726007c29e872b0c5d007e0d680038006001e09d80108007150c0128557000e010c00180210a7a15ac02681510aa60a4c1d6801f0756031c01e816900aa03aa00fc0a50ac20e2c0b9812901f2025404c81db0112080c116803f0942128c020847f0bc611d40a9803106c6011c0a18145083602bc14786ff00c6007a021c0250aae) (ReplayFast.packedGroup 3 0x21c2ae400f8a7a014c247843100de03ec02e802b01a21572006c0010a960024009807d0aa5002639f856707ee0fe400e84b8800f06b4000c0070a86002400680030aae019c00081030a96157400a800f0ace1e3c0e58553025205cc3c283f506fa12e4169819d0032011200ac0090aae000c00d8557071605fc09480d70206000400a40098a7a06a40044019805a13ea007c0b101760fdc00e80b7097205ba004c557001a0064001854b0b8e1574007853d0ace1e3c060807f036604a41be84b900120b2438c80e500c2083c02d400989720df4004800301fe04a40b986fb057a1d4c2b084a30902080c3b6817502ba)) (q (ReplayFast.packedGroup 2 0xd40088017091e123426885870a4e04bc1488395035a001c29e40038a96002c00140098f1e1572001c001000a155c004856a800300040d28002800f0bcc038806b0299000e2a580210022152c00380010006003429e805301f601bc247848d0862161c148852706fa0e5403d800f0aa6071c3bb878f0156) (ReplayFast.packedGroup 1 0x800302ce0042001c001000a155c0d2854b0016000c2b5854b000200142ab855d0012071c2a9805d0021000e2b5854b0006000400285570ace)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2207824 : (runProg 5 (evenMask 217) (s2207824,get4 s2207824 0) p2207824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h27 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113 h124 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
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
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u91 := (R (R (R Z4047 u27 27) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have good : Claims4 f s2207824 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1606,Z3231,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z479,Z2054,Z3530,Z479⟩,⟨Z775,Z2356,Z3789,Z775⟩,⟨Z1202,Z2755,Z1202,Z1202⟩⟩,⟨⟨(R Z164 u3 3),Z1765,Z3321,(R Z164 u3 3)⟩,⟨(R (R Z572 u28 28) u44 44),(R Z2165 u105 105),Z3615,(R (R Z572 u28 28) u44 44)⟩,⟨Z807,Z2385,Z3868,Z807⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2815,(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩⟩,⟨⟨Z334,Z1867,Z3382,Z334⟩,⟨Z652,Z2256,Z3670,Z652⟩,⟨(R (R Z996 u28 28) u52 52),Z2435,Z3995,(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),(R Z2911 u128 128),(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R (R Z1498 u85 85) u89 89) u125 125)⟩⟩,⟨⟨Z440,(R u101 Z1936 101),Z3443,Z440⟩,⟨(R u71 Z739 71),(R (R Z2325 u105 105) u125 125),Z3733,(R u71 Z739 71)⟩,⟨(R u7 Z1146 7),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),(R (R Z4144 u60 60) u124 124),(R u7 Z1146 7)⟩,⟨Z1557,(R u57 Z3117 57),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1631 u28 28) u64 64),(R Z3235 u64 64),(R u1 Z39 1)⟩,⟨Z493,(R u57 Z2067 57),Z3564,Z493⟩,⟨Z785,Z2365,Z3808,Z785⟩,⟨(R Z1234 u86 86),(R u50 Z2765 50),(R Z1234 u86 86),(R Z1234 u86 86)⟩⟩,⟨⟨(R u22 Z261 22),Z1818,Z3328,(R u22 Z261 22)⟩,⟨Z594,(R Z2169 u122 122),Z3619,Z594⟩,⟨(R u50 (R u22 Z877 22) 50),Z2392,Z3876,(R u50 (R u22 Z877 22) 50)⟩,⟨(R u92 (R u91 Z1423 91) 92),Z2841,(R u92 (R u91 Z1423 91) 92),(R u92 (R u91 Z1423 91) 92)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1891 101),Z3390,(R u7 Z340 7)⟩,⟨Z681,Z2264,Z3707,Z681⟩,⟨(R (R Z1049 u5 5) u17 17),(R (R Z2460 u44 44) u64 64),Z4026,(R (R Z1049 u5 5) u17 17)⟩,⟨Z1532,(R u57 Z2924 57),Z1532,Z1532⟩⟩,⟨⟨Z446,(R u101 Z1940 101),Z3454,Z446⟩,⟨(R u71 Z749 71),Z2333,Z3759,(R u71 Z749 71)⟩,⟨(R u71 Z1175 71),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4163,(R u71 Z1175 71)⟩,⟨(R Z1579 u27 27),Z3158,(R Z1579 u27 27),(R Z1579 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u50 Z1726 50),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u1 Z45 1)⟩,⟨(R (R Z514 u3 3) u27 27),(R u57 Z2080 57),Z3570,(R (R Z514 u3 3) u27 27)⟩,⟨Z795,Z2369,Z3828,Z795⟩,⟨Z1288,(R u50 Z2770 50),Z1288,Z1288⟩⟩,⟨⟨Z288,(R (R Z1842 u44 44) u52 52),Z3337,Z288⟩,⟨Z609,(R (R Z2217 u105 105) u123 123),Z3652,Z609⟩,⟨(R u22 Z881 22),Z2409,Z3880,(R u22 Z881 22)⟩,⟨(R (R u92 Z1446 92) u124 124),(R (R Z2881 u52 52) u64 64),(R (R u92 Z1446 92) u124 124),(R (R u92 Z1446 92) u124 124)⟩⟩,⟨⟨(R u71 Z363 71),(R u37 Z1907 37),Z3424,(R u71 Z363 71)⟩,⟨Z702,(R Z2275 u124 124),Z3713,Z702⟩,⟨(R u22 Z1092 22),Z2472,Z4061,(R u22 Z1092 22)⟩,⟨Z1539,(R u57 (R u51 Z3010 51) 57),Z1539,Z1539⟩⟩,⟨⟨Z453,Z2028,Z3501,Z453⟩,⟨Z761,Z2341,Z3775,Z761⟩,⟨Z1191,Z2692,Z1191,Z1191⟩,⟨(R u91 Z1586 91),(R (R Z3183 u30 30) u58 58),(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩⟩,⟨⟨⟨Z158,(R Z1734 u33 33),(R (R Z3263 u123 123) u125 125),Z158⟩,⟨(R u91 Z538 91),(R (R Z2141 u44 44) u58 58),Z3609,(R u91 Z538 91)⟩,⟨Z802,Z2374,Z3833,Z802⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z2802 u86 86) u114 114) u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z1852,Z3353,(R u71 Z320 71)⟩,⟨Z635,Z2250,Z3661,Z635⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),Z2420,Z3886,(R (R (R Z938 u3 3) u17 17) u27 27)⟩,⟨(R Z1471 u30 30),Z2888,(R Z1471 u30 30),(R Z1471 u30 30)⟩⟩,⟨⟨Z386,(R u37 Z1915 37),Z3433,Z386⟩,⟨(R u7 Z716 7),Z2299,Z3719,(R u7 Z716 7)⟩,⟨Z1129,(R Z2485 u128 128),(R (R Z4111 u60 60) u124 124),Z1129⟩,⟨(R Z1552 u86 86),(R u57 Z3110 57),(R Z1552 u86 86),(R Z1552 u86 86)⟩⟩,⟨⟨Z457,(R Z2034 u39 39),Z3515,Z457⟩,⟨Z770,Z2345,Z3782,Z770⟩,⟨(R u22 Z1196 22),(R u37 Z2716 37),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u91 Z1591 91),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z1627 u28 28) u30 30),(R Z3232 u64 64),(R u1 Z36 1)⟩,⟨Z482,Z2055,Z3531,Z482⟩,⟨Z777,Z2358,Z3791,Z777⟩,⟨Z1215,(R u50 Z2758 50),Z1215,Z1215⟩⟩,⟨⟨Z185,(R u51 Z1773 51),Z3322,Z185⟩,⟨(R u92 Z575 92),(R (R Z2166 u105 105) u122 122),Z3616,(R u92 Z575 92)⟩,⟨Z810,Z2386,Z3873,Z810⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R u51 Z2817 51),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨(R u7 Z335 7),Z1869,Z3384,(R u7 Z335 7)⟩,⟨(R Z673 u30 30),Z2258,Z3689,(R Z673 u30 30)⟩,⟨(R u22 Z1025 22),(R (R Z2456 u44 44) u64 64),(R (R Z3996 u60 60) u124 124),(R u22 Z1025 22)⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),(R u57 Z2919 57),(R (R (R Z1499 u85 85) u89 89) u125 125),(R (R (R Z1499 u85 85) u89 89) u125 125)⟩⟩,⟨⟨Z441,(R u101 Z1937 101),Z3445,Z441⟩,⟨(R u71 Z740 71),Z2329,Z3746,(R u71 Z740 71)⟩,⟨(R u7 Z1148 7),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z4145,(R u7 Z1148 7)⟩,⟨Z1562,(R u57 Z3118 57),Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3236 u64 64),(R u1 Z41 1)⟩,⟨Z494,(R u57 Z2070 57),Z3566,Z494⟩,⟨Z788,Z2366,Z3823,Z788⟩,⟨(R u57 Z1242 57),(R u50 (R u22 Z2766 22) 50),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u22 Z264 22),Z1819,Z3331,(R u22 Z264 22)⟩,⟨Z599,Z2170,Z3620,Z599⟩,⟨Z878,Z2394,Z3877,Z878⟩,⟨(R u92 (R u91 Z1425 91) 92),(R (R (R Z2855 u103 103) u115 115) u117 117),(R u92 (R u91 Z1425 91) 92),(R u92 (R u91 Z1425 91) 92)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3403,(R u7 Z341 7)⟩,⟨Z688,Z2267,Z3708,Z688⟩,⟨(R u22 Z1079 22),(R (R Z2461 u44 44) u64 64),(R (R Z4031 u60 60) u124 124),(R u22 Z1079 22)⟩,⟨Z1533,(R u57 Z2925 57),Z1533,Z1533⟩⟩,⟨⟨Z447,Z2011,Z3456,Z447⟩,⟨(R u71 Z751 71),Z2335,Z3762,(R u71 Z751 71)⟩,⟨Z1182,(R (R u51 (R Z2615 u49 49) 51) u52 52),(R (R Z4165 u60 60) u124 124),Z1182⟩,⟨Z1581,(R (R Z3179 u58 58) u64 64),Z1581,Z1581⟩⟩⟩,⟨⟨⟨Z141,Z1727,(R (R (R Z3259 u123 123) u125 125) u128 128),Z141⟩,⟨(R Z515 u3 3),Z2117,Z3589,(R Z515 u3 3)⟩,⟨Z797,Z2370,Z3829,Z797⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u50 (R u22 Z2771 22) 50),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z1848,Z3339,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R Z621 u5 5),(R (R Z2219 u105 105) u123 123),Z3653,(R Z621 u5 5)⟩,⟨(R u50 (R u22 Z882 22) 50),Z2411,Z3881,(R u50 (R u22 Z882 22) 50)⟩,⟨Z1447,(R (R Z2884 u52 52) u64 64),Z1447,Z1447⟩⟩,⟨⟨(R u71 Z365 71),(R u37 Z1910 37),Z3425,(R u71 Z365 71)⟩,⟨Z704,Z2276,Z3715,Z704⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z2482 u128 128),(R (R Z4062 u60 60) u124 124),(R (R u22 Z1098 22) u30 30)⟩,⟨Z1542,(R u57 Z3011 57),Z1542,Z1542⟩⟩,⟨⟨Z454,Z2029,Z3509,Z454⟩,⟨Z764,Z2342,Z3776,Z764⟩,⟨(R u22 Z1193 22),(R (R (R Z2695 u114 114) u115 115) u124 124),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z1588,(R (R (R Z3184 u30 30) u58 58) u64 64),Z1588,Z1588⟩⟩⟩,⟨⟨⟨Z160,Z1749,Z3317,Z160⟩,⟨(R (R Z541 u67 67) u73 73),(R Z2142 u58 58),Z3610,(R (R Z541 u67 67) u73 73)⟩,⟨Z803,Z2375,Z3854,Z803⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2806,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z1854,Z3372,(R u71 Z321 71)⟩,⟨(R (R Z646 u69 69) u73 73),Z2251,Z3663,(R (R Z646 u69 69) u73 73)⟩,⟨Z970,Z2427,Z3956,Z970⟩,⟨Z1476,(R Z2906 u128 128),Z1476,Z1476⟩⟩,⟨⟨(R u1 Z395 1),(R u101 Z1932 101),Z3434,(R u1 Z395 1)⟩,⟨(R u7 Z722 7),(R u101 Z2304 101),Z3721,(R u7 Z722 7)⟩,⟨(R u7 Z1137 7),(R Z2486 u128 128),Z4136,(R u7 Z1137 7)⟩,⟨Z1553,(R u57 Z3111 57),Z1553,Z1553⟩⟩,⟨⟨Z459,Z2048,Z3517,Z459⟩,⟨Z771,Z2346,Z3783,Z771⟩,⟨(R u22 Z1197 22),(R Z2722 u49 49),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u91 Z1592 91),(R (R Z3208 u125 125) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3233 u64 64),(R u1 Z37 1)⟩,⟨Z485,Z2056,Z3534,Z485⟩,⟨Z778,Z2359,Z3792,Z778⟩,⟨Z1227,(R u50 (R u22 Z2760 22) 50),Z1227,Z1227⟩⟩,⟨⟨Z186,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z3324,Z186⟩,⟨(R u92 Z582 92),(R (R Z2167 u105 105) u122 122),Z3617,(R u92 Z582 92)⟩,⟨(R u22 Z875 22),Z2388,Z3874,(R u22 Z875 22)⟩,⟨(R u92 (R u91 Z1421 91) 92),Z2821,(R u92 (R u91 Z1421 91) 92),(R u92 (R u91 Z1421 91) 92)⟩⟩,⟨⟨(R u7 Z338 7),Z1870,Z3385,(R u7 Z338 7)⟩,⟨(R Z675 u30 30),Z2260,Z3690,(R Z675 u30 30)⟩,⟨(R u22 Z1032 22),(R Z2457 u44 44),Z3997,(R u22 Z1032 22)⟩,⟨Z1529,(R u57 Z2921 57),Z1529,Z1529⟩⟩,⟨⟨Z443,(R u101 Z1938 101),Z3449,Z443⟩,⟨(R u71 Z742 71),Z2330,Z3757,(R u71 Z742 71)⟩,⟨(R u7 Z1149 7),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R (R Z4150 u60 60) u124 124),(R u7 Z1149 7)⟩,⟨Z1563,(R u57 Z3123 57),Z1563,Z1563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u92 Z1644 92),Z3237,(R u1 Z42 1)⟩,⟨Z497,(R u57 Z2074 57),Z3568,Z497⟩,⟨Z791,Z2367,Z3826,Z791⟩,⟨(R u57 Z1245 57),Z2767,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u22 Z267 22),Z1831,Z3333,(R u22 Z267 22)⟩,⟨Z602,(R Z2191 u44 44),Z3632,Z602⟩,⟨(R u50 Z879 50),Z2401,Z3878,(R u50 Z879 50)⟩,⟨(R u92 (R u91 Z1426 91) 92),Z2859,(R u92 (R u91 Z1426 91) 92),(R u92 (R u91 Z1426 91) 92)⟩⟩,⟨⟨(R u7 Z343 7),Z1905,Z3408,(R u7 Z343 7)⟩,⟨Z690,(R Z2270 u124 124),Z3710,Z690⟩,⟨(R u22 Z1080 22),Z2462,Z4057,(R u22 Z1080 22)⟩,⟨Z1536,(R u57 Z2928 57),Z1536,Z1536⟩⟩,⟨⟨Z450,Z2022,Z3458,Z450⟩,⟨Z758,Z2336,Z3763,Z758⟩,⟨(R u22 Z1184 22),(R (R u51 (R Z2618 u49 49) 51) u52 52),(R (R Z4166 u60 60) u124 124),(R u22 Z1184 22)⟩,⟨Z1582,(R (R (R Z3180 u30 30) u58 58) u64 64),Z1582,Z1582⟩⟩⟩,⟨⟨⟨Z155,(R u50 Z1728 50),(R (R (R Z3260 u123 123) u125 125) u128 128),Z155⟩,⟨(R (R Z519 u3 3) u27 27),(R (R Z2138 u44 44) u58 58),Z3591,(R (R Z519 u3 3) u27 27)⟩,⟨Z799,Z2371,Z3830,Z799⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u50 (R u22 Z2772 22) 50),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z1849,Z3351,(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R Z625 u5 5),(R (R Z2220 u105 105) u123 123),Z3656,(R Z625 u5 5)⟩,⟨(R u50 Z884 50),Z2414,Z3882,(R u50 Z884 50)⟩,⟨(R Z1469 u30 30),(R (R Z2885 u52 52) u64 64),(R Z1469 u30 30),(R Z1469 u30 30)⟩⟩,⟨⟨(R u71 Z368 71),(R u37 Z1911 37),Z3427,(R u71 Z368 71)⟩,⟨(R u7 Z713 7),(R u37 Z2278 37),Z3716,(R u7 Z713 7)⟩,⟨(R (R u22 Z1100 22) u30 30),Z2483,Z4075,(R (R u22 Z1100 22) u30 30)⟩,⟨Z1545,(R u57 (R u51 Z3013 51) 57),Z1545,Z1545⟩⟩,⟨⟨Z455,Z2031,Z3510,Z455⟩,⟨Z768,Z2343,Z3778,Z768⟩,⟨(R u22 Z1194 22),(R (R (R Z2697 u114 114) u115 115) u124 124),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z1589,(R (R (R Z3205 u122 122) u125 125) u128 128),Z1589,Z1589⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3318,Z161⟩,⟨Z546,(R (R Z2143 u44 44) u58 58),Z3613,Z546⟩,⟨Z804,Z2377,Z3861,Z804⟩,⟨(R u92 Z1326 92),Z2808,(R u92 Z1326 92),(R u92 Z1326 92)⟩⟩,⟨⟨(R u71 Z330 71),Z1865,Z3373,(R u71 Z330 71)⟩,⟨(R (R Z647 u69 69) u73 73),Z2253,Z3665,(R (R Z647 u69 69) u73 73)⟩,⟨Z973,(R Z2430 u103 103),(R (R Z3957 u60 60) u124 124),Z973⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),(R Z2909 u128 128),(R (R (R Z1495 u85 85) u89 89) u125 125),(R (R (R Z1495 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z1933 101),Z3437,(R u1 Z398 1)⟩,⟨(R u7 Z725 7),(R u101 Z2311 101),Z3722,(R u7 Z725 7)⟩,⟨(R u7 Z1143 7),(R Z2487 u128 128),(R (R Z4137 u60 60) u124 124),(R u7 Z1143 7)⟩,⟨Z1555,(R u57 Z3112 57),Z1555,Z1555⟩⟩,⟨⟨Z460,Z2051,Z3527,Z460⟩,⟨Z772,Z2348,Z3784,Z772⟩,⟨Z1199,Z2753,Z1199,Z1199⟩,⟨(R u91 Z1597 91),(R (R Z3209 u122 122) u125 125),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3234 u64 64),(R u1 Z38 1)⟩,⟨(R (R Z487 u66 66) u73 73),Z2057,Z3563,(R (R Z487 u66 66) u73 73)⟩,⟨Z780,Z2361,Z3803,Z780⟩,⟨(R Z1230 u86 86),(R u50 Z2764 50),(R Z1230 u86 86),(R Z1230 u86 86)⟩⟩,⟨⟨Z247,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3327,Z247⟩,⟨(R u92 Z588 92),(R (R Z2168 u105 105) u122 122),Z3618,(R u92 Z588 92)⟩,⟨(R u22 Z876 22),Z2389,Z3875,(R u22 Z876 22)⟩,⟨(R u92 (R u91 Z1422 91) 92),(R u51 Z2824 51),(R u92 (R u91 Z1422 91) 92),(R u92 (R u91 Z1422 91) 92)⟩⟩,⟨⟨(R u7 Z339 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3386,(R u7 Z339 7)⟩,⟨(R Z678 u30 30),Z2262,Z3691,(R Z678 u30 30)⟩,⟨Z1038,(R (R Z2458 u44 44) u64 64),Z4018,Z1038⟩,⟨Z1530,(R u57 Z2922 57),Z1530,Z1530⟩⟩,⟨⟨Z444,(R u101 Z1939 101),Z3452,Z444⟩,⟨(R u71 Z745 71),Z2332,Z3758,(R u71 Z745 71)⟩,⟨(R u71 Z1163 71),(R (R u50 (R Z2566 u49 49) 50) u58 58),(R (R Z4162 u60 60) u124 124),(R u71 Z1163 71)⟩,⟨Z1569,(R u57 Z3124 57),Z1569,Z1569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1712,Z3257,(R u1 Z44 1)⟩,⟨Z500,(R u57 Z2076 57),Z3569,Z500⟩,⟨Z794,Z2368,Z3827,Z794⟩,⟨(R u57 Z1254 57),(R u22 Z2768 22),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1839 u44 44) u52 52),Z3335,(R Z269 u5 5)⟩,⟨Z605,(R Z2193 u44 44),Z3635,Z605⟩,⟨(R u50 Z880 50),(R Z2408 u39 39),Z3879,(R u50 Z880 50)⟩,⟨(R u92 (R u91 Z1428 91) 92),Z2862,(R u92 (R u91 Z1428 91) 92),(R u92 (R u91 Z1428 91) 92)⟩⟩,⟨⟨(R u7 Z344 7),(R u37 Z1906 37),Z3412,(R u7 Z344 7)⟩,⟨Z701,(R Z2273 u124 124),Z3712,Z701⟩,⟨(R u22 Z1083 22),Z2463,Z4058,(R u22 Z1083 22)⟩,⟨Z1538,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z1538,Z1538⟩⟩,⟨⟨Z452,Z2025,Z3469,Z452⟩,⟨Z759,Z2340,Z3764,Z759⟩,⟨Z1187,(R u51 (R Z2620 u49 49) 51),Z1187,Z1187⟩,⟨Z1583,(R (R (R Z3181 u30 30) u58 58) u64 64),Z1583,Z1583⟩⟩⟩,⟨⟨⟨Z156,(R u50 Z1732 50),(R (R Z3262 u123 123) u128 128),Z156⟩,⟨(R u91 Z529 91),(R (R Z2140 u44 44) u58 58),Z3596,(R u91 Z529 91)⟩,⟨Z800,Z2372,Z3832,Z800⟩,⟨(R (R Z1312 u28 28) u58 58),Z2793,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1851,Z3352,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z628,(R (R Z2222 u105 105) u123 123),Z3658,Z628⟩,⟨(R u51 Z924 51),Z2418,Z3883,(R u51 Z924 51)⟩,⟨(R Z1470 u30 30),Z2886,(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩,⟨⟨(R u71 Z369 71),(R u37 Z1912 37),Z3432,(R u71 Z369 71)⟩,⟨(R u7 Z714 7),(R u37 Z2285 37),Z3718,(R u7 Z714 7)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z2484 u128 128),(R (R Z4076 u60 60) u124 124),(R (R u22 Z1102 22) u30 30)⟩,⟨(R Z1547 u86 86),(R u57 Z3106 57),(R Z1547 u86 86),(R Z1547 u86 86)⟩⟩,⟨⟨Z456,(R Z2033 u39 39),Z3512,Z456⟩,⟨Z769,Z2344,Z3780,Z769⟩,⟨(R u22 Z1195 22),(R u37 Z2710 37),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u91 Z1590 91),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3319,(R Z163 u3 3)⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z2164 u105 105) u122 122),Z3614,(R (R Z569 u28 28) u44 44)⟩,⟨Z805,Z2382,Z3866,Z805⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u51 Z2811 51),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1866,Z3375,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R Z651 u69 69) u73 73),Z2254,Z3666,(R (R Z651 u69 69) u73 73)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2432 u103 103),(R (R Z3977 u60 60) u124 124),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z2910 u128 128),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z410,(R u101 Z1934 101),Z3439,Z410⟩,⟨(R u71 Z736 71),(R u101 Z2317 101),Z3724,(R u71 Z736 71)⟩,⟨(R u7 Z1145 7),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z4143,(R u7 Z1145 7)⟩,⟨Z1556,(R u57 Z3116 57),Z1556,Z1556⟩⟩,⟨⟨Z462,Z2052,Z3528,Z462⟩,⟨Z774,Z2353,Z3787,Z774⟩,⟨Z1200,(R u50 Z2754 50),Z1200,Z1200⟩,⟨(R u91 Z1598 91),Z3211,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2207824 ok2207824)
