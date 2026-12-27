import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2450436 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138552693194836) (lf 286739) (lf 286739)) (lf 94905178124558541550665754) (lf 1585320401323032608) (lf 3457353)) (node (lf 11879456905) (lf 125907840344261) (lf 16846266603) (lf 3441021)) (node (lf 14966595743) (lf 663631) (lf 16712130743) (lf 12215091254)) (node (lf 102815948431523) (lf 136904298930389) (lf 3260687) (lf 13893058618))) (node (node (lf 13221568645) (lf 35738356211759) (lf 15504023779) (lf 3408215)) (node (lf 1286277) (lf 7896134315035445444742) (lf 8389500973) (lf 11275395112)) (node (lf 123705863954589) (lf 6510223377) (lf 1007675) (lf 100066832859176)) (node (lf 130303739125901) (lf 14967070931) (lf 3244315) (lf 125357211287616))) (node (node (lf 40133852274697) (lf 864796144299327662) (lf 127558718603460) (lf 3473761)) (node (lf 7896026202252887867526) (lf 8560226109437932765320) (lf 7449960551) (lf 14362001415)) (node (lf 55528088969221) (lf 1531274456545771588) (lf 139105000063196) (lf 105564659515436)) (node (lf 16040452263) (lf 139103322218715) (lf 3309867) (lf 15435874371))) (node (node (lf 1302673) (lf 680003) (lf 9076870067985174806694) (lf 3408241)) (node (lf 981886983952621714) (lf 5436448837) (lf 1007715) (lf 102264782405656)) (node (lf 8486322024707362447494) (lf 122610110881943) (lf 3252619) (lf 13087719478)) (node (lf 1396149973036613654) (lf 6510338079) (lf 3277117) (lf 14228774996)))) (node (node (node (node (lf 1597573) (lf 16644751446) (lf 1597573) (lf 1597573)) (lf 137451705688218) (lf 141302345441489) (lf 3244363)) (node (lf 7674638256168252833928) (lf 125908377247941) (lf 9224444023324234498218) (lf 3359103)) (node (lf 14966579351) (lf 1712335) (lf 17249018103) (lf 1597596)) (node (lf 129205167055019) (lf 136903761928345) (lf 3490065) (lf 125356808634426))) (node (node (lf 73735) (lf 4362592287) (lf 15504007331) (lf 3539287)) (node (lf 1237015) (lf 44535120453641) (lf 68726792233005) (lf 12214919222)) (node (lf 1335331) (lf 941365585509941392) (lf 16846250171) (lf 13087604776)) (node (lf 129753983303820) (lf 16846119067) (lf 3178785) (lf 13422362691))) (node (node (lf 7379454317793297612932) (lf 35738356260897) (lf 1612349146651181126) (lf 3375461)) (node (lf 153933775577110) (lf 745539) (lf 7449927727) (lf 15301640199)) (node (lf 56628003282983) (lf 186923151433796) (lf 210014909087838) (lf 11543371820)) (node (lf 97318390276241) (lf 123709890928845) (lf 3522861) (lf 16912449603))) (node (node (lf 1695903) (lf 1728707) (lf 136904835915977) (lf 3539313)) (node (lf 10805813389) (lf 5167947789) (lf 811059) (lf 109961363914776)) (node (lf 162730472685604) (lf 8191327264458147414166) (lf 3350935) (lf 116560447045686)) (node (lf 1499305) (lf 123710025195735) (lf 3408193) (lf 15302516836)))) (node (node (node (node (lf 1597587) (lf 16644833376) (lf 1597587) (lf 1597587)) (lf 68723570860077) (lf 9445746397716005126304) (lf 3178833)) (node (lf 1269907) (lf 8412670170696942895236) (lf 7315742765) (lf 3473791)) (node (lf 35736342749209) (lf 1712209) (lf 1153058410315186392) (lf 14228357204)) (node (lf 1053944578930204834) (lf 6376104027) (lf 3277079) (lf 12885450816))) (node (node (lf 1122439) (lf 4228341807) (lf 55531981545509) (lf 3277149)) (node (lf 47830836387863) (lf 1477220814650114056) (lf 139104127590605) (lf 12886007872)) (node (lf 11476983971) (lf 6107603027) (lf 1711436586065690684) (lf 117659019165736)) (node (lf 11879702699) (lf 68725987057755) (lf 3309863) (lf 14227767363))) (node (node (lf 42334217674757) (lf 175926223028256) (lf 135805324288167) (lf 3539301)) (node (lf 1269787) (lf 1794253) (lf 131407344681134) (lf 2031623)) (node (lf 88859811084653856798556166) (lf 990910679573217476) (lf 141304224751841) (lf 123156845821996)) (node (lf 3691405347) (lf 123709890863261) (lf 3473719) (lf 116561655005256))) (node (node (lf 1140957193) (lf 55530505183301) (lf 1117020816129425576) (lf 3539315)) (node (lf 2214846487) (lf 14832771277) (lf 2023651) (lf 117657945423896)) (node (lf 1400875) (lf 9076798001593970114710) (lf 3547567) (lf 126456051843126)) (node (lf 2040001) (lf 1843297) (lf 3522881) (lf 2031823)))) (node (node (node (node (lf 2483101701) (lf 138553766936676) (lf 2483101701) (lf 2483101701)) (lf 1423205656265465900) (lf 6913040483) (lf 3424597)) (node (lf 1745043) (lf 98530627489893313900199942) (lf 8389501029) (lf 10201653272)) (node (lf 53328528744465) (lf 5436448785) (lf 8389615707) (lf 15436316774)) (node (lf 11068532865973856059428) (lf 14967087323) (lf 3473689) (lf 13893107776))) (node (node (lf 1122313) (lf 106115691405487) (lf 1603336999258325028) (lf 3342687)) (node (lf 118209782145171) (lf 128107668906183) (lf 1135037413930598604) (lf 13422878792)) (node (lf 24741763391523) (lf 14698602707) (lf 141304224653533) (lf 16644374568)) (node (lf 11745452199) (lf 68725718556749) (lf 3424553) (lf 15033172035))) (node (node (lf 112711552966797) (lf 17248559265) (lf 9076870068535266394278) (lf 3506535)) (node (lf 102815008792731) (lf 1925315) (lf 202317522370640) (lf 10470227992)) (node (lf 127005875298467) (lf 1540278906820018198) (lf 141304157438144) (lf 138550008840236)) (node (lf 34638307581975) (lf 1826911) (lf 3391803) (lf 126457259802696))) (node (node (lf 5436088337) (lf 55531042086981) (lf 7315742763) (lf 3219847)) (node (lf 6375596059) (lf 13758931085) (lf 1859795) (lf 16644243480)) (node (lf 10994736881380318601250) (lf 123709622509769) (lf 3326221) (lf 12482797626)) (node (lf 16711688361) (lf 53332555735073) (lf 3342663) (lf 123159530176596))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123159664394326) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 94905178124557991190806554) (lf 141302345490653) (lf 3490121)) (node (lf 14026940553) (lf 112713432342661) (lf 15906726059) (lf 3473789)) (node (lf 10671579287) (lf 647239) (lf 16577781975) (lf 12483526714)) (node (lf 129204227498147) (lf 136903762026697) (lf 3293455) (lf 116560715481146))) (node (node (lf 1155205) (lf 35738356211743) (lf 15772459235) (lf 3424599)) (node (lf 1745053) (lf 8486430125394151096454) (lf 7315497005) (lf 11543085063)) (node (lf 123705863938193) (lf 101553310987325458780586000) (lf 16980599019) (lf 102265856147496)) (node (lf 130304007577741) (lf 16846151899) (lf 3277083) (lf 126456722931776))) (node (node (lf 40134926082057) (lf 864796144299327646) (lf 129757741859012) (lf 3490145)) (node (lf 1253401) (lf 8560262138234951729288) (lf 909419) (lf 14362402902)) (node (lf 1368103) (lf 186923151433810) (lf 140754468831452) (lf 11543273516)) (node (lf 16040583343) (lf 123709890977949) (lf 3326251) (lf 15436636262))) (node (node (lf 1433745) (lf 811075) (lf 136904835916005) (lf 3441009)) (node (lf 10805813403) (lf 6241787981) (lf 1007699) (lf 105563317338136)) (node (lf 1384489) (lf 122609976631495) (lf 3285391) (lf 109963377180726)) (node (lf 12819292327) (lf 6376087639) (lf 3326269) (lf 14362992726)))) (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 137451504222362) (lf 9445746397716005191888) (lf 3260747)) (node (lf 1812127763) (lf 125908377182341) (lf 1941613) (lf 3383707)) (node (lf 14966841503) (lf 1695943) (lf 17249018089) (lf 13423050824)) (node (lf 129205167022243) (lf 9150562459341049888920) (lf 3358995) (lf 126456320278586))) (node (node (lf 188423) (lf 34638576148527) (lf 15772442787) (lf 3359067)) (node (lf 17044108140563) (lf 44535120437257) (lf 139104127639781) (lf 12482723847)) (node (lf 2617548835) (lf 1008921229322190992) (lf 16846119099) (lf 109962437656616)) (node (lf 129754184654988) (lf 9224371956933029675162) (lf 3211559) (lf 13423370312))) (node (node (lf 1155085) (lf 1441187619047702560) (lf 1612349146651181094) (lf 3391845)) (node (lf 153933305790472) (lf 12175328519692063703106) (lf 909359) (lf 15301927012)) (node (lf 56628540153895) (lf 119311307530437) (lf 210014909087806) (lf 13892943916)) (node (lf 106114751766673) (lf 139103322218709) (lf 3359031) (lf 16913031292))) (node (node (lf 1695919) (lf 1859779) (lf 128108608430249) (lf 3359091)) (node (lf 14832378013) (lf 7315628109) (lf 679987) (lf 10201194520)) (node (lf 162730472685576) (lf 9076798002144061571222) (lf 3424517) (lf 117659958689846)) (node (lf 2039991) (lf 123710025162911) (lf 3440961) (lf 15435874383)))) (node (node (node (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (lf 68723839311917) (lf 9445746397715736690848) (lf 3211601)) (node (lf 1728659) (lf 8412670172895966150788) (lf 68726792478821) (lf 3506559)) (node (lf 53328528793625) (lf 53331750395977) (lf 2056315) (lf 14362574934)) (node (lf 1053944579064422562) (lf 6241869851) (lf 3375385) (lf 13087801408))) (node (node (lf 1237127) (lf 4228341791) (lf 59930162274341) (lf 3211615)) (node (lf 47832447000599) (lf 1477224663142154248) (lf 139104127590573) (lf 1105987)) (node (lf 15235080355) (lf 5704933395) (lf 1711436586065559612) (lf 123156577386536)) (node (lf 11879702695) (lf 68725718605909) (lf 3326247) (lf 14228676692))) (node (node (lf 1207006482650996740) (lf 175926223011872) (lf 128108608413863) (lf 3359079)) (node (lf 1270046982769172498) (lf 1925325) (lf 131407076245678) (lf 2031751)) (node (lf 88859811120685952352403462) (lf 1761367) (lf 141304224751809) (lf 125355869110316)) (node (lf 3691405331) (lf 139103322218653) (lf 3506487) (lf 117661166649416))) (node (node (lf 5435957261) (lf 55531042054213) (lf 1117020816129196200) (lf 3252619)) (node (lf 4228128799) (lf 15906513101) (lf 2023635) (lf 123155503644696)) (node (lf 32438747504683) (lf 123709622509781) (lf 3383707) (lf 16644489270)) (node (lf 1384601) (lf 53332690051153) (lf 3547567) (lf 16912449615)))) (node (node (node (node (lf 4630618117) (lf 16644882534) (lf 4630618117) (lf 4630618117)) (lf 1564735) (lf 7181475939) (lf 3473749)) (node (lf 1286297) (lf 98531217785703672605851654) (lf 7315693645) (lf 1277959)) (node (lf 53330676293657) (lf 6510223433) (lf 8389615675) (lf 2031772)) (node (lf 11068532857727317475340) (lf 14832853203) (lf 3490073) (lf 116561118134336))) (node (node (lf 22541666164741) (lf 106115691405471) (lf 1603340847750348836) (lf 3375457)) (node (lf 118209782210711) (lf 128107668906181) (lf 1067481769849749676) (lf 1695879)) (node (lf 55528088969251) (lf 14430134419) (lf 1153060609606910172) (lf 138549740404776)) (node (lf 12819226795) (lf 12839366271999406669900) (lf 3457321) (lf 15033983072))) (node (node (lf 918828891648401540) (lf 1597507) (lf 8781695141208057757862) (lf 3539303)) (node (lf 102814874558611) (lf 1925339) (lf 202317522370640) (lf 92369177608216)) (node (lf 127005875364007) (lf 1540282755446259734) (lf 141303889002688) (lf 102266795671606)) (node (lf 1396149973036711974) (lf 53332690034775) (lf 3522875) (lf 16644636744))) (node (node (lf 10035389081661512712200) (lf 46734412128261) (lf 7449960491) (lf 3375485)) (node (lf 6375596055) (lf 15906611405) (lf 137455464104146) (lf 138548666662936)) (node (lf 96218878664867) (lf 136904298930391) (lf 3162383) (lf 13087752250)) (node (lf 1116998272919339160) (lf 1585320401457348688) (lf 3375433) (lf 125358553464916))))) (node (node (node (node (node (lf 1106053) (lf 125358687682646) (lf 1106053) (lf 1106053)) (lf 104466155389082) (lf 141302345490641) (lf 3539273)) (node (lf 11879587985) (lf 125908377215173) (lf 16040943787) (lf 3506557)) (node (lf 12819095707) (lf 778319) (lf 16577781943) (lf 12886179904)) (node (lf 129205167038635) (lf 136904298930377) (lf 3326223) (lf 117660227125306))) (node (node (lf 13221601413) (lf 4362592311) (lf 15369789603) (lf 3473751)) (node (lf 1745029) (lf 8486466157489704943750) (lf 68726792429613) (lf 11543830572)) (node (lf 123708011454621) (lf 123709085556937) (lf 16980599003) (lf 105564391079976)) (node (lf 96768634470540) (lf 14967070875) (lf 3326235) (lf 16644571200))) (node (node (lf 110510650499205) (lf 864796144030826654) (lf 129757943210180) (lf 3514795)) (node (lf 18143619768329) (lf 8560262142083443769480) (lf 7449960495) (lf 15033171975)) (node (lf 30239321546787) (lf 186922681647172) (lf 8255299679) (lf 13087637548)) (node (lf 97318524526761) (lf 139103053766869) (lf 3391789) (lf 2031683))) (node (node (lf 1695889) (lf 1614019) (lf 128108608659657) (lf 3457393)) (node (lf 10537361549) (lf 5436448781) (lf 1007667) (lf 10201096216)) (node (lf 22542605918217) (lf 122609976533143) (lf 3293443) (lf 12214460470)) (node (lf 1107989974220062870) (lf 6376054815) (lf 3350935) (lf 15033172047)))) (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (lf 35738222026797) (lf 8302034753247350751392) (lf 3342667)) (node (lf 10109185075051814371347) (lf 7822338331541218279556) (lf 7315742821) (lf 3408255)) (node (lf 8191210140627843104918) (lf 1827023) (lf 17249018073) (lf 1278031)) (node (lf 1053937981860438178) (lf 9150593986187708924056) (lf 3490067) (lf 16644522042))) (node (node (lf 319495) (lf 34638576148511) (lf 8634112179769926238370) (lf 3490139)) (node (lf 30238247673875) (lf 1477224663142154308) (lf 130307900350637) (lf 12483354682)) (node (lf 2885984291) (lf 1728595) (lf 2072701) (lf 13892911144)) (node (lf 1433647) (lf 1810525) (lf 3227943) (lf 1695811))) (node (node (lf 24740152582149) (lf 175926223028284) (lf 1612345298024710182) (lf 3424613)) (node (lf 1261025489527685128) (lf 1695949) (lf 7449960551) (lf 15435874311)) (node (lf 56628540137507) (lf 14295916741) (lf 210014908956734) (lf 116559775957036)) (node (lf 864788446912512144) (lf 123709890928797) (lf 3408183) (lf 13422420040))) (node (node (lf 927837191354318982) (lf 1613893) (lf 136904835899593) (lf 3391859)) (node (lf 14832345229) (lf 100344827939109294114897932) (lf 1666398938913718322) (lf 13892780056)) (node (lf 162730472669192) (lf 9076770979996205891734) (lf 3449251) (lf 123157516910646)) (node (lf 1581225) (lf 1008928926708908190) (lf 3473729) (lf 15436734566)))) (node (node (node (node (lf 873787397950718084) (lf 126459138850916) (lf 873787397950718084) (lf 873787397950718084)) (lf 1423172670715281452) (lf 9445746396616225063072) (lf 3375445)) (node (lf 10403111059) (lf 1630279) (lf 59930565189677) (lf 3539327)) (node (lf 53330676293663) (lf 5436448841) (lf 1024123) (lf 15033663584)) (node (lf 1417261) (lf 6376087579) (lf 3408153) (lf 109964048269376))) (node (node (lf 1368199) (lf 4228309039) (lf 1603340847750594628) (lf 3277151)) (node (lf 47832446984211) (lf 1477224663142137864) (lf 130307497500845) (lf 1597575)) (node (lf 15235113123) (lf 6107619411) (lf 141304224768237) (lf 125355600674856)) (node (lf 12819243183) (lf 53332555767885) (lf 3375401) (lf 14362001475))) (node (node (lf 95118293082253) (lf 17248559295) (lf 127008828350631) (lf 3424615)) (node (lf 1270064574955216914) (lf 1794255) (lf 7449976913) (lf 16912449543)) (node (lf 127004935774371) (lf 1540282755446358086) (lf 141304224555201) (lf 126455380754476)) (node (lf 3959840787) (lf 139103053717709) (lf 3522871) (lf 123158724870216))) (node (node (lf 2214731785) (lf 46734143692805) (lf 1925227) (lf 3449251)) (node (lf 6375612447) (lf 14832738501) (lf 2056419) (lf 125354526933016)) (node (lf 32438613270563) (lf 119311441764553) (lf 3178765) (lf 138550679928886)) (node (lf 2039977) (lf 53332690051105) (lf 3211591) (lf 16913129596)))) (node (node (node (node (lf 9592613182895642705925) (lf 138553901154406) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 35738356244535) (lf 6778806307) (lf 3539285)) (node (lf 14295474329) (lf 98531217821735768159698950) (lf 7315693613) (lf 1278087)) (node (lf 53330676293649) (lf 53331750363153) (lf 1007723) (lf 16912711804)) (node (lf 11068532865973856059404) (lf 16846135515) (lf 3522841) (lf 117660629778496))) (node (node (lf 40134925950981) (lf 105015911309487) (lf 130307766132963) (lf 3408225)) (node (lf 6715326495144419672198) (lf 8560262142083443769540) (lf 1135037413930401964) (lf 14227767303)) (node (lf 24741763391493) (lf 8043744303020015894674) (lf 140754468946156) (lf 100067101294636)) (node (lf 16040452267) (lf 12839492374438441861196) (lf 3506473) (lf 15301640259))) (node (node (lf 253969) (lf 565315) (lf 9076843046387410583718) (lf 3285391)) (node (lf 120409073885339) (lf 1053962173398220994) (lf 24696963152) (lf 94568200896536)) (node (lf 6715398561535624495238) (lf 119311441748167) (lf 3195139) (lf 105565330604086)) (node (lf 1396149973036711958) (lf 6510338139) (lf 3195197) (lf 138551887888456))) (node (node (lf 9731940489) (lf 55531042021381) (lf 16040960235) (lf 3391869)) (node (lf 86441664369572614550798358) (lf 15906480269) (lf 16712130791) (lf 11275567144)) (node (lf 102816082665643) (lf 136903762043081) (lf 3211535) (lf 109963645616186)) (node (lf 1531963) (lf 1585320401457348640) (lf 3408201) (lf 126458065109076))))) (node (node (node (node (node (lf 1335429) (lf 126458199326806) (lf 1335429) (lf 1335429)) (lf 137451705688234) (lf 141302345490593) (lf 3195211)) (node (lf 14027202705) (lf 125907571875973) (lf 15772442795) (lf 3539325)) (node (lf 14966579355) (lf 909391) (lf 16577650871) (lf 1278019)) (node (lf 102816082649251) (lf 136904298930329) (lf 3457297) (lf 123157785346106))) (node (node (lf 1613957) (lf 4362592303) (lf 15772475619) (lf 3490135)) (node (lf 954848893111255172) (lf 1646665) (lf 59930162339885) (lf 12214255623)) (node (lf 8265006124671624741008) (lf 123709085524113) (lf 16980598971) (lf 11274838056)) (node (lf 129754184655018) (lf 14698569883) (lf 3522847) (lf 138551351017536))) (node (node (lf 6198790635083801870468) (lf 1581121) (lf 1892455) (lf 3539297)) (node (lf 1261025489527685128) (lf 8560262142083443753096) (lf 909415) (lf 15033491552)) (node (lf 30239724216359) (lf 1531274456545771588) (lf 7449862207) (lf 109962706092076)) (node (lf 106114751783085) (lf 139103053766813) (lf 3457325) (lf 2031811))) (node (node (lf 1433759) (lf 1630403) (lf 128108608659625) (lf 3482023)) (node (lf 14832345243) (lf 6241755205) (lf 811091) (lf 13087473688)) (node (lf 1333088032240467976) (lf 9076798002144061571270) (lf 3326211) (lf 13893025846)) (node (lf 1581239) (lf 105784551419033653416149022) (lf 3375425) (lf 15034081376)))) (node (node (node (node (lf 1335443) (lf 126458870415456) (lf 1335443) (lf 1335443)) (lf 68723839311931) (lf 9445746397716005191840) (lf 3440973)) (node (lf 1237139) (lf 8412634141899923931268) (lf 8389501035) (lf 3441023)) (node (lf 1318945) (lf 1958095) (lf 16712016089) (lf 1695900)) (node (lf 1053944579064430763) (lf 1794139) (lf 3211543) (lf 138550948364346))) (node (node (lf 581639) (lf 4228341815) (lf 1876069) (lf 3195229)) (node (lf 30238650343447) (lf 12101424440460528091144) (lf 139104127639725) (lf 12885426183)) (node (lf 2886000675) (lf 5839167571) (lf 1711436586065690716) (lf 116559507521576)) (node (lf 7449468967) (lf 53332555817045) (lf 3260711) (lf 1695939))) (node (node (lf 42334217707533) (lf 1441187619047702560) (lf 1612349146650951718) (lf 3457381)) (node (lf 153933775577096) (lf 1679555) (lf 7449927727) (lf 15436144742)) (node (lf 56628540203047) (lf 14832804037) (lf 210014103650366) (lf 117659287601196)) (node (lf 3959873587) (lf 139103322218701) (lf 3424567) (lf 13893173320))) (node (node (lf 1187857) (lf 46734412161093) (lf 136904835899561) (lf 3424627)) (node (lf 990879889489084556) (lf 14027432133) (lf 2056439) (lf 116558433779736)) (node (lf 15637815465) (lf 9076798002144061472918) (lf 3482023) (lf 125356540198966)) (node (lf 1581209) (lf 1004422578034032798) (lf 3506497) (lf 2031695)))) (node (node (node (node (lf 1089541) (lf 16644866148) (lf 1089541) (lf 1089541)) (lf 1423205656064114732) (lf 1859683) (lf 3391829)) (node (lf 1286291) (lf 56630687899719) (lf 68726792478765) (lf 10200743943)) (node (lf 35736342700049) (lf 6510223437) (lf 8389615723) (lf 15302099044)) (node (lf 59926403915789) (lf 104576584825608357357961242) (lf 3424537) (lf 12885549120))) (node (node (lf 1630343) (lf 4228309023) (lf 1603340847750594596) (lf 3318163)) (node (lf 84023517438318590189256710) (lf 128106595147973) (lf 139104127393965) (lf 13422362631)) (node (lf 124256223805603) (lf 14430150867) (lf 141304224768221) (lf 126455112319016)) (node (lf 16040468655) (lf 68725987057749) (lf 3408169) (lf 14362894422))) (node (node (lf 95118293049477) (lf 17248559281) (lf 9076870068535266394310) (lf 3457383)) (node (lf 1270064576834289691) (lf 1925327) (lf 24696963180) (lf 16912539772)) (node (lf 127005338427555) (lf 1540282755446358038) (lf 141303956119745) (lf 16644407340)) (node (lf 1499191) (lf 139103053652125) (lf 3359035) (lf 125357748158536))) (node (node (lf 5435957257) (lf 55530236715013) (lf 7449976939) (lf 3187075)) (node (lf 2080595991) (lf 15906480325) (lf 2056403) (lf 126454038577176)) (node (lf 10994736874783114616866) (lf 136903762043093) (lf 3195149) (lf 105565599039546)) (node (lf 2039961) (lf 53332689952801) (lf 3227975) (lf 117661971955796)))) (node (node (node (node (lf 1122437) (lf 16913465468) (lf 1122437) (lf 1122437)) (lf 4362592315) (lf 7181492323) (lf 3359063)) (node (lf 1745049) (lf 127008023060679) (lf 8389501005) (lf 11274616839)) (node (lf 10625756967207516225552) (lf 5436416017) (lf 1007707) (lf 94569274638376)) (node (lf 11068532865973856010252) (lf 14832853147) (lf 3195163) (lf 123158187999296))) (node (node (lf 22541666230281) (lf 105015911309471) (lf 129757943210210) (lf 3440993)) (node (lf 7895918115861830975622) (lf 7969930299079227113608) (lf 1957999) (lf 14228185172)) (node (lf 55528357437477) (lf 1744981) (lf 140754468946140) (lf 102266124582956)) (node (lf 12819226791) (lf 123709890978005) (lf 3522857) (lf 15302418532))) (node (node (lf 9961593105864873607174) (lf 581699) (lf 9076870068535266164902) (lf 3375473)) (node (lf 981871590655615122) (lf 1679437) (lf 24696946768) (lf 100065759117336)) (node (lf 8486285992611741450374) (lf 122610110881991) (lf 3227907) (lf 12214362166)) (node (lf 1396146124410372118) (lf 6510338135) (lf 3244349) (lf 14227767375))) (node (node (lf 14026940557) (lf 117111747322053) (lf 15906726115) (lf 3416479)) (node (lf 12819112095) (lf 1695823) (lf 16712130775) (lf 11544002604)) (node (lf 129204361732267) (lf 136903762043033) (lf 3244303) (lf 12482895930)) (node (lf 94905178124558541550665770) (lf 1585320401457250336) (lf 3424585) (lf 16644735060))))))
set_option maxRecDepth 524288 in
private def p2450436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22660e788b482a700b40a94151805a05421f3c30507cd0a76017829c853700bc14d4299805e0a62191c301064502de01580b6851b099c44c404784ca0a32018c031008d0ca6184832886570c2419540bf806602fa05ec0330179058601a816082bf00d40af415d806a05721f6c30d07d90cf6134833c851f0994147429184ca0a42268c30f09a1134e18784d2885b09ac21643ef861a0fba152c26705490a8613382a08547099c15140c180660302024c0310091235607388d491830c34460486b806621aa4b6c30d061225b24bcc4c7117925de1b887e292eb140c14f845692e70cbc05983568b03160402f497181a203ba4b7c29f0f0915762ae800292db10343f3496b84e60ac24b4c183034d176e2f985da8baf1a2c2eb4891810a22424b3c425026d19ae345866a8b43060410345698a52081a2afc183026d090e06a80030abe1682120c24300ce0902165c177059615a42e1400181aa00040bb49658a520614103496387ca0f8c43f436f86de017a4b0c4210a0611822d4c4bf08c10dbe2bd86770b510da61b484f306dd257e28a85328cbb140c14f836e8b0319742c0495d8f0e0f7c3c2429384ca0a4a4adc21b040d2566197834292af0cbc1ac49558636137a4a9c42108ad254605483d906d5253e0c081a487b7060409b4335866a0f6c1aa494d8a2a15324a5c42909f5188e1fe856d8ada188a4a4c37b06d5251e22686530b69183630682ca928b0334477825291b7106446d8915086d250e2458540928318fc200493f865e24f61398345112610d249dc3b7068524e6421864e926f0b1422f8039125924d62718342926702bc056883c91cb083c47249318916110a497c61f0b6924b60a1816a912f14c443b84de8c9f02cc0ee459d886a225c32745978cea165a2b8c5710b3915f62be805e92570a5c494c4190891249e13682b09063041c07045738ae602cc41849258bd6173c473492388d214422ddc059035115be2b785ba8c23017c30886770af50bc617982f10a85248627a850b087d20fe41f816c8b7319d42dc491f85f2110a48ec87b0801246e0b68251107f20fc2dc49198636046c15a8251122f20fc2ff46098c120b2a42bc11b008605b406785bb0cce166230bc8570c2d245632585b6922709cc21d49118236032241ac0951069243e21c890d89ce0d12485c273111924261398348920f13bc482c385120711b428849018086033a47fc3d9082123f6258843e91f70a2422148f9827a05b247bc20d0499182e31885638596158c30548f580b206aa479c4f704fe0dd41a84835820603822cdc6450b3514ee27a8423106a14ea478c287088123be41f859691db137415684bf052a1182475c31b056523a62108503053e119422e48c589fa11a446248e78296076a452c51b045e229429848e58a360874471c53111c3212c12648df805600b40ef48dd869a0a3246dc14b02d12226272888891b3118c22c48d7823621f4298461f8d16187a46ac091073e037a469c421050a119422048d187d20ce41b348cf844a093242ac8550bad233620c843691970c8426f48c98a2a14c2463c47d09a2070c0de8206918b0a7c44d84f908b9230e11284c71055230608383a507d922fe1588077055922f620c844a917714840ff48b989ca153245bc6810c3319d430c48b5845e0772456c8ad00da036411f8208915b05f445648b3853e0dc2458c6ef01461b62457c425087d181e30382ca915b08f410348ab828604da454c181041515a62b4860c847708e411d48a187be153207fc209041603fc45041c5838a01b2453c325082922962a688710cf5228e1db8400914306ec036489f896610fa44ec4210881226e14f850306d9226627e84ff0549171e0cf85c70a61225e3338682912b0a14220423b847601b2449c64f0cce186a448c1b501fe01b2447c4df0c2e19fc33045c78d06199c2e3464b8cfe192a2b6c56d0c7d223619783448b1f163c2cfc6790b3d171633f85c4911712cc29e47b38f660052326c6750c991dee3bd86ad002907ce0fb81f30e7116be32e85ae9113219c126488789fa118c288488590e218ea441c8410b692206117854c8b97172c34585928983130443fc05f059615f433c8606869713e41a5844090fb212c129487b8bde190e32286428cfb0ff433e867f0c7921e619b836c90ef2124330487589ae1524439c8710cbd219e344854a90b70944344c85b0d1117c62f888670a99195633a86548bab15c42ea48718d161a22437c6550cea1a3a436c52709f521ae0818095017921a626384d690cf15c434a48658d1e173e33a85ce90c71a3c430c6750c451366245831109b1217e0a5844a90bb046c128485b8d16179a42cc33706cd215e33f859490ab1a2c33d466b8cd613b2429c44b09d2077a428c5f90b0b017c2b48584909f046c127484d8236093c299884b8bd2212633f867c908f028c3854845883204fc0a5843708961924329c68b0ca5210e2f388418d16172a41fc6750bd520f6001805f0aba19e42be45618006157e2b0855e9077199c32748398ae217c241bc67f0c2d20d61e083cf05b920ce00182cb0abe19cc3044567800615a42b348318b960772417c123024201b2416c77d0f121e0c139834085b30b6400a482b8296112c414c4e903b5209e0598358904b053c264844a90470a141a848218f1a1d5c106821d0499) (ReplayFast.packedGroup 6 0x165c461878b09fa24043be84690d7e139445c854b07b2257425f89a9853e269e22b89a589f20d9a35fc64f03b6077435f8784831f087416785e70bda210443889a1031d262e234898a934308740e788e70c9e148444c88df03b6152c2a680a9015a02bc0a18147133e1d3c45a8754933f0c1c29088a701a20e5407780d50096168c2cf85810c6600fc08b807b06420f9a0c7c21d059e179c420818e8dcf122c26f42cf91ee21743a8418f843a073c44c864f11ce076c05487930286063c3a786e71005063e4cf84f509ee148c292869d11820fb4077806700c2025c0c7805b026e0b3a4cfc541134213e419d8269133e120c09b49158086244c48a816c93470834453824d01a217a407785c50096067a4d0c36d0546025c4a58266933f13e419c833b04d2004c17e80ef01c2019c0c78136914f083412682010bb217a2373c20d0dcd219e4cf81d70a7e150c27a84f709de144c29185250a22089445388670efa010c4d087850166268c2e9859b0195268e05985430916193c0f084e902961e2c443893f0f1126864d089a30212025c05e48a7920611a425d82f705e6229c17e80ef012e20d407088c106d601841528031057d219e11281d710ce21042e785e70d1e15341ec840f134626941ef88f70ea1269642e88029347150c1b5836710d60a8c077888705fa12ea433c1cf044a193c473889903b602a40a189a10e9e0a84403820d08c2093425f88669343150c1b6836b0546221c25d82f305fa105446080ee933f1e0c3a681cf041a087429f824d09ee13bc28985e7108221c432788990a9a25443fb46c783ae1b1a4cec53f0a86148c29284b712f9264611781cf113225240ed498f93221c6c36c871d0e06073c10e898f0aa21c5408d82510bce17ac42085970c9e2404389837d0e15264638d89910db1266e29f85430a46149425b899980260044336499193221c0a4cbc29f057d265629f85430a46149425b8993802600443bd4991839e087438e898f0aa21c5408d852104a2179c2f5884110e217fc32788e71132076c2a687130e3202a40a183d9116a0da438582951305263e29f85430a46149425b898d80260044317498b853e033c064803901520b0c44d826d065a0d124c4c7930a22261440e898788d21f724c2c53f0a8613dc2918525096e2264009801101521914133836c9307010c4754679802619e24a4c14712911eae3ed838d008610443d5816d0b7e1a524c0c1f10eed08ae11586b88dcf046c373497f839e148445d82010a9a05d43e6c39504851b1e36387cc92fb004c008866692f7154c2a8879e929305144994845893a21124a0c13f11b5231624585428f9b1f0c38d47cb8196172c44c47c784ea0d223e1c1f10e091efe2e9860306b11eee2cb89408f6f137c3d9c5b90cc51ebe181885105391b1e38087610d8d1eae1ec85210a991d8637f820d0e051b1e3b087030e361b6437e81cf043a09342f388410c9e239c38986c70e311e4e27e84ff100d1d8637f87030e361b6437e870b039e083410e8043049a179c2f588410b72239c38c816d027e1c5c3a2c46308421ca6220843f05ee011a373c6e7043a1df402182530e1323bc06746e7849e179c2f588410b2e0324067803b008600fc3d487cd0efa1ae40e78933028a076a36bc551082a221c18886f5093a137a363c89903b61afe054814311691ae60e786b5828e076a247c48f10fd1ace2c286388d6306042b480128d4314ac1d5469d86d20dac28182a28d33108c27d467f838e072c33f468b89321cd233fc23b00da0364102445b88b613c422f4679802219ca33bc17d0302179403646758022195a00ac6c7002919be36b866e8cdb1a6433646678da6199a332c6a90cc9195e35886568ce71afc3d946458d86191231bc6cf0c6d18be34e862e8c5b1b2c316462b8d4218aa313c6a50c4d183e35c860e8ce3009c46242dd8d760b72133c03704cd096e359825a851b0c2c14642a586160a92150c30b05410a8e18582a28bcb1aec2f2429d86060a7214dc30305350a661818298853b097c14e429b84be0a6a14cc25f05310b7635a82dc8027004c16e400980120b72008c01105b900563dd80148cdf1f2c00a466d8dce0052333c7c7002919963b080148caf1e4c00a46458f6e005231bc7c3002918be38480148c5b1efc00a462b8e520052313c7450029183e3d580148bcb1ebc00a426784ce005212dc25b002909a61348014859f0b3c00a426584ca0052135c26b0029178e2f285e28b8717942e145b38bca16ca2d2c5e50b4915e62f2857880bf18dc02f40038c6e000a2d6c6730b5917de33985f68c0f19e4303455d8cf215722f9c6790c5d177633c85dc8aef19e42bb456b8cee15aa07ec5f301f916fe2f985be8b9317cc2e445898cea162200ec675003917fe33a85fe8b0f19fc2c345d98cfe17622c1c6450b0515fe322857e8af719142bd46038c8a189a300c6450c0501ee333807a8b4f199c332458d8cce195a2c5c6670c010e5e3458396811b1a2c04644ed8ce213b22c4c66f09d9161e33684ec872f18ac1cb45838c5a0e5a176c60f05d903f62d380fc811b162c046457f8b1a023203dc58700f515ee2c4807a80bf160c02f456b8af6017a2b2c57f00bd00762b5801c800715940014933805624ca463c30f118d14ee135853a91bb13fc4a448c584ca237245ac37d1189)) (q (ReplayFast.packedGroup 6 0xcac0e7864f11ce2074405898b100102d605a871c825b11a41be8510816b0284400821d039e1bec05a812d0c9e239c405881d06fa0dec3ee88130be2191602189188be309b4139881908c6227222ac70904a104b637d85d30b3604b4409837b070a202c3ee80b30086032a096c5d30b361bec08d812d01662442096c59b10160df419540b5825a08740e786fb0fea1fcc3e486d5016a193c4738989103a010c443881904e62464409840f07b208740e788e70c9e148444c81db028e11542f88250865724043ee40b58b9e1a3c10e8521016a153440983d9081d04b628681950df604b410e81cf11ce2074327880b0fe61f2436a889903b602a40a18147116a1f7419584550bb71b0c1284455808602bc290821d12d90cae12383f10ab109be2c58598825b173c34788410bce174c30185d10b1615bc2e685d9043a1bec3f987c90daa14842a5854d07b202d4409840d0622132c26384c304a2044408b805f0b0216142e086350bf204b41f3860d065e02cc1ac829b008609bc15a40b5843a21042f3885d0df5016e02d86a5016a1e04370832b07eb063c4ca432b8aa21e1c08d822504a2179c2f588410ca621c42cb88c312021e2c3be84fd0d7e11a427288b90a960f644ae84bf06fa26a205ac6450dde028437686b90a1a14842a886f30dda1bac34b86e5043a073c0eb80b50b9a21042e785d9106e179c34782510a96153408e8115097e132c26384c307b20f7c1ee83f50b0a1bdc30686f10f260b7c2ed84550a160caa22ac0d110d6080c1b4836b10ce05c422a84f7095e1222195c2df01de01541a48031065609b413782c70dd1176e2a584c70aa21bcc2a683df0f261bdc25f80970cda10a436340b58a42154437986eb0d2e1b9410e81cf032a239c44c81db0dee02a40a18147028a1b5c34a86930d2220e42ed86010c06169c128811d022a017c2c085850aca17042c885f910ae0cbc05a83df0ac20d5414d831b007a09d415a485781521bc405b88b501161ba4101831b02ee11e426f46d789fa1544379854b0a9a12fc1ec83df0dae1bc235cc18f1335191632280a10a1a1ae2339c0970ce51ae62a8821d039e065442b864f0d721f8c186830b06d2237e054889890af08742e685d10ba621042e785d90ade162c30185e70d1e215c10e85210a96153442e88de92ef035405680c891bf0c1c290821d0d8a1ee426584c709860944088811700be16042c285c10c6a17e409683e70c1a0cbc05983590536010c1378315056904b60e78395040605dc0a2812d02d1215e42e87f88d7308740e788e70c9e1544290889903b6237c05480af0286051c35c885710ba073c10e81db028e050c44c80af0152237c29088e70c9e1ee43f28803101e22d43ea8251008625b608b89910b021ebc13a8635056217ec2fe8871106e15341a4839107cd215e3c985e70bd617b443885970b4e152c2a684bf07b2215c08d83dd12da150427a84f706d6201c480845908d21f4a4b6c3070f26122c25784b70986219c3da84df119624e618b887e90cf0da41b5803706720cec009826890af1e4c2a88803101e1b5e1b584f90d8f142c22c46b98ff21fdc3fe811b116a09443e885e70bd6010c43885ff0a9a23ac1ec829506d1191629f854309ea13dc27785130a46149424584b70d8e063c32286b88d8f08740e7830d06120c2c20887e7023609442f388411132193c05489768c8b087400880130d8e099c0e788990c9e239c0ed80a90c8a18dc0a1837b06e211841f6806709a11ae610e81cf0d720c34185896d06ce046c3f1893904a11ae610e801100261ae4363c5d11082173c2d385e70d1e137c128854d0622046c1ec841100291ae60e7864f13091a9638186d90d4a154410e81cf0e2a046c12885e70bd621042cb864f11ce22640ed89010e261c640548143116a1c2a001c0030b8205da352c05b0e1e263c0c7c53f0a86148c29284b70011016e02d80a10e06016c00b818f0db1163e27e8922831f1bfc10e88f70bce21c42eb8841039e1d8444c88df015a02bc383897e80b71b1c0c782cd00ca01a416a805b059f03bc04b80e0831f063c167873f0dc208942c785510f0e046c12885e70bd6210432988710b2e230c480878b0efa0df435f895d1171163e29f85430a26148c292899309620bcc17e878901de04fc04b80e1020e10443c3811b10ae09443be85e706fa21c44ae854c859f073c10e82cf0dba1b9434b88f70bce210443886a50aa2163a352c21d11ee179c43885d7108208340e7853f0a86144c24588a71132268c04580f7027a25fa167c18f043a1a942a882cf0bce17ac2f6884110e2165c4d086b90e8e1d44367c11b12011ae610e86b9039e193c290889911be152c2a680ad015e267a352c21d0a7e150c28985230a4a1a9442085cf0bce1a3c47b854d07b2189c1798411059d189e00880130c4d1a9610e81cf0c9e226446f81db015a02bc0a386a50e9e0dec3a8811b06fa0b3c3a386c38bd6165c48046a591ee179c2f688710a96267c2a6418f8dae063c0198035006e1a94356820d039e087412685e71082193c47386c30f261b3c1b684f909ee1174285853e8daf1b74370820d039e087412685e70bda210443885a711ce1bdc36b858f8de6148444c854d114e03ec1ef83dd011603542c780b6831f219c2a8818f0f0e046c11282510bce17ac420865310e2) (q (ReplayFast.packedGroup 6 0x2636004898c935f00ac01480ca92fb25f41b649ad852a26ae25f84569353179c438854e934f089c11485649343192c2fe48ff906e242242dc85b000223fc0f581f10eb923fe4c581eb11fd267e290821f1141267609f84369337046c38a48ff93361dac2a1853f0a26148c2928995043e12dc178873d11ee179c438897b0a9a23fc3b6499b8a8614fc24585230a4a087c4ca84b709621cf43b7820d11ee04fc3d585e90ee2192c4c789130ec526563b3801300120044332499382361b3c128498f89fe04b242dc00110b6262e0f5875a93130cbc4888357130b187c2c9485b8aa6000442d897f83d61d724bec0bb07da0d9a48cc8370c96243a42dc5510dce246427e85010ee21db408d821f10b625c248cc6e703d624624bdc521114125de2108463087d25c6290805a8d9f17ac2cb86ce923315443b6811b0a42087c12885e70bd617b443885970b72169c02d89010ee21d8c48c896d91421daa48cc46906fa0a7c48c848b0a8213d4291894b88ae117449bc1c109a1246626b84df097e0c4449b48eb82d205b40a1803908ba0b0c20b826d0871231614f842111d2115c0e084d108fa10fa453c549113b218c1aa4867875e0ed43064857891612fc26b47ab8a42087c384c24d0d12016a373c1eb0dbd1b5e325866110d1128e261860680b7131c2a5400180b60004251881e8d8f15942fb829a8bb3052c2ec46b98bfe198a2ecc419089917061be8902894707c43d344918bfe1a3a000c05b000226043c641978012264a00ec46908b1000602d8197045e00043ff86f900f61d5c00e88110a421fc40e7853f0a86148c29282ed09620bcc40b8411082a04fc1ec87ab0a9a0de434788090b9e193a176c00912f901ee3f8807a803b05dc462801c82ef1fc43ab807b831e2672028c05f0b0217042d1817701aa080a000c7ff0df21e942aa88110a42073c000801d0916127424884a30a82205c27b84ef00a22104438864f11ce22640ed854d1012206c054814307b223a41c6836a80a3164c2fd804d039e148431c87ef0da21f14027854d0d2a175432788e71132076c4c88809103602bc0a1803b0f5e23a447587da809f0f741f0887e809b00fc08c80ce803b073c29086390fde1b443e285d9108221c40ed854d0a9605141ee84c3113202b40268991027a0072026c03f02320c84067859900f6013c0268832803b226405789910b0a00ec3068317076a014413d801d05d9176632f8593039e148431c87ef0f8a176409e81390be204644c885cf0d1e15341fb84de8bb316d40e785210c721fbc2ec88170d721a542ea864f11ce076c404881b028623a43ed86c3808605b235cc65f0b6a164c3f787c50a9a05a40b684df028a00ec1fb85f080031e943ab80010e361504292852304ae1a963f888f500260fd2000c7570966205c25b84af0a6a122c3d2855510221fc43f786d10f8a073c38d83f50002004c420864f11ce202440d85030672252a000c593039e148431c85d9027605042f8811302321a944c8805f0b0217042d180008be3033c064803f1265176632f86490c2a16d429085d9086e173c273868f068615341f984de832f016c0cb85f0811b0ccc056808c8c4f002431345d98876097413e899104df00fc0b6421986660d0a0cbc22f03e208640cb879f04de073c29085d90c9e1e741bd8415081e231418883d909be21cc2a645d98ba2173c2d3868f0a9a0f6420883110dce150a0cbc7410bb2148435781cf0c72065a33ac0130022002432b426f839e154c4bd86af0e82148431c85d9032f19d432788e71132076c3ce87a30152050c45a879500860c6c13786b90ade169c03d816d032e137a35cc599120119d62e985cf0b361a3c480854d0a961e541ec83df097e131c3ce87930f460df414f8469134d17660e785210c721e5c3c886af022604642c285d90c9e239c44c81db13221e743d787a3015203140a1813d116a1e54475816d0b7e18122ecc7970f2217442e785a70d1e15342a583dd07ee130c30684a309bd086611781950bb2154c10c879a8bb307c429f85250a8612dc2578799031e004c33a42198aa625ec10c86c3039e148431c87970f221abc38285d90c9e239c44c81db0f3a1e8c0548143116a1e54021831b04de24042c985990bae01ec100804b12e109be0218899015e1ebc13745d98a42073c2e685d30b9e1ae42ec859b0d1e168c100854d01f20e544bb46c3839e148431c87970d5e044c08c858100be16142d185c10bf2000432788e71132076c3ce829d0f4602a405680c5028622d43ca88eb0bf6175c43882010a9a0e5406a40018a4217342e785d90d1e080445d854d0a960e5423d80008433073c2a985210c7225ec3cb86af0d4a08640e785210c721e5c3c886af0bbe17842fb86b90c9e239c44c81db0f3a0a743d180a9015a050c0a28561116a00ec3ca826f819e09bc47546b98ba6173c321868f0a9a152c1f083dd098616042b18321076a1002352c113023208642ee857c8c73051c26581db10ca152a2f8c1f10dc5016e02d81d7048e07ea1fac0a1012e199a05ac78107e9016e02d878f016a1d6437d821d039e23dc2f388410c9e202c2f585970be20df41bd87dd0d9e204a2f8c6fb043a073c47b85e71082193c43885f10a422264453854d015a02bc1ca80d507ce169431c45f1843a23dc2f388410bd6165c2f488370236) (ReplayFast.packedGroup 6 0x117422b81c102b911e627f837b0a210b3e1a2861701950356139843509ce0d0203ec201011607fc100847901aa1694306402186f20a7c20682bd11a20b141f582cf004201f2514c4a1112d289e30185d2941f1c640508a0e944b1c040508664944702e419d889a942b0edc50a852e94430c0418189bf0d720aca50fc58b0c35228e19081191145285e24c804304e6285a50ec32f1275286e11781cf12f62866432864e942f0edc18d852f056a17fc340490d921a10d2426c3b7109925c60e7822f11ce21944b84a158d0218641a44a13906e2232508c7d5053e200a03ec07d0061283e38c80970c6d283625088c894170f9c2a64a09852a0aca503c0f101f60ff2339c0a10ce507560ea83330b0d281607880ca9407106c21a422d839e02bc1164a018d361c1c43f49ff8c0e274410e887e93fb24d429749fb8236094a4fcc64b106e09f40a0890e93ef073c47349f5822e094a305c4c30a950eee30583ba93e703dc10049f18e2a025c050801493df0ee424f852e80f301e426f49cf883a273a4f6c42108ca10fa4f5c9af136a21fa3a4c7490d461d0c43f49e98a7e150c0b885250962154a4f3c5250aa522ce28188b29287250c46549e5839e08bc0ed864f028623a440548f993ca158401d88f893cb04e40a2816893c7076c4a481dc93c3045c2b249df884a09aa4eec4250885276e01d814102d919be050866e825705b4095816a93b300fc0a9816a845b08b40ee41078aee041c24d8606891b126c24684330c1a159c19983448c23135c26f81af0023184419140098fea004c00480110cdd275e25f897493ab149433cc7e10cf1266629285230dda00244cc49d38a46149433a419b80a6066a4e8c237046a15f24e7c13b086d273604b80a10ef5272e01f8117019d266637685230a4a2662178c4df05e20c842be48f591ea004a251c4a3068618c61738630939305a400c816a938f025c050866c938b15742b0857d098b1314304457b8af6073c3af49c3875e0ff24e0c02b005203324dfc301060e1372170c2e305c20d22134c26904d613ea4dec301060a0ffa4ddc317076a0fea173c34305ce0d12318c5630c620ef24dac26104ba0d1243ac50308ca2312319c55d0c660f9a335c52101ea066406445a9822e0942251c33107220d0a1cbc11909450dbe19883af07ba0e5a121c3950485066629080fb033103d607980f50a99047e1b7811e8487022c1214589860e0c142a4457b84c2098c33544a3807e0c842bd44918a420f840cc42f189be135c18b84a284631484118821d8996152a083c577087609e4303400180021c8c397873b0e7207ac2488721043a1b6c08385430a7e148c2928553096e1c7c10685ae820f046c39986fd0a8614fc29185250aa60bc417e8415082203bc1bd810707dd154e3968874892307c4392421d8db6154c2a887250e66046c2d7820d0a121434285871f12421cd436d86fd0a4208744c485a90e6202a42c4872b063609cc4da832d06da0dac14a83d9055a12442a649b58a4208740e783450c2a2104438866b03b6024c2a5841702861cdc4d1c4bf08b116262c4832d09ce0db444d82950e6e024c26386910b1a1122490c4b3124215022d4c8990b9624422c4c521043a073c2d487370832024c2c4868e8b530a7c4d1826d068a185442088710cd6076c2a58417028616a24d1c2c3057a020c05080308c570284315498981660f7c4c445af8a4208740e7824f0bce21042eb88711132076c45d8201012615342a580ad015e06bc097839501aa05442d785a290eb002400980110c55024e10f897080030004049881f10b707ac3ba48358b5a054a049c00110b6024a352c4c70a9115de246841b086d0fde26e83f70a9d0676261848d09ad0666119854c81271e34049853f0a461fc429282ed0a261dcc2a1807b091612c43ab8817033204fc10f88f70bd2192c21b84e913461c6a049c773012606660f387a482eb190c2de4173898e21d2049c7730f1a1ffc0498817033a1d5c10689b7093a04fc2f485eb0bda171432585b90b4e067c0cc8437087605a426f82e500e605d40b9841904fa054c2d5857700a506760ce871a887b10dc0b48417028611620cec2470f1a1a942a0848b033a141421e881a833b091c352878d033a20d2352c7f10a46149429a82ed00b203bc04b80e10d4a019e0338061039920d640d8541091610f610f84c712e2070e43984d6833b1fc40ce85230a4a0bb402c80ef07ea025c41a80e102b204140f2419d8fe2150425784b705da0fd42148159026e13ec0d083a701dd024e123878d136a1d5c10689b701261be44de85eb0bfe16e42cb87f102e206742a084f50a4a110c17687ab04da0a0440d87db00860ac40b580cb052a050c05481e508c2070c268419d8bda169c3f8848b0a6a12c421e84df09f60bb41888339074226fc0ce46cf8072033a0cec6f90fb60e2c367840d102105c629184ab0a81024e10689bd136e17a42e289bb0da61fc42108441087e0bdc013848b0a6a12ac27d82ed01260e9c13280a701de0564025813702e206724dfc465137526f628289bb8f56206a4dcc3f50e3526de10f88f6936b1fc4259854109ea148c292844305da009c17c81a9035606c40c981cd001e018407080ef014d216e000885b136707ac3b44679801219e2434c543091621a233ac7990ce926c63ca84690f45)))) (q (q (ReplayFast.packedGroup 6 0x15bc2c685a70f0e05ac22682a909bd298604e878f08da296c3c44a5f88da1e2420c809d0f1e12640f5875b029615bc41d858d0b4e05ac21a844d09be00e413682950622143c15f4a5d80b6131c0e14a5b80b6131c24c81c294b321242db4925844a2494263888894a302743c7888d06921e141db837b0f0d293e26584c310fd19f633e8532949b21c44a64a1f849e26ae47780cc92bb287c15a492b80b6152c4d5878a91d7131c495435b929a218c1ad42a9852a00e418882a90efa11b41c28789057e09b421a473f906e24ea35fc213049918fe282815903c915d613980a30f050e1e02384b105ea04262a084f5087d02761c3878703e21ddc04e81f503ee296c39140b586da04241b3409d8efa02d4284850d0a1607c43bb83870f0e1aac3bc877f013a07d40fb81eb0e461b843ad811b044a09442f385e90bd617b4420865310e220dc32585b90b4e230c2ba878b0c7e231435f87830f12139445c81d111d6276c2a583e107ba123426582f08c7f0cdc1b68a470213042404780bc8aeb0a5414f878b098e112602d84e1089102763be8575052a1e141c3895d03e21ddc3c386ab0ef21dfc04e8783065e0d544308a6d05d502763c2838712ba15d414a81f10eee29b40f88777070e1e1c35587790efe0bac430835509c6153434a8839013a09422bac0b5070e2574286850b03e21ddc0fb857485d717ac31f86630d1e09442a788a1022a047426584c30a3e21fc178892305d60fea367c5d30b9e180c347873e8aeb1e1c370811b14de1b842f585ef0b2e190c1ff83110d9e0b122b5c4ab12ed014e2b5857500a528ce18d83fe89b7094452584da925f14744974a2f865e0d524c5c6530bf524e619b8350925f147c43f4923864224e243dc0b30f03193c27583568e7f0d5c27188a08d131a2442e461789d6278a05ac0b514d111e643d825087130c6c26e412d893a135a04ec11b0dc2027438140b583d61d6c1c38787016a1e0c5268a59091604b43c48a4f0a4a0f1429f412d8e7e04fc517878b025a1df418d84df0cd216fc361819783ee1b82096c4fd0706248a05ac70314661df44c581970f1224bc0968781016a12dc23c412d931628cc3be8789125e07c43bb81eb0eb60e1c3c3873f097628bc17d878b0a7e13f4234812d09ea144c2888785044a0f7c1c4832f0dc2185c2f3885c925f07ac3ad847d095e11fc39f813f145e1e2c27e8469025a144422b84590f0a0e2414a8143065e1b840b4892f104d28ce4c5848b070e1e1c18d84df0e0619840cb88370c961e2406a8913075a04fc05a873e9317262c38146598892196432a86030d1e0d542718a2a93171e042a1853d078e0f5c52f4197832e14fc2a18525149d065e3c083c707ae293c0cb85230a7921a641b862088f30f1c0cb438783e21544530838714661e0a1c3c98b10d21544528878b09fa14441c2877d070e1b8423c8785016629743c482730aa211e427e8511070a1df41c386e10f0a0cbc0fa872300860b3a52ec55110d211e4528878b09fa144435683850542298425584211295294652e83850efa29842a8848b10d211e43c28a6314a21e2252ec8690aa214443bb85010eb613bc530853f09161e041e783d30782065c2578761098e29744674a63883224fa519c38107962992434c55114a2298c53387830f12143c530848b0eee15443c080b50a7e1494291819705e610540878a6f0bd217b432585a714d621a41398a3294df0944536c225131529ae39f843b027e29a60fa872294cf15441e58a610a1e299629f878109ee1494291835105ee065a530c55114c1298e1e9870294c31e0429e85430a4a148c1e78196924b089449288ce94bf148c0cb49cd939a1c0a3bdc099014a1dea52eca4b09ad296e52b86e0949b296405a84af1499296629e85430a46293252bc11b00860c6c06785990b2e169c2f5863f09ba09442a383fe930b0d5c4c280c8904b20944994a4d8f020f145264a558f06294e05187029087239c42182509487131c5214a518f0229442928523149e065c1e7854294a314fc29e83c1149d19061e585510a7d162e2c58640949f1e0425584b1032d20fe05483d90d39094e41f8252949b0f540cb4a4b8b4e17b2524c84103b5291e27f837710b124262fa8298912709cc4848893087529160dc8a44944f193c5138972948b04c40c64a4382960894128844b0b1a17b2520c14b0b26166442086530ade20940b5803f1266077c0f08a17044615f251fc299147b17dc3044851889611240a488509477166c32180c912a20ff2428c851053128e62c685d0946f0d44013828e946b13942a54a31831604da517c13f093a236a50bc1d103a615723ddc52f0a2e1464306440f8dc226043dd840f0f0d223e464887709ad103e0f5850b0a1e1d6c2078415062220b42da865f09be12643c4846d08c61df43c58043029605aa416c3d910e21454112854c8f771e0c1db811b105a1e24236877d06361eec480482d8f0607ac3ad83b7085e126450b84e109c628bc3c584690efa20b418d888e945f126408d877f0ef2236c0a0813b1276185430e86530ae228ba50bca17146228ce3be84690f1528c620c849902360edc3bf877903d614bc3ad867b0d0e236c3298571028204ec517c8250be128b62d284a510761a0c2984a2b87be152230bc61f10e20d544d685488b4b12944ce41c189fa) (ReplayFast.packedGroup 6 0x28fe1828a3e94031c345004a6782c600024bec50712f902360e9808c92d312b44b4436f8a3e0dba3d7c02f0f5d19ce0518672938f026c4e345c189fe1702313c74b0c4d0bb63f882ec8e0714a4381428d806e0a32152c03705490a8e01b82a28f1b00843c64a658262057a3bdc03f0ef5272e06589cb0ef700ec3bd4a638c9e29862ea84ec94bf16fc0b44a5b895e14f2477c8ef0191031e0a580c694ab0efc1e4801287db17ac128436585de0ca21b0c4af0a850afe1b28361057d042e08583a107d9294e1ef8a2694a313c421f4a3f87be0f7451f4a41895614f251cc42108ae252c23e8976854300dc150495d92ba0d0251bc4c70cb12736214815508b12686139890c931b09b4220435587be228427183549303009c023491f8e2e028448f496f867a13ea05fc0a30e2d025604a80be928f12641db84d710ef21dc29744cf844e133c2a5492b8a2a296a493c499111d247e31680970e2d2466293820885270bdc14948c586a2026413248a78cae025c382488393a215f41f0854c90871e6c41ec0a30e091e163b4810381461c0205fc103017d0ae622c82b908c11dfe13984dd12321982387c70f1319196614b83df0cb2138427388a68efb0cdc1b983cb146d1de63f884ab09620bb2381c5270a560022355c1bb037e04da2ccc2fd123d0fee18d83fa88bf01dc03a83fe80430084534440f89322322203c40f0c5110161ef8356832f046406684df0b4e166206ac147028a20f2010c0211301031e0598297018e0d6427584e703be28e422640c78c5218942ea858d03be13a4226402183d61d6c1128020813b0cbc413402194a61e0c010829501aa1df40cb81eb0eb602743c786ab0ef21dfc28a80c7080e1e2c14f84050f09101e02d886f1185101628a80b312ae0784314862110c2051c41c88490d1e16a44f7854b129a130c4b140c7813a1e3c28a8a530f06008406a877d032e1aac3bc877f0b9a21042e788490bce1a3c4f785a90a96253402d84c309961e2c4b1896e804303543be80c7032e030c0f5845f0f0a0df42028311004110160f5875b013a1e3c28a84ff0b9a1a342a5894d097e0f641b3836909f202a422b81e102961e2a010c78303d61d6c04e878f0a2a117c3c284ff018e065c06a877d06fa1444325802106ce0db41ec80a90a9a1a5434985d50c8607840ee8781029613a43c3878b080a231415e878904da126421a40218f0607ac3ad809d0f1e14540b1845f0f0a13fc0638197018603543be837d0a22210c1ec854d0d2a1a4c34885d50c8616343c087870806101420388c30f160084381478182361e02421c45f0f0a13e404e878f0a2a07ac27f80c701aa1df41be875b06d202a449582230d2a1e2c2ea845d02860782416c33701691e061db83fc8ef7285c2be445f83d61d6c0cb80b3018e02743c7851504461e2c27e877b03c2050c22e845f084212fc3c4849905511dee0f58197013a1e3c28a80c70eb602cc111878b09fa173c347892b08522732111c14b0446016a35cc8a10d2a1a4c2ea86030f011ab608d88a1019a15c434a45758a9a22141fe4311866e0ddc27f80b4844721940f040d583d61d6c1128247018e065c02180d50f0607ac3ad822302961e2c27e8311028602743c785150aea1a542a584bf08b210a43bd45758086103e2b880ca862302743c78515054e065c0f5875b0d5a02a40598785066e0ddc43c869d0a220a541ec85590a9a100c34983510c02249a111c19703d61d6c04e878f02d607642da85b9015202cc43885eb0f0a253442e833707b223743c340d5832e010c06381eb0eb602743c787790efe29b428a82230f0a13fc188816b03b216d42db85bd0b72210443888370b3618042f581db0a9603542d481d1099624ca188c2230f0a13fc0f5875b013a1e3c28a81970086050c0a5878b0622122c24c89770f110c4615484bf08be116414a841708421e2413982b1134210d2154c1c30a95088e0f5875b013a1e3c28a819700860a9c356835301660a840ec814302961e2c27e845d08be105c21084bf0f12152c24c827304431a34325843483b305ac44181e081ab065c13a80cb05620d14528888d01520a54196836d0f09031e0cb81eb0eb602743c786ab0ef21dfc063878b08d2118c3be878900861264154822104461c0c051878304e60b3c18a831f01aa15c42df816b03b2032a06ac2730c3a194406a8a03076621fa167c4df0d720ad2154c0c70f1602743c784630f1212640cb84690efa010c0f5875b0ef21dfc154816b13b60b3c2f485eb0bda20dc32585970b4e137c18f894914aa02743c78499032e010c061833f01aa03341d6810f081d0b3e0cb80c70f1611a43be804303d61d6c154816b028e118c3c489db02561aac3bc877f0b5209444a481110e0615f42ba855d01461e0c19982ce8553031c3c5809d0f1e118c3c48499032e07ac3ad85b50b7217ac331825110ba137c08787870622142c287882d08250a6650b81de818f07ac3ad814b032e031c3be804302d616d442086531185031e0f5875b0296065c04e878f0d561de43bf82a708da1e2424c841911b6050409d8a41055208841118a5f0ba21a0c14c81df09ca285c298857d049200fc0634299829602b405989330aba00fc2fa816b0532251a154c46d0f12106404e878f093207ac3ad814b032e298427288e7108617342e8811b0c96)) (q (ReplayFast.packedGroup 6 0x6043558a7d036a071410d85a109ea06a40f581370916050c344824b0cbe194c40d88bd102d1a2626b824b898e206a102c6d7119907163558181036a06b40d481eb0916145452e881a836b00340c086ab124e078c00681810d5608144a78891036a07140d480d90495081634481ad115206043558a7d040a03640e287250e420894540468982c606d600681810d5606940338635026e13d40da82068cff26ac1284635836605820f1c1811152004c21581370d621aac49480d903c629ea2e5c14104fa0aba031ca8507b610a4355818100c609de0d2813703660732031c007115206043558a7d01460a4c0d68087089a2a141ed806300c209142d086b10a260b7c17981a500de12642148129010204dc0a182770ed2026c36f81fb0b961d8c2edc04304e605ac2db88370c9624322e5c997058e25b4344876c84ef126413b85cd0ba221042e78837109215bc2d385e70d1e14bc0b584d704a200a42a680f50722248c4da87b08593132c2c042778932111c16487b10fbe0aa404d81e1099607ec37785cb016624cc3fb87af132e09dc3e842c9905212640ed81e100560aa42e585db060e132c12e82c90b0210d404d86350c921b9443880b3142a282a2edc02b05520c1c26585cb124615f42c283b3142e1eec52c89c88b9703c407d85db04a1021e2268a8507b610a40d680a3000e22a40c086ab14fa003c3de86c90ff61dbc0d281a9026e122c14981430366019c0e6806f0102021c53d86050b421ac410284f705be034404d80bd03f6177c0ed81e109d6172a2efc5150b9a21042e788490bce1a3c29782510a960ecc07a89228b971bd428a87fb0d921ef405780b3100a265c3eb8a890552010c46e892302d60f641d985830b790b1e1c28469058d11360c0842902b204da1a2c52908fa13ec230829f0679007627e801c835b060435581a5000e003445481810d5629f40518a87052629fc40f848b0cfe06b439d81c501b2081410588910e06092e17d80ee835b1e9c40c8801030206540f5877501361bec11281eb0f4e172c3ba81630496207420c814b0359092e3d3842908d204dc0d981cd0102021c1258997058e18a440583850ae202cc4888812835b07ac3ba87a70b9611340b5803911b605040b181fd025206b42e685d10ba6192c2c68603086a09b412589791039092e2148469026e06cc0e68087132e0b044058295013906b601f803902c61e9c3e487f30daa09840ed81e103a624cc05980c50ac206b440585df039a085c043824b0bce20e43298345104a09b44cb881c889b236c0a082a70f921b542da88410ca62a2c40e84190296239c22681e1142e02cc4844a8b8b6e192c2da861f1082236c0a081630fe610a42348137028606cc0e6806f0102021c1308829086a09b44cb82c110160a5441348db91b620742148137028605a42da85b71082192c4148436836f06dc2684a898dea1f5c40689930e69265e1be899687ef17ac33183f704a12a1e0c086ab035120d641a89a6950b00340c086ab124f19fc0d246ab9152016435586b087b705541ed41c9898e249a0e2c00d129e07240e24a83902e126440f4a818e6a24ac39b4a7d915a06a247dc4b511f522b62568a7c8d57060400688a900b20154009823b085624a42948105115a1aac1224a7f896e12bc009435b8e661cac398873b0e421cdc36d83df052e02cc1ad4a7d896a004a53cc7330e561cc451b873692db25b43b641b5836a29e253dc181001a1aac0d28a798cfe0912157c499087509de0a0803d04ee05b42db85bd0c96180421d84d5055d29de29e82fb0a7d0f5611781da878b0f141ea899494eb12cc539c5250a8122a606e852b115129b629381710a8212c44ca4a4d831624a24fec0971449171e06e80ee8473129409f85c6831314a411c8189040d2256211889492b320dc42489fc925314a410547858a5603741044569890615a233ec225043e1d6c29387750f0a089433e83df02360ff431e88370e02256405187688f0b0edc3c2467d844a087c3ad8527048e0fc4536867d0ede15642e087728cfb0894536867d0ee523ce03b80ce8cfb089410f875b0a4e1dd4294852b132a23cc08d851309de13dc1be867d04261c0439e80a1012e28ec3328685030214bc24585ba8cfb0df4112821f0eb6149c3ba85290a562654479811b0a2613bc27b85330cfa19ec1ec85470ca60d9c14a829f12522932479c3ad076e23cc3b44a6d844a1daa526c2250ee11816112876e8bf3213c2edca4d0bcd172e3ee8a6d00860cfc3f986d50f921dd411285db0222045c53981470b0a15f42fc85cb04ea052c3ee8043103a29d436185bf0b7a18142cd82b1019602cc14e45cb9292285c06585cb03b929d600b81410e8a2062539c16b0b6a16dc4208871106e076c27284eb117229c62a584c3094529b64c98a6d14df08943ba4a6d83d6207a535c4190296113432d86550baa1a3c534c8b911cd0f6e21483da949f03342e581e0868b18741a249a38286268a350c0dd0d4118460168610832f00fc0cb44a3936a128a51cc4fd147128fe12f8a3e946310ac5184035806a00dc22d49ff86160c3c22d42eb87be0baa4e2c58913fd18464df8610832f0c840cb44a3860a128a3bdc30713890e1e014877a85230e1c1484923860e293a30bc3011245035601680d484c3098430b4963860a258a027c305009d) (q (ReplayFast.packedGroup 6 0x17fc45f41058a9e153428f8922816f0cbc19980b681bf041406f44cd898e0f7c1f08251059a179c18d8321062e194c438885109c21332415c4c713520942225c44b10561394473486f83ee1f9a415c4c700b6112c437882a8b1b14841ea88650a99112e2e7868f0ba216340a5844b00b5236627f889907aa02a40a1836906d60a8c27c88d891eb022c00141c185420702461c225098e153c34a86910baa163446148e98672037a46dc14b07a9235651a81da82bb057422c411d823a094221cc141087119764388841053e1974466c0a9117b140c0f081dd0286139445c854b07b212fc34f410b8cba226c460810a916f026c380407780ee100223cc479146522b623286898842227a08ac1150d1122ae015802d03c122a6012828e8383118c0e048918a2a27bc49146558c36138432a41c1884207040038744887309f421c4859908221c4534475b844a087c3ad406580ca0d5a425c53f0a7a15a41e4482f82c2011a413c423091120961ef88068217042c104454587ba270a267c98b056113362a584cf099a013a225c4e10a8a112a411c09b0e091fd604d87108fe3026c38e43fd83722992124c24907f9057e0af81e50262081a0afc1e5040e06e40af46c787be28ba181c3030d8d1fb62ad853e8fd304541fe47e781361c6a3f1c5270a791f862318a388f9f050c52f861c80fb27cc03e47ad813202941344799804e1102316c161002618b23b3c02708851d2e2a184b713311b3e1e4871a8cdb12d425682ec8c5b0c2c33643bf82c20c2c009862c86db0efc1b645e586f211ac14f89a508b90f261e383d705d90dce19d84fa86db0f241b986cf02c20c2c133885885170dcc1448938802b0c2c0b0801300290a26145828905bb0b74185801304c900de1db85e4806700cc01b836c8e5b1fe41e9871086eb22ac0b541f3866e0dd202bc05703e5018e02b8062836b015c0da408780ae021a393c05714fd1bb602b88ac8d9f015c52a46c980ae29f20d6c05703591aee02b88f4831f015c0c7401380ae004a29dc0570a7503fe02b80fe8477015c11d406d80ae01b2355c057105d1a8619c87788cef009c1a84655907610d22f2c727127506f60de84d0889b0e8c27d437586ea208a209c5230a4a0bb2205c3390d410fde0128599008d0f6e03d83cf07820bb41e6c52314b50dfe40f881306f6202a18cc5270a810c3e40d88090fb623a440b42ff87fa0b8c1ff42d786fa197202bc0570fe10b561ef86ce859b1b2412840e581ca06a202bc1f500ad0a4e41c88ce80af015c396424584aa08220b0c0a10e1d02f618c84de80d71284298405780ae1fc2032c4e30d49015e0f8879900ae1d2c03287f5042607ac3b3806b0fda0f6c18687e880d707c43cc805700ca1fd43a5806984260bfa032c1eb00ca0f6c3f680bd0aa21f9c0f8879900d601a43b38245044a25c43c682930a4e1aac37685410236122c52184e114b9019605e85510fce015c3a581f10f32058c3f4849d03d61d9c11289410fda0c3c23487cf0636137c334883910ba113202bc1eb017a015c3fa85510fce07c43cc806b00d21d9c122822500ca1fb40a58971098e1e34293820902c21fa445e86550d1e0fda0b0c8d51241019605e81630a160c3a02bc1f10f32058c03581eb0ece015c1ed87ed02c2249435d82d500d2019416b82cd041e1c3c3c680970142179433b896680af07c43cc81eb0ece14b4032816300d6073435d82d500d20b5c16687e909721264472878d00ae1c3a186c49905bd0c2e04b870e85ff131c125c4a1111d02f616a82d7059a1c3c0f582ff0fce02f43f181f10f321d9c1ef822504960c2642e85e71082187c43d40bd83e21e6405e837d06fe1f3c3768993044a07ac3b340bd89fe0c2c186836703d607dc05e42ff86160c340f581f705fe1f8c27f837b017a0d9a17fc1f70dda07c40f587670f32058c17f83850a1e1f3c18780c70fd90bfe05982250f5a0bfc184830d0826102c08783cd04a21f842f385eb1082187c2cb81e10c9e25cc066814707ca0e1a3ddc27309320d04393c8b70a5d1bbe098815c817b0c2c034830d01791b5e08780008d93292c26e43db88c60f6a05ec369067602f2358c2250bf11aae03488d504111a7e4d284608d1304742c240578356069c02b80970ced177e0a581e087ab073c1ea444d8dda0a4e16a82d7059a0a4a187c30b00d60c3c27e845713fe10a40ae43db86160c3c27e895285bf233c42588c8858f074c05681de8527026c387424b81361bb20f9c3d7078e004a0f1c55107a614fa0e2c38506f60a82040c46912e9018e00388a903021aac53e80a3035a078c16f81b508520f6c542844d038a018c39287270d3e1cd43978721034a06a409b848b05260bcc0a181f304ee1b6c0378081044a177c0f0882903b602cc2758731132e24f4395406383c606d40e2824b150e0bcc00388a903021aac53e80a30526122c1ed8a85089a10a40d681a5026e09dc0a1808103ee018c3cd875d0dc6176c3ca8469132e0b1c160879d0f3e0a54197893b10d2209a031c1c503ee060435581a5036a10a41ed8a8503c6092c5438277010204dc0a182f3000e22a453e80a30526122c22686890ed21b7c03185db04361d8c2d082c70cfa1db2344c1b5150e0894031424b836a2a1445481810d5629f404387a0838b06d42268a8507b6026c0fd41b59152) (ReplayFast.packedGroup 6 0x13f4293876d0e661b143dc87e51242108414a886d0912133440180b3080e255c01d86290baa0baa266c3390ad60052244c3d71281101e059821d880e255a066c7b90fca09442f385eb108221c42cb85b9019a00fc01d89e30912139410e40cd819a059c05480b30286052c401880f116a1b0c3ea44898bd616e42f3887110821b143dc87e513c60bac45c81d10afa24cc1f285df10061b0c40787d514220df445e417f91de09420aec7330ea207ac3b6844b101e1ee43f284cd021e045c08886b502ba09342f385e90bd621042dc86b282bb13f43b687150ea21ccc36287b90fca14b4318854b097e132c2c085e1042e07f400083c707ae005429184af084e14f4244850b030605fc0ae46b58f721f9434a868d0baa16fc359c6c30faa22b440689f9070f05a40b689e3028e0e1a318c4e509c6148414e821705ce178430a858110821ad2266c44b101e1ee43f282510bd217ac2cb85b90d861f54456880d13f205a40a381450be10f9e35983e687e701c4408430589c6147428f8631126904c603189f080e301c408a877f060a086c112821f0042149c10389190122224c0f58a25063214fc3808131026a122c46380dd14da1424285876f08b208143b84305899a00840f5811b041a093c2f786430a8a17ac2cb85210bce21c42a58491060a17a441b823107e61f3c1f685af03ea1c82266c4cd0a4e046c12885ed0b4e178c36383ad1285042e398872b02161cda266c11b04a202c41f681f5020b07ac39040b1823617ac2cb80c90bde190c1f985451382179c43888f303ea149c1d68541091602a4182811b03d61d7c39084cd020a264c3b880b10ec6042c3b548f38bde190c08d83c88bc7046c2f58597019202bc2f7864307e615142f388710bd220dc2f1852707920eb42a0848b136a041245fc30513c60bac27288828eff01c43bf821b044a087c010889d8a4e246404881eb0e7a1684512489381ce07ac380477f80e2045429b877f05ae224a1f6c11b009a165c1f642d78a42046c12885e70bd621c42cb897b012615341ec80cf0192013402080a903ea1cac39b82d70e61224e01083ad0a4e1504245811b0642094426d85e70bd617bc26385970c860ffc1ec83df03d6033c026804103ea1cdc39087310e560df432e477f822a01c429b83af076a1dfc425c52110ba179c2f485eb10e220dc2cb83050922152c11887cf898627aa12dc707012e028412d477f875a008429385410916046c0f582510bce17ac43885971382032437380a9075e0ed408d89930efe2624057844b020a1f043da87a902170df4085477f860a046c3af873d0e021aa408284cd00c6025c05080b10f2609a2373c1f50c571bf438f8063012e18aa03bc5eb0bde165c3218077019d1b1e190891d04a117de08d82510bde190c1e4c4010a8a179c2f485eb10e220dc2cb83c88bc700ac014802d149d14de08d82510817179c2f485eb0bde21c441b85970c86100447984010a8a0f221e6c30512110f264e08349126a0b8412e87e885d7285c4f1407180e2087c10d878d0a4e1c6c2ad884a80e301c438d407b94921852038c1150ab61f14368807b0eae046c12885e70bd217ac2f788710b8a165c321854507e60bac1d6853f1252150c289878d09161fa4106807085d7046c2f7864307e615142f488370bce21c42008321126a1fa203dc07b079a0f22038c19f00e2033a14ec5210a3a147c10b85e30c1909261e3840a823b14dc533411590de254c0fa86db10de1bcc4a98249023a1b641d686970dca1bac4e380a105221bd408a86e903d61b7c22586f709fa10a4234896d1296115c291847d0a8104561d783b5063609cc3bf84cb098e130c4338609022a17dc23c83df009e0a7445f4291849205c421281eb0dbe112c37b84fd12ee24843a284b1053e266431686f109f60f7c197889d074e050c098820b124d092611286e6835f112c37b411d92a621bc08e81f50db504764a9886f0de61a5c37281af0dea047437481eb0dd61b9434b82490de20df427f86df08961bdc234896d016a13e4196845d0f9e0d0a08ec89309360472124c32f05d618641a141af90de1bcc0f586df08961bdc231892108420a54220826d004e0d24148861510ea187c36386f0823b23fc2f4863d0cc21a3408e824d035e0924491838892db1a5c37286eb052a0a7c37886c710c20baa4a9c86f0df1254610d821f0dc2149c48c853d0a7e29dc1cf85690c59253e25b8674928312c42a0493d8d861e522b3c0ad0acd24a6293853e8fd3152c3f4854c88bf117c06648c38076033a266c4cd1055171e1e385c687e70ed418b8400820b248c08283f309b51fa61f089228b230f5c25b854089d7149c3f6444989c6147425144458a3e0f742a642498a3e0f74124854c850f11b4222843f050e277a183c4c70ca621c422441db8ee21dac51b8762816f0edc4af86850c8606bc3408619044a19ec438868710722104455811d016e13ac49d40b783b602dc0ee41af87c21fa205bc3050686138c05b854b0b2206bc2c04305860e0c142a7444b844a112c46143fb87be0fea41fc83f0a99249e2c6802081bf081c06f820a90b3210442c89510bbd237e46f836a919b226c14f88cc8f1f1afc4db878e9243118c21084fd0ad6252a488c2870889227623484fd003a117425f8295113a153a484c923125e152a45fc2510bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f043f58515119e0b7c2f385e9093e128442085d710921d5429983b302fe01f603e802082ff04c438c413d8896131c069873d0e0205fc107813c82ff1c043d5813d804206d44fe41398e7620742258774826306d45074041822e01044a240d38426092a05bc21302b902c61098a0c815704fc24e82048033089445b40158032204400c801503ea1cca038c1170af9005600c8811003201c4058813f101a04e409e81eb0eda02ac0b180b71026112c40784fd12ee118c21084ab0962005406980210a42045647b85e70217210443883d51346152a069c52510da231c1d384591232082c0df86ee816f02ac43780190de61ee436287e504261afc16f85e70bd2122c24b84a9108221c44248977129a257c40783910bbe159c30640b1816e006405888130ea20cfc0f5876d015621bc3798021039e1c544f8844b101e015c533810f04a2179c2f588410b2e22641ea864f120202a40a18803116a1f5205bc01901621d4405b81ad13e102de00c8714816300644f8886f00321bcc05587150a2a1d440f5876d0f721b143f280630042083c0e780d3021501c6123833f003202ac03888130a2a02c4010820f022a02dc3c7407d839e01f208ac019022a27c2069c67b01a621040a283d4822b0064123833f00e2204c0588021041e21bc37980ab0a2a1ee436287e5025207ac3b681cf01a6042e4af853107720ecc08585e71082175c03ec07d1131042e107824c81a7073c10785150cf61a1c42085d710e220e444c822b045a22ec100894d0a9627d404580cf88f60e5402840b1848e0064055833f00e2204c28a80b10d7e084c05bc5e9109201aa058c0190e2a04c43a840ab803208943b681eb102101de055817e8033034c08a8077016202dc08d86d10f8a1fbc39c871b07ea04a40f4877310ba179c2f5810b10e2165c1d783b50192033c05680190ac218240b2c51d0c15042e08d840a816f045403b80b10da20fb42fb83af076a02dc42e85e710e21f143c685210fd102de08a80770162091c05b881f0bee0eb427540b190de1be403bc29100ee008408a82d70a6d01de148811503d607d405887210e5602dc39d811b0a4e05fc12880a90bd6178c2cb80770642033c1d680410a82042c24584c709b502c614880b10042148408d81eb022a034c224885d0bce17ac420859707aa0594067444987da1a9c3af885d0bce23cc43883af076a1fa2058c449052204541f680b10bc62172058c291022a0fb422480b110b9112605b8291022a07ac3ba811b0f921b5435a85450fe60fb42fb83b5098a2172148c86f03d61b7c0fa86db016e045406986d90522008437d844b0dee0cfc4e384290892094447b810f0dba299c02bc0ed078e015c39381830351112629081cf0c72112c37b84fd0dca1a5c2f385eb108221c42ff889907aa267c248854b0a9a02a40a181650de212fc26183dd116a118430b8a090dd10a4643781eb0dbe07d436d80b70df61b6422586f701a60cfc4e380a1035a1b7409f86f512ee12ac02b829087e7221451942d785ae0ebc1da884a822b087c3c680d3016e086c08a881f1232149c123871b01ce1fb213dc64313790456112821f004207d40f587750e421c0410d891901ba039c44e8a6d027e1812012c025008d02de28a80b707e60454426827b0a8d045605b83f3022a084c22443f3876e14540fa81eb07e6213413d820f0f0e00821f9c2250eb6045410983c98e7a1c0404b8063144904561db8630816f21bc37c852d016d034e123833f00e2045406981f503d629bc35940d3848e0cfc3378247067e04541e48071044a0edc0fa81eb0e420fcc31d86470c7a15c441b88490432013411283b70a2a14bc3b2875f0d4e08a4113821f0afa167c069836f13de123a1f9c22503d6046c1db878108020f7c3b58225048e0c6c1f985590ec6170430243c9848e0cfc1e4866e8f0f18ac2fbc3ed0bed0f2635a83b70791096e031825a8eff1c5c363c063123d1ace08a807103d619bc39d87750e56202c359899308961f744c7881c8793046c36383c904a11cae1ef8a5312e61c8e43188b88d6b191c41c885c8d6701c42ac44c58bce17ac262859711851316438884113c622fc27281d303a2152c2b084c48cdf01c408a80b783d621bc36f86fb0db202dc109820f0dba01ee03d802082bb05743ab463192be1a1c41c89fa8c2307a43b9458180c615ae04b866e8a8f083c203415d82ba1c6a08ac86f00e2045437c84490236207c1db821310fa257a23ac62b0e45112610f84078e361d5c0ae878c87e70edc28a84990a5e251c34285470c861e0208ac86f00e2045437c427b8a2a084c4264167841e1e320aec06307e9045608d86d10f8a207c42e8515076e179c2f485750d8e21c442483dd13de1fa203dc063138d01c61f98071019a07d403d40cd844a07ac3b6407b80e20fcc08a886f02ba07ac3b687330e2a1b143dc87e50a5a03340878117022201ec3c380010a42083447b81cf075a0f1c1eb85e70bd2005442085d710e220dc23a822b132208042a683490b0a0e5413d860c80f71ccc3b68715019a045c088852d0896203c2038147099601ec34a85d50b7e0784062816680f7152c2a784e500f61122203c76d0e661b143dc87e50aca15f4203880d093a133436189db02d223e417583330b9a174441b85a705ce1842266c5b50b6e21044fc82ea880f) (ReplayFast.packedGroup 6 0xcfc510824b004214840d683d30002150c087848b04a2245416785e702820c7c420857b132106b63b0825304ba14fc0d6853c84bb148c292870e84a70f3c25b85428497010c51082730a4e14fc29e83ad09162454167814102760c7c2ed8349028e187430d85711076032c12e893283ff09cc1128043049a28842f485eb13f217fc15a82b104be0a4412541c5838a15440f581ff04a6008410687010e7a0f4c0f183610a86149425b899484a704f4380421784361d6c2938919040e14fc29e8a77073e120c4ca41ff8086030c2a8852d067e1c041e9892903c600042a185230a4a043c4ca8253096e04fc39e41c583d61dba0e0c1c5110d06b625781c0805700540048551067e07ac01581ad03fb07dc0d741d58a7a14fc53b84ab03830f0438741af835e1b7a0d6c1c106f6221a015c1eb001207dc015413d87a624a2015c0150aa21a5c37286eb0dd21b7c37a8951027a1b84015820d0db21b741e9874b03c504f629381e30db104c643288988117175405485de810f1c640988754803304444f040098116006409e801507e20cfc0d681eb0eea075440c80090bce21044388087004214840e789e50a96153432781c1097e0f641bf88d8801320640618251021e1c74043878f00021d641e183d1001212b44bb40878e3a206421084630e7613f44bb844105ee009c04b82cb0e061d1404384fb10ea12f416d833c83ab006400a813d0e76022c0d681eb0eea0fc40ea82510bce17ac0ff884110e2165c0108521039e153432783d906fe202c32e832a83ab006439d82e1011606b40f5877501861fcc3e486d5067e043c088811703fa17342e885d30b9e20dc325856f0d1e276c10b813b04ce0084000852104620eb42be855d066607542188346842f276c2cd8117022205b40b480c5028e03544e5857d066608642bf8393020d07f63f987c90daa07f4010822b132215f426689da83fb1fcc3e486d503fa099c19185b50b6e21c432583870936127414e82170a960b242f04387886e10ec274827d13c50c8e4ed838684cf1c7409f826685c3006409e873b011606b40f5877509fa09342f585ff05c2206423184210646202c43a87dd0fc2010c14a898d05610c8e12685e70c3e2104059864f12ae26b444442e1849a17ac2dc85e710e2175c42087c90daa276c0ff80210a42073c11683d5113208042a68145015a1f320ffc71d03fe127413342cb8ad61c72148c24d0bd616e44ed85ff0bce21040218273056a135418f888913c507fe38e81ff04cf16043ac424b8bd2192c2f3884104e60c7c21a84e913c507fe27e813f03fe24544c341ff8bda169c2f585b90bd2192c09f812d093a12fc21e41ad844a216a045c01901161bea07dc97710ae1162045c0190fe100ae0e78521049a179c2f485ed1082175c438864b0b4e06741ea822b113207fc100854b0a9a05140cc8395011600ac24d849d059500ae48984df02820c7c18a877a803304f400c802b042606b2015c02b01f607ac390810585220b7a07dc5150d16238a03ec1ff025e0542015c2250209006628a817f003204f4223824b00fa084c107802103d600ac148846309fa10842178515002a0fc415484bf0986132c22b8459028603ec1288111022e096c4f7852f07661d245008087012e0284133425b8d0e1a0434185bf0c32169c0b581bf09bd03ee28a82a90996130c2f385e90bd617b44208871109216e42d3894d13de14bc0b584df076600a401f804300220c8c07d861303c21d7c303405f855209442658111022e017c44883b30a5d00ae0168499005500b638b86c70ea500ae28a82a90986132c1d7805f13de14bc1d982e104a2044408b8a0104b622440158029005a076435342e18bce17a4420864b04ba01dc45586a680ef17b42d384df0bd2192c4e785cb0bd616e428a82a90996017c29783b313de130c00a83f100ee183430386090b66184c17089d90645017e00a83f10d0e1a0434188390b7e186432685a704a2273c26f8111022e06fc0b5802d00be16c40a9826385ae097612e826308690ebe39e87430d460b5c4f7852f0766182430682e104a2044408b858485c3179c2f488410c96172c4e78561015a074c0ee42d78cf61a1c42088390b7e09444ed8111022e0bac2be40778a2a0aa426584c3008609cc48a82cf02760c5418f82d70a5e0ecc304887f0ac2044403b42d78cf61a1c3408871107217fc4a682510562258c08887ae80fb145412685e70bd221042eb8849016227bc4648533091612641d989770f7a1d4c0f5876f0efe01f2125c019027a087c11280210496084c0f583c88497089427e8447002a0fc410281eb0ede118c1258291891625da125c225002a0fc422382050ede10841148227049507160e287e08497145429886810c321a1c2df888f112e12fc0df892d08b1081624c85150a621a1c41c89f50d02193430c85bf0452089c11289cf112e06fc0b5802d106906fe01482e1002101ee0fb86da803304f400c81f7037e084c10786dd00f61b620dfc24d0bd22124464848b093225dc37a4019844a07ac00c86de827b04f439d881d0896216a0dac04302d504f609e87370a2a07ac390822500b61a543468839109202c446781ad841e18ac010417d835606a40be81cc802300fc021801082ff162443989be827b07ac09e87710e3205fc109820f0eaa04c4010417f844a)) (q (ReplayFast.packedGroup 6 0x231c07a80450fb6056405d881682b304fc48a40458a0a1b4c193829f06f2288c20688d108c206fc27c842904d60bb444d8283008a0afa07ac15907e9025602f85270172141400486d3002a063c061833f012a08fc11e806d0e360f4c355854102ba231c07a84210ef221b42e383a107ea01fc206815905720e2a07ac1950a4e15042458505067e205c09f89150fb60fd404b842902b206fc43684bb05a20cf204ac18f0012017c05c80c3012902e600f80150012063c02f852d01860cfc40d80b90f1a024c34a88390e3609441e9810f14cd02ee3bc83e9049102e602f85270012206c26387ef0f8a007c00a83f10e360f4c2a0848b14ba029e26b8661106e00a200fc21f0f1a007c10d80150012063c02f80b901231414061833f01761084048886d06760ce405387790ecd02ee29382070a0a205c38d83d30f0a15042458569118e0bb42c88757148a04fc48a87db053e118421483f48173007c02f821b031e030c00480958e36246404a863f07e9007e10f878d0436005400480f500be086c00f80090a4e058c283815f017202ec48c881b102e02ac3ab85a112ca10b4333886d014223a200fc21b002a002400f80f580be1c6c048c52707a61e14244817105d9007e07a8163054a0024238881b00be086c00a80090a4e246440b87db01561d5c2d083db0122199c013801f0582102416140f58436058c02f8527040e0ff40c780c3123202540f284f100120cfc153847301ea075e3cc872881eb002440d818f00860024404881711d60a5c13984ce81e303c407a84e503b901f60e7852100fa0f520eac8711082132c0a388d481ef21c442080f901ee22e40ee41c58662160a0e0c4670d1106fe21381be80230c0400841bf85b60d12014c515060900460148010837308d431c4153845e1632097c5030bc900be0178302822f0f1c53a40d3884a23ea067c2f9115101de0dc86ee80bf002440f818f00ee02c402f816300121b443f780d30f1a083c0f48773039e16bc088811702a621042eb80cf07aa04bc45d41538bce233a067c1cf0a2a21042eb88711132080445d894d0a9608c405680ce81a701dc058800902b902de02d8419044102c610988e1016101de02f82250012184202fc009103e002439c818f01a6017c28a80c3001200541f8824710361c6c2108077016e179c2f485eb0bda21c442485ff0b4e152c0588407041e23241fa848b09aa27b422181fb0fb609b4282815911d902de35f8547049901de28a87ef0da2087c11282270452101c10980b10d0e20e44fa89a70b5a1a0430c86870b7e1284514825b037e04ac0a9405f8a2a002400a83f10f8a1b443f78817150602dc03b805e816f1fbc10f8205016e1e320d7c0870f15063e00486f900121f9a069c009103e131c00480d3080e054610787aa826304c4049407b886a280c20e88290c0e16ac0a84071822201c2015c61509d215ca004c1f50011008640e82df0ee1002603d802b0012005419f855103ee1b6c0c78021043e06bc1c2858f0b8207ac39b87310e42024c0e78a18835f15440c7802103fe07043d58736831f149c4f4853d14ee0f04255855280f700ac00a80090aa2063c010807b041a1bf438f83d303c6094c1b089e680f7005400485510056063c010807b067e07ac39080c30a5a1bf42d783d30dad063e293813d031e14f429f8a770782037a03dc02b00f5063e29387e304a612bc29f83c10aa500ae00a80090aa200ac1c2858f031e2414483846d09e2140444f81af03aa078c3b041af8aa214fc29e8a77078212ac4ca8013061605844928636831f002400a855100560e142c781af01860cfc0e280210a42087c0eb820d035a0f4c0f185430a4614942458a5d0eaa094c0c78727061618da0ebc0150aa20e142c781fd03ae07ac10f85210f56093436687c10ee2179c2f585ed039e21042eb85b90b4e18e445d820107aa22644ed819d025e23d20fec7ab1029075e00a83f1027e087c29087ab093a23dc0bf86cd0552179c2f485eb0bda132c2eb88710b8a192c2dc85a70a9a067c4ce816d09be0b94274801101f208020e2c5510a4e04f429f853d14ee0f0406f84af038906be00480150aa200ac1c2858f035e241428081fc835f002400a802b04be15440eb81af0359075e0108551070a163c0eb81af870a15440f184ef0136144423481eb035d097e2a88527027a14fc29e8a770782037c25781f70c59037e25d84830416024406f402b802a0024015825d867e092e12581ff8aa207fc0ea80210ec208341e981e302e2150c29284b10c4d092e2a881c103aa00840eb83d303c605c42a1852509620c2c0b080130f5618da0ffc4b304a6222c29d84430a46149441741d58a4e04f40ea41d78f561c620e2c30b02c2029a015c015001215440e2802b03ae0084106870b0e8e0f4c0f18253031e150c1b085250e4e0c2c307402b8fae1adc3d4802b002a00242a883f103d61d8c11288cf0bce17ac42085d710e216e44ed81d7004214840e7822d07aa22642a6864f0402051405683950c65075e09e870a838b00ac0048015038a0054004855103ae07fc1258021041a1c5c3a983d303c6094c1b08525077d092e09e871683ff089400a8551119e1c5c2f383d31252078c4208871004213dc28988990a9a02a405983d911ba20120ebc1ff04e608940eb80430186005400485510a5a) (q (ReplayFast.packedGroup 6 0x24e433b84fb084a099207dc559110d02e60108147012200641bb80b901f61e32097c20f043e04c442785f90bce0f7c420876b13ee201a07dc0ff041e087c05d811b109e179c2f588710b2e267c48087d281730ddc15081eb01f6030c097835b03d6145405c8377014d04c63ea88030eda031c407412f86ee02fc15082250452089c39087630ebe1a9c3b5876d0086046c069877101f713f4231842108ae25dc1a5844108fa13ec295828881a70f7c14b8131025e1964189831d098103161c080c480fb0cdc4688699051500860fa814701220064010878d03d603fc107821f00fa09342f585ed0b72169c03481050ec501a6210846309fa010c034407d841e087c1c082a302a21dc40e788cf0bce210444c864f015201f43c9887880d305ac0a180fa8043051c048801903d60084109810300d2021c225862a80f7028c37f4021804201a61c084fd08c61084220834d069e01ec27d40218a2a008439b8721098e08942a582930d29008628a802100d21f643aa87710086233c05280990bd618dc2dc8181084a0dd2034c44b0e121cf410d80a5013219942d080d30a5214ac4ca4021894201a401041478122057c3c6820f03ea07ac004872f028e1da20afc1f503d605340adc0090e5d05360048769028e084c049c0930e99051e49281050ff903d62f3824e817f14542c487e50d26046c13d407190e22104290883f1131010602181d9028e093450f80410bce17ac03888410b72276c1754091817e0244067c0a30e3902fe06780bf0121033e07a820f0f1a033c10986e6819f03d4107878d0426024400c81eb019e05320acc6771189053e4c1891710b9033e19b83770a2a040c05182250d361c1c37f870d09320aa426582d70a5e0eb449c86770132033c147862f05ee06040d4414d8a2a053405380b981461c043858715008602e20a6c2a104260e0405381030166211c02180c7010e13f405182250a2a1a6c383870d09320aa40ec84bf0996050c16b84610a5e13e421483ad0cee02643174131866a0ec4311412f87fe162c15941098e661cc439083df0d6103fe05186fc81eb02440f5830d0205031627f882c8177028c38a40a781461c4a048c1f50032024405340b9844a02cc35640b78426129446b40a780121f4440087fb0e5e029c3fc831b09321edc361409183ea00640488009014f20043fd872f027e12643a681eb0ed2027e472878301271c44031867281230fc400487df0f621f4440087fb0e5e145424c86c30b6a16dc438864b109215dc157852f04e20eec1c881eb129a08943b4407d900e04143b5407b89ee14a4295805f85120d42017c41914c2239a015c1430039007e24e813f0bd217ac2f6864b0b72169c21d816d0556137a00cc019013e007a014c92512561dba00fc18f0fea00660c788b0802f121c09a842c802b063c02f80910012007c39c8773002a00a400b871b00561e341e98503044a006434a869310721754300882104a222641ea81c1018a02a40a18817005e12bc25b82ed07d20ce409783710fb60a544b5402f8a8200bc291852507ea06dc35d4019831e030c02f80910012007c39c8773002a00a400b871b00561e3429083d30a06111c1a983f1044a1fbc3e286d10462152c2a684bf07b200643ab81c107b6205c017848b0a6a12bc25b82ed071e0ce41d5886b11660dc43ed829504e601f42f385e90bd6210432585ff00f60c54156407d8b52094408883e6805f1504291852507ea00bc4e640198f1a08943f786d1032a083441085af0bce006442085d70b5a01f2015c71b07a61b4c293815d0a820654463802b0246038c07f402b87a6149c2a0802b0a060fd4214815510da1184518836306ba12ec179840c80b7197446683d909f2275c2a7402b8a061084233886d0d4210fa00bc05f003e0244004871b0ee600541e9881b07e208940c787390fde1f14368852d00561e340e7852101261a5434688390baa20dc2d48821113208b41ea8097029a053c499857d002e17cc333805b102e106413e8587016e0d24198849b0779016e0b884b3022e0424017c16f0d7500ae02f809100121dcc00a871b07a6206c26383f1044a149c2a0848b0386122c3f787c500b6131c0534029812200243b9801507e208940c7801f0e721f14368805f101202cc05c84470e360f4c014878d039e226451385cd0ba621042e783e307ca20dc32586030bce1a3c4ab85a9104208c40e083cd005e205c24d89a0805314b429385410916231c38d880901660cbc3f787c507ea0554015846b08b60a541ac862110c220dc347802914e21532015c8090fb60a8422d8467102e24fc015890a817302440048773031e2024059881b017204c43c640b980be02440048773002a063c112881b098e025438d83d30a4e1504245861507e21fbc3e2802914b902564208871146a193a048c009003e07a439c401f803e063c0b180c3048e00240fd404582f604da00fc01f002a00240c7805f0a5a030c19f86d301721414022878d0a42024438d83d314ce043c355825102b6179c2f588710b2e15342a583d9097e025448087da812b0a7c1bc869e81231e34290801507e2063c02f852d01860cfc404832f0e360f4c533810f04a2179c2f488710a9a152c26188370945011605c80090da6005402f818f067e149c04a8091047e08f4036871b07a61aac2a0815d0916) (ReplayFast.packedGroup 6 0x1d6c33e8217040e142400b886c801307ac014801f005a0df400c815b0012023c3fc876908d2089442e85e7108221c402d402d803200a40c781eb00121fdc01a87688053004400f83850aa2163c014815b03d6023a014c3850796190427b85230a4a19dc1a8827f05b9004605c8029003e004412381eb005a020c034820f04261e34315801f0032030c188829f052a0cdc1be84ff01461c5c380871900fa29ac2ec83d90cb6022c1b540838ab21702034c01f00220064061837d005207ac0168311053e0cdc27f808300d21bf2041c0a3005901a600c899b0e021c64112806880fb007c00c821b044a1d6c3b680b70cfa168427d8207030a10b2016c02d041e1e341098009012500a600f80110032030c014820f04261e3403e80a30dfa07ac081844b010e0a7c062407d80520054107878d0e5e07ac3b4814d013d00a600f80110032030c0168029053e07ac0624029803e0044016807d03d600a203ec4ff08da17040f98403112a0db2034c85901e900b6004801f00221cbc01687fd03d61da443a809e805b24944d94011803202c400881eb005a204c4058775006b0f7c034402d803214540538103044a02cc04880ba8023007c058807d11a6020c008873b041e084c23a4011810601f40f580b1019e006400f83f10a2a083c109878d020600b40538225093205fc05982a9097e132c008852f0cf61a04420864d1156098a008c469006a0e0c1d680bd003a050c0f081d90ba221042d385e709be09441718111002102f627c842902b1020e03e81eb016203fc00c80830fe61f2436a880b10321dd411288cf014b179c2f585ed108221c404a81d50b72169c32784c313b6074445c81d30ac20f8c1f285650c12126c05e4083803e13f400c8103044a0c3446786cb100a179c0598841012a078425f8143003a13d421487ac80fb0064061801f03d602c41c182a5017e01f4018c46d050a0b0c15e8083014a00c205fc1390a2a006410782130f1a040c0d780a7044a02cc111862a80fb04e4014c0290e6a072439b402980fa00a43b8830d102902c605f81eb00121da4397844b0ffa027c082814d02cd027e00482250ff602c424c809f0e99034e263812c811f002404740b78a2a02dc37f407d844a18143ba81c90ee101a611280b300830b54327872310f5007e020801f0229017e09f891a8083034c00fc1f5003d0086241820a803f051c02084ff003e008406f8019025e030c051805f00fa1e3429081eb06220a8c2318421113e04243b0884f0bce17ac2f6810b0b72169c034876280fb0cdc27f807d10da0c4421082a280bf0ddc2a883cb00be14fa06fc0190042007c125812f01be00243fc831b029e046c1668295098e1f843fe408f8ffa112c3b4401f828e0064097801f011e028c0db870a811f037c02180150ff61af43d887f910ba046c18d86450bda246c23c82cd04e210cc2d383e107ba232c491401f808204bc0108019011e1e341bd855103d6007c19b877d07960d4417b8542803f00242a883f101be1da43fd86bd0f62007c10687110e5a1d340f1836104a6275200fc1cf0a4206e402188cf0bce17ac2f6801f1082175c2dc85a7113222ec10089db0256067447a40df802a1f42047c551027a149c320853f14ee14f400483c10cf212bc06f4041825e008400c8041011e1e340988147801203fc397405f89ee148c292805e826304c40a38847026206dc0a3c15102dd04c612e82a1026207ac0518921035a1d8c22587d882630a843f081ff0f561ff2047c08f00121cbc29382a10c82248453c408f8a4e023c09887d30faa0f7c0f583090ec504c604782a103d62484098815f03b5023e2a8864104ba14fc53b853d078212ac33c4041825e008400c808f0f1a051c4238041037e1cc439983df133e046c1f941bf8082051c0dbc0a30086266c22a4041828e028c04780410df906b63898701018e1c62020c1eb0086154451087130e2e1a6c38381ad0e0202cc020414782de051c0a8418f80121fe20a8c00902a21fda0b7c0090fa1051e2a883f1011e14b406180090e5e1fec388872d03c6299c2a185230a4a043c33c8251096e007c3a6408f8a4e023c32081eb028e05bc3e987d503030f7c184416f8a4e023c32081eb028e05bc3998803008602cc33f81718146266a0b7c11b14ae1cc405983df05aa21ec2b68a3282bf29e4098844b0236209423c41478ec61dac0a3876c811f00243fb87d1011e05463fc814782360f7c23c408f8a4e078c388407d866e0ddc27f852710da1084151808f079601f2097c0190042087c3c681f5018604bc112821b03d624640a386a910d6154428688c100121a7419b8768828f08940f58216825f0a842938225043607ac10b82070aa214242858077019a076c22e845b090e06f208ac0150ffd008601080fb802a1ffc069c0a30e3502fe00488008043008405cc009019e2002010c1f5004102461ef86b8804300840a380910032030c12380b9017e1e340f580d3062203ec1514109843e1db408a875081a7083c123810901f604ba05fc0c303d602fc19b84ff06220a8c231842109f614a42958289088102fe0f5824701f6030c05f835b0262145405383df11421a5434985d50c0621ec0ed40bf817e089411482270e421d8c3af86a70ed61db43b880430236034a047c501066e00cc1518879148e25f404783990a56)))) (q (q (ReplayFast.packedGroup 6 0x28432b81e503c60ce416880630eee026c04f87a5041a07ac0dd80ef0eba02ec02a8971033e0ca2022c2d1039a1c9404b80a10cae018c3bb809b06a60cbc0228425022e083c3d3851b006e078c049809f041a084c0778055034204dc3d281eb0eba0304120810d00da25c40a8409f8eee1e940f5813112e21d72049c0e90242048c036817b04ed01163d280970142195c03187770f42024c3d3851b065e0d4c16d82d10e4a026c37181eb0eba03040e780b30972027c1038131028e080410680ef00aa0904109810d00da0544022421387421132106c3a7075213ea100c0e9035608040d44093812e028432b80630eee026c371805700be1e940f58093036d073639280970142195c04d86e3067e122c106879d065e07341688207041e1e8424c8a730f4d083e32b833f041e2772103c3c701da078c1ce839b0f4e06a449d81350f4a185402584fa839b122c04b80a10cae0cfc10a82070f4e12643d089dd042607340d982f5002508562128147002e10ac2dd8012841b122c04b80a10cae026c10387a709321e844ee820d05ea083e023818d0f4908364ee8425041a07341688339008e13ec0c6850703f5073621280630426019c0d980e1039908364ee88af041e0834109c9690d750836212806300ce08340d981cd802616642dd820101dd06ce2af8183036606a402a81cc841f13bc27b82d10746011c15b82bb06cd08361d480e0840f1c9404b80a10cae018c04d805700be15042918525019e274c35d85bb0403019c0428200840b00540fa87a4840305ec03641ff802a1d02079c7ef003a07c43cb40c58a360312043c521010d03c607980f083fb0fc41c6412787e2049a05dc40d017507ce20880ba83d3105405d4121824202ea0f2c3e90175078e1e180ba83bb0f0405d41db86f202ea0eac327017507461f580ba83930f4405d41c5879e02ea0e1c3250175048e09180ba83830f4c05d41bf8aae02ea0ddc37b0175049609280ba836f154405d41b18aaa02ea0d7c133029204520d6c3850175067e09981490169067647c816b007e15920c8c4bf0235063e28a84a114b902ee05d81f1102102ee3cf801501761fe20bfc17f0411020e18f87ae800b00140414071800a01c20c6c005050d061600282688303001416c417f800a08ea036c00500d905f607c813d0881023e068821b1231002e1db82730932002c27184e7011d005e2238016819b163c0664171888e18d2040c081019905be45980cc82cf25d4066415f929603320adc9ed019905664bb80cc82af10f4066415592c203320a8c1570199053e22980cc829b05540664149853e03320a3c429019904f623180cc8273114406641338a060332098c4fd019904be23580cc825711a4066411d88ca033208dc4610199045622e80cc8223115c066410b888e134a07cc4210199003622382a2801709cc1db87bb0caa0d02002c00d0016001408580f8820b0054082410b83e21b4a084c11908bd0416339862e81f3195c0068005001618bc00680150ce501ae28d806a819b1c6407c80cc820714641d8852e81ff08d40ea40fb8a422202035c21100d503e60f8881a81eb02cc20240df89322432067c52d023903363d1801501461ff2062c20110aa14c205fc6ed13b902f61d288308173129c0cf82e90875019630f887100c902de2648149089d01c61178070816312d42568674813f10640a5809e814f12bc4a740a586be0a8204fc4ed0baa077a04cc26d142902561ef832f12e61cfc310409394361d72048c5dd0429023e2ce852e8117145c249852e810f08cc10080f90a99020e11d856880fb208c37140698316081a02fc5430a7e1494393405b89ea108c0c8818d03760822025c4fd0a0213fc3d1875d0f3a02cc020c6531082131c0a58852806b1e843a0813f0e4900ce17d84bc80630fc42ad400f8266003c4b7402d827e05a2015c66d0ead00a609a84fa804b14641d981c4804314a4010401f85f2009200ec00901f5006645789110ccd004605983df008100260fa800901fe007c00e8009070613fc19b8033002200642e081f30a7202641434019803200a4004801f07060074051899b03d6030c188829f00b60a5419b84ff005a00ac42e878d0bce14844208871060e15343b883d911bd00ae123885d0bce17ac2f685ef108221c418385b90b4e1f043668771102a276c0ea88bf00de00fc1cb88cb00be012c245817d0ea9007600f8009005200640f580350062111c00e802b00d2234c0c0885d0bda169c2f585b90bce075443888410bde201436087b50236091c4ed88bf00de00fc1cb88cb00be012c245874f035206ac0d881cc80d3006408d801f054e1dac3b2875f07be21742f385ef0c3e21c432183550a9e228417f829b0986147c51e402b8032007c00481eb005200d4018801d10061db4015817104a100ae05987e50f721b142f380a51082025440681e1097e1084015401d801200a4008801f0032086c11280cd0eb619f4354820700ee01a41e28427090a0072034c383017a0c64463801c806b1ccc39880350e4100c600480a30032030c00f8009054a00c40f58029133601f40348083089621743f588070f821b34052881481071dac3b883df105501f640186c50f721f94066880d0eda02941284031870600c2034c2250e01016e407844b0ed900b60148011003e006410d8225019a) (q (ReplayFast.packedGroup 6 0x2740968625097e03ba020c75d0cbe19a430f85bf013a24f201cc0a1114d00360f58039098e01f400680010f221abc3ae80650f3a03040fa8725009e25c442287a70eee04143d08001008202840c68185096212ac07983390ce901061b980db00b6082a01cc82301c601f400087910d5e00e40db87a701aa25fa01cc001098e00340d6807d03d61d740a588450f4211b4481828d009616d432f816b0072294426c82c4801b07d439281eb0f2a01f4263800d0eba052c06381b50f3a16d42dc865310e20104331885f01520e2427081bb06d20f64352409d852a052404e879c81df04c42b7883b0d8626c40ab407381de01ca0cec1c900e5039e0738072826b0f5c03940dd81ba01ca06cc0d900e5036e06d807280eb26bc03a405b826a016a07bc23701ed027e07c809e82bb00040ae41958a460652071c1f501c506562558826817f0fe405f84dd08ee137a0a6c0010ffd028e1238073029a028c3fd419192ce199a066c1bf0199063e108878c8307078c039417b878e01ca05bc4f309f2148405b41738836125421b4171838201ca0b0c01d0f49057e0fb80e2814302840394097812e01ca071c1eb03e2038a027c515094204340b984c70cf61a0c32985a7009e1372092c4a112a9041e083809a812304940394081814601ca029c13f005a04b421b8143097e014a039c71b003a1f0a004c091010100060f88009003a0004039415984fa243a004c1f1001220f20a6c0150f4101ee291807a810709cc04140ed832a03b203dca5b00f500ce0ca803280b7065402d4035832a00d2097c1a100f5049e0e3807a824706a403d4121835601ea08fc1cb00f503f641b864b0686139c4ce400180021c1205bc84110e20f542a581430321027e08e88f0809f131c18d8321062e0f7c1f0809f083e013c51f80b681e321c442083e1046e281c07b80f101f9045e19780b30f7e193a087c0b30f9504260ee81c505d9030627f801d0f3901960088235046e02cc1ef84c712e6019443085930c761a3c4dd8109018228aa074c131027a03a2086c3b70a5d040e11b808101620a62041c04312d6020c15a40d5898e052c250818f09ae08d411b865f0cd221042df82c701a9022e1db88370c96212410c81030115041e200839107fd0416293800b0f1101a629480688203044c11b80af01ee0f8407e40f3884a13ea076c0f9097a110a075c00b0a7d032e09780ca81d303e4088815f08fa056203dc75703e207fc03d874c819b06b4066401b8422103c33d86870d021724326801a81bf21a41ab40cb828e05340d740c981f210fa03ac0c900ea032a045c08b139e14bc2708435087209e406740b98c9620dc06f408780162902039c01d0f35014e20b811a803721c42eb82110a2a127409f8a29145a08e405c843b09d201cc118801b010e014a072c0f902b60fdc22140e383f6002439240e18a4e091203ac07501090356079819c819f03cc41940c181e624ba05fc0f310cd02ee0798882816303cc06a40a781e60982029c0f300a5027e0798850813703cc246409381e60bc2042c0f3023d020607989d080cf03cc083406381e6158a02fc0f30c0d0166079860c80af03cc2c2405581e615f2028c0f31291011607985f0806303cc4c8402f81e60142014c0f31265005e4da832f05ce258a005c01d0a4a148c27a800b03da1e9433a846f11f9002e009800b0a4a149c27a801703e207bc3bc84130e72110c17a854304b2033a00bc5270f1a007429285230f4a19d4392875d096225c40ac4013803a079c014400b8a4a148c27a8289088612c4185801302c2041433a81f10ef100060ff8015040a03cc39280970142195c031877702521e4404d86e30d5e0cfc0e68017001600043d3851b0f4a07ac3ae802f076e00dc4ac8a150a5e0ccc2e6859504da1a04116822b009a02fc326857d0f42172c2ae402f812e028432b809b0dc6018c39281cd00160cfc00087a7002e1e940f587770a3600c404f802f042a01140c181b3034d011603180130d760164022402f8e4a018c02b802f00260bf417980ef017a07cc28680ba805f02c43d080630eee0b4c0c1842b090211f409b84fb001e0cb40dd81a500aa00bc0a8808100da0ca40e880ba805f1d740e7822f005d015e0d1804580ce038407740318e4a0cfc07681c90cea060c21586c90352069409b87a1090211f40a181710bb604c43ca8081001d002e00b81cd012e028432b809b0dc600c4087872500c61ddc10080a701621e9c3d0851b076e00dc00587a50a5e0cb419787950cf61a143ce837d009628ea018c725012e028432b80630eee024c0a389710eba00a60f587a4802f073404b80a10cae026c022879d0672005c07580e3005207941d584f5012500a607180e901d60ce416d82d10dc6015c02f8525075604040938031010a13fc01481a480af043c03187770f4e146c1db87a509fe080450a852f097209b434284250882143c51d401781e601140e68725012e028432b80630eee04a43c8809b0dc61abc19f801700021e9c28d83b70f4a07ac3ae803706662854297895904da1a042e685950c9a08b4115804d0afa15742e582750f421e54212846d0881000603180570001005e39280970142195c031809b03c600043ce81e503c60ce416d82d1012e028432b80c109ea10940a38017075612e407240018a5a0002060c79d012e) (ReplayFast.packedGroup 6 0x37c446400384ea000a01ac03d0d9d004601a8773010200dc0b081ef0df200443ed81fd063601443c68a1b1012014c245801b09be0ce4038865e80a7002c2a08013026a016a028c1610016014400d817b01ba038429f40518fb602043ff816103de1be418c83ad026a0144404832f07f615b407a4051806e04cc4368671002500460b080350ee607bc37c8031003e202450d80110f1a086c48c80dd01b6006c00c403581021ffc01a8015802a1e9201ac1ed103e1dcc39c80510a2a02043ff83b7006a1f6c09284a110ed00d6018851501021ffc01b80350916026400b405181021ffc3e2803710de031c04a8809003e1f6c0fe80e30636010c28a83b700a20434029826d056a25742fd832d00e101461db867b0d021a1442086190c8622641ea87c71146014200fc035006e00c402b4007810200dc00982db05a2007c02381210246001c093819280030654000405583220002015c02b0001014e4988000808b027c000404181d6000201fc0ed000100f604380008017002c000403b81ca000201cc155000100de07c8000806b056c0004031823a000200cc019000100be0eb800080130024187401d8b32000200dc7790001005e22080008027110c000400d85020002004c42f0001000e01e82b08003020400080170299000600b8001003a00340f387730036030c00b833f003a0034004881f0da21f1402e815d0f1a000c1d68a6704b205da001c07d002600bc0a0813b00061a5434686930d22175441b86430b4e00c446583210232041a001c07d005e04ec0a08521039e06e41178013002e059422280351082175c44c8037015a000a01ac07d0276050400986150cbe086404d855d119602ea017c0130a4208bc05c81cf0372005c01a88410bae21c41ea889902ca11140a280ad0c2e00bc01f8119080205d40b640358026148411780b9039e06e403e85b50c2a1924137821902b20154058806707ba054a00dc017018d002600b8001003a1e940f38013076e145400485330ee6004c343867b10de1be4342864300ba0edc078807d0d02186410c86830b4e193442086d10f8a14b454180ff0b96232c4e780b1005200d2004c1e70ee6017443786f900261b443e2852d00fa2a0c04585cd0b2a004c28a810d0d02186402e801d002e01f450a827d0011004e00b8081029a21bc00b80010036004c3b9401b802e05743c6803b0f8a1be428a805d12e200e43ed801b101201042c986490cbe007403e803b0b9614b454189cf039e14540dc86d10f8a1be40228079006202142e7868f0cd500e60e78515037225c4117807d007217342fe822d0c9e020a00dc1cf045e006a01dc017003a00ec00640419082236c046403b8002207c0d8807b021205da01bc899045e0664020403583be07840e98102804f00740064017803a00340f880810ffe017403e80170fb604fc00e800d093a07bc48a86f880370cbc03e864f144e045c53185cd07c60a6c20d88370bea0b9c02f4017803a003403e8037002e07e405e80ab0199005e04087ff006a017401b82a700a6202400e800d03de1be40f3877301661f14368807d003604fc0558515093a26e409480270996130c01d867b0d0e1a0430f85bf0c3225cc1378016807727bc29783b300be01642fa85790b860a6c0bc8957043a18a401f803b0b92066a013c07d093a04b415480270cd1018e0ce818301ce29341764053806a01f402e80ab006e076c0a4807d015604cc00e800d03ce1dcc0f786d100361e344dc80b5028e13dc029811b026e28c40de405382c6050c03b895b018100de0298081006a145403e849d0ffe0434340864d00c61694273803680c701f424e80350a2a1ffc08686810c321ce40318a1d01962022031c6830b4e034c03e4035803a00340f8801d001a00d4048881f036205c4051853f1252104c0e182fd00c9017600e80cf0019015e0b380a7126e06ba01ac081003a00340f8803480a700740f8800c806b0074006881f0ffe033c43786f9006a079c06440358da21f1403e849d006a20241ef832f002203d40598235046e1884312819700ae169c197849d130a02fc07e403580fa02ac24e8149026600d42da86490cbe014a01ac07d0156052424e80ff006a1e34031805d0ca2193408086630125017607f807d027e12744ce89cf087605cc270827d04f20172031c87106de023c222405d90e201f4033806300ba02ea067c1ed017902de01687ae811b052401ac871108208bc07d8899016e00d2031c063019e168c06b808c81c705743c640cb819626e2027c097009d01960b88064819307c43b940c78002254a060c13f02d216d42db88410c9620a42d240bd82be1ce205cc11307c215d2053c47f08fa059a051c1710a8501360b8853e8013013449d80310012029a03ec07d102d02760bf80d900d901f605181f10f4101d60488065812e07cc05e807280b70d3c4c0404f81420602025c18f103d0106290820304861532006c00d0f4900e613980b8806b0f64054816e801b0034421402d808628144804027846a08dc2b88074801b07ac0fa8001004e1e8401a800d00fa1c94000849d122a1e540958131008200b40a38038805b04540888143097e00b43d9812c804f1d74006807d067e04f4064817d04da0bdc013804701d20a540a4879d0166255c5098620808301f4000849d122a1e543ae800d0082))) (q (ReplayFast.packedGroup 4 0x14543e286d1009612840358a29018a223c33d8315063e03dc2618871138900163b980030f1a08bc0e786f901021ffc002801f10120f8c5134005854e1dcc001878d045e073c37c881f0a2a02043ff87c5003e202432781170b9a173c14d88490d1e17d44f7816500bd000e02687390df200343ed8043001205843b9881f0a2a02043ff87c50da2004401b809102ba12840178097137202840248019002e000c17684d100660bcc00e807301a20364036806f0112095c0f981e907b20fbc0528039028605ac2da85b70b7a21c4424859b004a15240168890800704a402180810a5228c40348005028604e410d806f02d6003c15481d90b7a0d4c26580af005218043d78002802f02440218081006e00ec009801704da0b4c177819d059e01cc18f80d909a201b4044825703e607a41f780a506a600e40a1816b0b6a16f407f859b0c0202dc1584019830e054402a4017810200dc4c08012801b00c401b8019001a005a00cc16100120044048801f008a0bb42948189013a01840ea83ef003200842b480db0302018c12a81f2803300c404b80188013058437c804d0a560b6c16880810ffe1dcc00880910306057406e807302fe082c104802300fe01dc01f804704aa09b415381f3007a0022026c1ed02c1002e0d8800b009900f619780b307b2) (q (ReplayFast.packedGroup 3 0x25c43c6800700360c643678189021600040c5804e801307c443780030da21f140f3881f0df2033c06480d5000605744b8878c800f14ac06e82448007009c0f880810ffe00540f38002800b00d4020400380220584005886f0ee6000c00287db000e207c3c6822f039e012c2508009114a0e54062400782c2004400280070102000c01b802b0076004c090811f06ca00340ce805a801b095c03a40078ee6013439c86f9000600143ed838f0012010c3c6816100220244003800d0f9602a4007810f1011003e00881830142025c01b813303ca0ce4106837100e6053c0978054801b020401b802e8013207c3c6822f039e) (ReplayFast.packedGroup 0 0x9c0f881e700121dcc00180cf000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450436 : (runProg 6 (evenMask 217) (s2450436,get4 s2450436 0) p2450436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h14 h24 h28 h44 h52 h56 h58 h59 h63 h64 h74 h90 h92 h94 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2450436 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4138,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1470,(R (R Z2461 u44 44) u64 64),Z3656⟩,⟨(R u71 Z366 71),Z1750,(R u101 Z2734 101),Z3876⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1962 7) 37),(R u121 Z3029 121),(R Z3963 u14 14)⟩,⟨Z1054,Z2261,Z3386,Z4055⟩⟩,⟨⟨(R u65 Z65 65),Z1558,(R u121 Z2516 121),Z3718⟩,⟨(R u90 (R u74 Z483 74) 90),Z1813,(R u56 Z2768 56),Z3900⟩,⟨Z788,(R u56 Z2031 56),(R u63 (R u57 Z3118 57) 63),Z3982⟩,⟨Z1112,(R u101 Z2313 101),Z3445,Z4073⟩⟩,⟨⟨Z159,(R Z1601 u127 127),(R (R Z2591 u82 82) u122 122),Z3761⟩,⟨Z543,Z1867,(R u56 Z2807 56),Z3923⟩,⟨Z880,(R (R Z2138 u44 44) u58 58),(R (R Z3209 u94 94) u122 122),Z4002⟩,⟨(R u71 Z1174 71),Z2358,Z3524,Z4093⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1677 1) 37),Z2646,Z3827⟩,⟨(R Z651 u69 69),(R u37 Z1906 37),(R u57 Z2923 57),Z3944⟩,⟨Z968,Z2203,Z3322,Z4037⟩,⟨(R (R Z1366 u28 28) u59 59),(R u63 Z2392 63),Z3602,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4144 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1496 u89 89) u94 94),Z2478,Z3665⟩,⟨Z386,Z1755,Z2748,Z3880⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1988 71) 101),(R u92 Z3085 92),(R Z3967 u14 14)⟩,⟨Z1064,Z2269,Z3397,Z4059⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 Z1563 63),(R u121 Z2529 121),Z3724⟩,⟨Z493,Z1825,Z2773,Z3906⟩,⟨Z811,(R Z2060 u120 120),(R u121 Z3149 121),Z3986⟩,⟨(R (R Z1127 u82 82) u94 94),(R u101 Z2322 101),Z3469,Z4079⟩⟩,⟨⟨Z191,Z1609,(R (R Z2615 u52 52) u59 59),Z3775⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u37 Z1882 37),(R u56 Z2813 56),Z3927⟩,⟨Z924,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4006⟩,⟨Z1220,Z2366,Z3534,Z4099⟩⟩,⟨⟨(R u71 Z331 71),(R u101 (R u65 Z1703 65) 101),Z2681,Z3832⟩,⟨(R u74 Z689 74),(R u37 Z1912 37),(R u57 Z2927 57),Z3948⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z2218,Z3328,Z4041⟩,⟨(R u92 (R u90 Z1422 90) 92),Z2409,Z3615,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4150 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1509,Z2485,Z3689⟩,⟨(R u74 (R u65 Z418 65) 74),Z1762,(R u56 Z2757 56),Z3884⟩,⟨Z764,Z2011,(R Z3099 u122 122),(R Z3971 u14 14)⟩,⟨(R Z1074 u69 69),(R u37 Z2278 37),Z3427,Z4065⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 Z1568 63),Z2551,Z3746⟩,⟨Z500,(R (R Z1842 u44 44) u52 52),Z2796,Z3910⟩,⟨(R u65 Z849 65),(R u57 Z2070 57),(R (R Z3180 u58 58) u64 64),Z3991⟩,⟨(R u71 Z1158 71),Z2332,Z3505,Z4085⟩⟩,⟨⟨Z266,(R (R (R Z1631 u24 24) u28 28) u64 64),Z2629,Z3783⟩,⟨Z599,(R u101 Z1891 101),(R (R Z2856 u120 120) u127 127),(R Z3933 u60 60)⟩,⟨Z940,(R Z2164 u122 122),Z3302,Z4010⟩,⟨(R u57 Z1250 57),Z2370,Z3577,Z4105⟩⟩,⟨⟨(R u7 Z335 7),Z1724,(R Z2695 u120 120),Z3841⟩,⟨(R u7 Z710 7),(R u101 Z1933 101),(R u121 Z2936 121),Z3952⟩,⟨Z1023,Z2222,Z3339,Z4045⟩,⟨(R u92 (R u90 Z1433 90) 92),Z2435,Z3619,(R Z4127 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4156,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1526 u14 14) u26 26),(R u57 Z2490 57),Z3710⟩,⟨(R u90 (R u74 Z476 74) 90),Z1787,(R u56 Z2764 56),Z3896⟩,⟨Z776,(R u56 Z2027 56),(R u57 Z3111 57),(R Z3975 u14 14)⟩,⟨(R Z1098 u24 24),(R u101 Z2304 101),Z3436,Z4069⟩⟩,⟨⟨Z141,Z1581,(R (R Z2565 u52 52) u58 58),Z3757⟩,⟨Z535,Z1852,(R Z2800 u120 120),Z3916⟩,⟨Z865,(R u121 Z2102 121),Z3198,(R Z3996 u60 60)⟩,⟨(R u71 Z1167 71),Z2346,Z3510,Z4089⟩⟩,⟨⟨Z293,(R u92 Z1651 92),Z2642,Z3791⟩,⟨Z628,(R u101 Z1899 101),(R u56 (R (R Z2882 u24 24) u52 52) 56),(R Z3939 u14 14)⟩,⟨Z958,(R (R Z2194 u44 44) u59 59),(R (R Z3314 u120 120) u127 127),Z4015⟩,⟨Z1358,Z2382,Z3591,Z4109⟩⟩,⟨⟨(R u7 Z343 7),Z1729,(R u37 Z2710 37),Z3868⟩,⟨(R u7 Z720 7),(R u101 Z1938 101),(R u121 Z2942 121),(R Z3957 u60 60)⟩,⟨(R Z1049 u5 5),Z2254,Z3380,Z4051⟩,⟨(R u92 Z1438 92),Z2450,Z3651,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4140,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1473,Z2464,Z3658⟩,⟨(R u71 Z367 71),Z1751,(R u101 Z2736 101),Z3877⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z3039 121),(R Z3964 u14 14)⟩,⟨Z1056,Z2263,Z3388,Z4056⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),Z1559,(R u121 Z2519 121),Z3719⟩,⟨(R u90 (R u74 Z485 74) 90),Z1814,(R u56 Z2769 56),Z3901⟩,⟨Z799,Z2033,(R u121 Z3136 121),Z3983⟩,⟨Z1118,(R u101 Z2316 101),Z3446,Z4074⟩⟩,⟨⟨Z161,(R Z1602 u127 127),(R (R Z2592 u82 82) u122 122),Z3762⟩,⟨Z546,Z1868,(R u63 (R u56 Z2808 56) 63),Z3924⟩,⟨Z917,(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3210 u94 94) u122 122),Z4003⟩,⟨(R u71 Z1175 71),Z2359,Z3525,Z4094⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u1 Z1678 1) 37),Z2675,Z3828⟩,⟨(R u74 Z679 74),(R u37 Z1907 37),(R u57 Z2924 57),Z3945⟩,⟨Z970,Z2207,Z3324,Z4038⟩,⟨(R u92 Z1372 92),(R u63 Z2394 63),Z3604,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1498 u89 89) u94 94),Z2482,Z3666⟩,⟨(R u1 Z398 1),Z1758,Z2753,Z3881⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1997 71) 101),(R u92 Z3096 92),(R Z3968 u14 14)⟩,⟨Z1067,Z2273,Z3401,Z4060⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1564,(R u121 Z2532 121),Z3733⟩,⟨Z494,Z1831,Z2784,Z3907⟩,⟨(R u1 Z814 1),(R Z2061 u120 120),(R u121 Z3150 121),Z3987⟩,⟨(R (R Z1128 u82 82) u94 94),Z2325,Z3500,Z4080⟩⟩,⟨⟨Z247,(R (R Z1627 u24 24) u28 28),(R (R Z2616 u52 52) u59 59),Z3776⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R u63 (R u56 Z2815 56) 63),Z3928⟩,⟨Z926,Z2145,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4007⟩,⟨Z1222,Z2367,Z3572,Z4100⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u65 Z1704 65) 101),Z2683,Z3833⟩,⟨(R u74 Z691 74),(R u37 Z1913 37),(R u57 Z2928 57),Z3949⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),Z2219,Z3332,Z4042⟩,⟨(R u92 (R u90 Z1424 90) 92),Z2415,Z3616,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4151,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1515,Z2486,Z3690⟩,⟨(R u74 (R u65 Z422 65) 74),Z1763,Z2758,Z3885⟩,⟨Z765,Z2022,Z3105,(R Z3972 u14 14)⟩,⟨(R Z1075 u69 69),(R u37 Z2285 37),Z3432,Z4066⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u63 Z1569 63),Z2560,Z3752⟩,⟨Z503,(R (R Z1843 u44 44) u52 52),Z2797,Z3913⟩,⟨(R u65 Z853 65),(R u57 Z2074 57),(R (R Z3181 u58 58) u64 64),Z3992⟩,⟨(R u71 Z1161 71),Z2335,Z3506,Z4086⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R (R (R Z1632 u24 24) u28 28) u64 64),Z2630,Z3784⟩,⟨(R (R Z620 u5 5) u14 14),(R u101 Z1892 101),(R (R Z2857 u120 120) u127 127),(R Z3934 u60 60)⟩,⟨Z943,Z2170,Z3303,Z4011⟩,⟨(R u57 Z1251 57),Z2371,Z3578,Z4106⟩⟩,⟨⟨(R u7 Z338 7),Z1726,(R Z2698 u120 120),Z3854⟩,⟨(R u7 Z713 7),(R u101 Z1934 101),(R u121 Z2937 121),Z3953⟩,⟨Z1025,Z2250,Z3341,(R Z4047 u60 60)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z2437,Z3620,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4159 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1553,(R u57 Z2493 57),Z3712⟩,⟨(R u90 (R u74 Z478 74) 90),Z1788,(R u56 Z2765 56),(R Z3897 u14 14)⟩,⟨Z777,(R u56 Z2028 56),(R u57 Z3112 57),(R (R Z3977 u14 14) u60 60)⟩,⟨(R Z1099 u24 24),(R u101 Z2307 101),Z3437,Z4070⟩⟩,⟨⟨Z155,Z1582,(R (R Z2567 u52 52) u58 58),Z3758⟩,⟨Z538,Z1858,(R Z2802 u120 120),Z3920⟩,⟨Z868,(R u121 Z2106 121),(R Z3205 u122 122),Z3997⟩,⟨(R u71 Z1169 71),(R Z2351 u14 14),Z3512,Z4090⟩⟩,⟨⟨(R Z296 u69 69),Z1659,Z2643,Z3792⟩,⟨Z631,(R u101 Z1901 101),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3940⟩,⟨Z961,(R (R Z2195 u44 44) u59 59),(R (R Z3315 u120 120) u127 127),Z4034⟩,⟨(R (R Z1363 u28 28) u59 59),Z2383,Z3596,(R Z4111 u60 60)⟩⟩,⟨⟨(R Z360 u24 24),Z1730,(R u37 Z2716 37),Z3873⟩,⟨(R u7 Z723 7),(R u101 Z1939 101),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3958⟩,⟨Z1050,Z2255,Z3382,Z4052⟩,⟨(R u92 Z1445 92),(R (R Z2456 u44 44) u64 64),Z3652,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4141,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1494 u89 89) u94 94),Z2469,Z3660⟩,⟨(R u71 Z368 71),Z1752,(R u101 Z2742 101),Z3878⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z3040 121),(R Z3965 u14 14)⟩,⟨Z1058,Z2266,Z3390,Z4057⟩⟩,⟨⟨(R u65 Z68 65),(R u63 Z1560 63),(R u121 Z2523 121),Z3721⟩,⟨(R u90 (R u74 Z486 74) 90),Z1817,Z2771,Z3902⟩,⟨Z800,Z2048,(R u121 Z3137 121),Z3984⟩,⟨(R (R Z1123 u82 82) u94 94),(R u101 Z2317 101),Z3449,(R Z4076 u60 60)⟩⟩,⟨⟨Z180,(R Z1604 u127 127),(R (R Z2593 u82 82) u122 122),Z3763⟩,⟨Z551,Z1869,(R u56 Z2810 56),Z3925⟩,⟨Z919,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u63 Z3225 63),Z4004⟩,⟨Z1209,Z2361,Z3528,(R Z4097 u60 60)⟩⟩,⟨⟨(R u71 Z322 71),(R u101 (R u65 Z1692 65) 101),Z2676,Z3829⟩,⟨(R u74 Z683 74),(R u37 Z1909 37),(R u57 Z2925 57),Z3946⟩,⟨Z973,Z2214,Z3325,Z4039⟩,⟨(R Z1393 u89 89),(R u63 Z2401 63),Z3613,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1502,Z2483,Z3670⟩,⟨(R Z410 u10 10),Z1760,(R u56 Z2754 56),Z3882⟩,⟨Z754,(R u101 (R u71 Z1999 71) 101),(R u92 Z3097 92),(R Z3969 u14 14)⟩,⟨(R Z1072 u69 69),Z2275,Z3408,(R Z4062 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1565,Z2537,Z3739⟩,⟨Z496,(R (R Z1839 u44 44) u52 52),Z2786,Z3908⟩,⟨(R u1 Z817 1),Z2064,Z3158,Z3989⟩,⟨Z1129,Z2329,Z3501,Z4082⟩⟩,⟨⟨Z259,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z2618 u52 52) u59 59),Z3778⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1889 101),(R u63 Z2817 63),Z3929⟩,⟨Z932,(R u74 Z2152 74),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4008⟩,⟨(R Z1233 u120 120),Z2368,Z3574,Z4103⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1712,Z2687,Z3835⟩,⟨(R u74 Z696 74),Z1931,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3950⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z2220,Z3333,Z4043⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z2432 u127 127),Z3617,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4153,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1521 u14 14) u26 26),Z2487,Z3707⟩,⟨(R u65 Z424 65),Z1765,Z2760,Z3886⟩,⟨Z768,(R u56 Z2023 56),(R u63 (R u57 Z3106 57) 63),(R Z3973 u14 14)⟩,⟨Z1076,(R u37 Z2291 37),Z3433,Z4067⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u63 Z1571 63),(R (R Z2562 u52 52) u58 58),Z3754⟩,⟨Z509,(R (R Z1844 u44 44) u52 52),Z2798,Z3914⟩,⟨(R u65 Z856 65),(R u57 Z2076 57),Z3186,Z3993⟩,⟨(R u71 Z1163 71),Z2340,Z3508,Z4087⟩⟩,⟨⟨Z287,(R u92 Z1639 92),Z2636,Z3787⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 Z1895 101),(R u56 Z2862 56),Z3935⟩,⟨Z947,(R (R Z2191 u44 44) u59 59),Z3306,Z4012⟩,⟨(R u57 Z1254 57),Z2372,Z3579,Z4107⟩⟩,⟨⟨(R u7 Z339 7),Z1727,Z2700,Z3861⟩,⟨(R u7 Z714 7),(R u101 Z1936 101),(R u121 Z2939 121),Z3954⟩,⟨Z1028,Z2251,Z3372,Z4048⟩,⟨(R u92 (R u90 Z1435 90) 92),Z2439,Z3644,Z4129⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z4160,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1554,(R u57 Z2497 57),Z3715⟩,⟨(R u74 Z479 74),Z1791,(R u56 Z2766 56),(R Z3898 u14 14)⟩,⟨Z778,Z2029,(R u63 (R u57 Z3116 57) 63),(R Z3978 u14 14)⟩,⟨(R Z1100 u24 24),(R u101 Z2310 101),Z3439,Z4071⟩⟩,⟨⟨Z157,Z1590,Z2568,Z3759⟩,⟨Z540,Z1865,(R Z2803 u120 120),Z3921⟩,⟨Z876,Z2112,(R (R Z3206 u94 94) u122 122),Z4000⟩,⟨(R u71 Z1171 71),(R Z2353 u14 14),Z3514,Z4091⟩⟩,⟨⟨(R u7 Z304 7),(R u37 (R u1 Z1666 1) 37),Z2644,Z3823⟩,⟨Z635,(R u101 (R Z1904 u69 69) 101),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3941⟩,⟨Z964,Z2198,Z3319,Z4035⟩,⟨(R (R Z1364 u28 28) u59 59),(R u63 Z2385 63),Z3599,Z4112⟩⟩,⟨⟨(R u71 Z361 71),Z1732,(R u101 Z2729 101),Z3874⟩,⟨Z728,(R u101 Z1941 101),(R u121 Z3027 121),(R Z3960 u14 14)⟩,⟨Z1051,Z2257,Z3384,Z4053⟩,⟨Z1447,(R (R Z2458 u44 44) u64 64),Z3653,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4142,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1495 u89 89) u94 94),Z2471,Z3663⟩,⟨(R u71 Z370 71),Z1754,(R u101 Z2745 101),Z3879⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),(R u121 Z3041 121),(R Z3966 u14 14)⟩,⟨Z1060,Z2268,Z3395,Z4058⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u63 Z1562 63),(R u121 Z2525 121),Z3722⟩,⟨(R u74 Z488 74),Z1818,Z2772,Z3905⟩,⟨Z809,Z2055,(R u121 Z3138 121),Z3985⟩,⟨(R (R Z1124 u82 82) u94 94),(R u101 Z2320 101),Z3467,Z4077⟩⟩,⟨⟨Z188,Z1606,Z2594,Z3764⟩,⟨(R (R Z567 u10 10) u28 28),Z1870,(R u63 (R u56 Z2811 56) 63),Z3926⟩,⟨Z922,(R (R Z2142 u10 10) u58 58),(R u63 Z3231 63),Z4005⟩,⟨Z1210,Z2365,Z3531,(R Z4098 u60 60)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 (R u65 Z1698 65) 101),Z2677,Z3830⟩,⟨(R u74 Z685 74),(R u37 Z1910 37),(R u57 Z2926 57),Z3947⟩,⟨(R (R Z991 u24 24) u28 28),Z2217,Z3327,Z4040⟩,⟨(R u92 (R u90 Z1421 90) 92),Z2404,Z3614,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1504,Z2484,Z3674⟩,⟨(R u74 (R u65 Z415 65) 74),Z1761,(R u56 Z2755 56),Z3883⟩,⟨Z758,(R u101 (R u71 Z2000 71) 101),(R u92 Z3098 92),(R Z3970 u14 14)⟩,⟨(R Z1073 u69 69),Z2276,Z3424,Z4063⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 Z1566 63),Z2541,Z3743⟩,⟨Z499,(R Z1841 u52 52),Z2788,Z3909⟩,⟨(R u1 Z823 1),(R u57 Z2067 57),(R (R Z3179 u58 58) u64 64),Z3990⟩,⟨(R u7 Z1148 7),Z2330,Z3503,Z4084⟩⟩,⟨⟨Z263,(R (R Z1629 u28 28) u64 64),(R (R Z2619 u52 52) u59 59),Z3780⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u101 Z1890 101),(R u63 Z2824 63),Z3930⟩,⟨Z935,(R u74 Z2161 74),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4009⟩,⟨(R u57 Z1248 57),Z2369,Z3575,Z4104⟩⟩,⟨⟨Z334,Z1723,Z2688,Z3837⟩,⟨(R Z702 u94 94),(R u101 Z1932 101),(R u121 Z2935 121),Z3951⟩,⟨(R u92 Z1014 92),Z2221,Z3335,Z4044⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z2434 u127 127),Z3618,(R Z4126 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4155 u60 60),Z35,Z35⟩,(R (R Z1525 u14 14) u26 26),Z2488,Z3708⟩,⟨(R u90 (R u74 Z472 74) 90),Z1773,Z2762,Z3895⟩,⟨Z775,(R u56 Z2025 56),(R u57 Z3110 57),(R Z3974 u14 14)⟩,⟨Z1095,Z2299,Z3434,Z4068⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u63 Z1572 63),(R (R Z2563 u52 52) u58 58),Z3756⟩,⟨Z515,Z1847,Z2799,Z3915⟩,⟨(R (R Z859 u82 82) u89 89),(R u121 Z2093 121),Z3187,Z3994⟩,⟨(R u71 Z1165 71),Z2341,Z3509,Z4088⟩⟩,⟨⟨Z290,(R u92 Z1650 92),Z2641,Z3789⟩,⟨(R (R Z623 u5 5) u14 14),(R u101 Z1896 101),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3936⟩,⟨Z956,(R (R Z2193 u44 44) u59 59),Z3309,(R Z4014 u60 60)⟩,⟨Z1341,Z2375,Z3589,Z4108⟩⟩,⟨⟨(R u7 Z341 7),Z1728,(R u37 Z2703 37),Z3866⟩,⟨(R u7 Z716 7),(R u101 Z1937 101),(R u121 Z2940 121),Z3955⟩,⟨(R Z1046 u5 5),Z2252,Z3373,Z4050⟩,⟨(R u92 (R u90 Z1436 90) 92),Z2444,Z3645,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4165 u60 60),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u63 Z1557 63),(R u57 Z2499 57),Z3716⟩,⟨(R u90 (R u74 Z482 74) 90),Z1799,(R u56 Z2767 56),Z3899⟩,⟨(R Z782 u14 14),(R u56 Z2030 56),(R u63 (R u57 Z3117 57) 63),Z3980⟩,⟨(R Z1102 u24 24),(R u101 Z2311 101),Z3443,Z4072⟩⟩,⟨⟨Z158,Z1591,(R (R Z2589 u82 82) u122 122),Z3760⟩,⟨Z541,Z1866,Z2806,Z3922⟩,⟨Z877,Z2117,(R (R Z3207 u94 94) u122 122),Z4001⟩,⟨(R u71 Z1172 71),Z2356,Z3515,Z4092⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u1 Z1672 1) 37),Z2645,Z3826⟩,⟨(R Z647 u69 69),Z1905,(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3943⟩,⟨Z966,Z2201,Z3321,Z4036⟩,⟨(R (R Z1365 u28 28) u59 59),(R u63 Z2388 63),Z3601,Z4114⟩⟩,⟨⟨(R u71 Z364 71),Z1749,(R u101 Z2732 101),Z3875⟩,⟨(R u71 Z739 71),Z1958,(R u121 Z3028 121),(R Z3961 u14 14)⟩,⟨Z1053,Z2259,Z3385,Z4054⟩,⟨Z1469,(R (R Z2460 u44 44) u64 64),Z3654,(R Z4137 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450436 ok2450436)
