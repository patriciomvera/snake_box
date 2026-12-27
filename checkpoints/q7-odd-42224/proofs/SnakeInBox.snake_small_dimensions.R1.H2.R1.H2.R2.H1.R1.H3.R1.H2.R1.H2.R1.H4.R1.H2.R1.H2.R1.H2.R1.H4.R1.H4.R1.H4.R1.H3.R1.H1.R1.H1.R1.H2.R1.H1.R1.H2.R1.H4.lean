import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2337979 : Store4 := (node (node (node (node (node (lf 1204357) (lf 12953526455) (lf 57731273498697) (lf 1204357)) (node (lf 118207768879251) (lf 9445602264933595480224) (lf 508967238012370992) (lf 118207768879251)) (node (lf 12819095703) (lf 5839167571) (lf 1157564758318907584) (lf 12819095703)) (node (lf 1053937981860438178) (lf 9298154428528259072156) (lf 105564659515436) (lf 1053937981860438178))) (node (node (lf 110511187370117) (lf 139100906021037) (lf 1080992019110461640) (lf 110511187370117)) (node (lf 84122774184073) (lf 14362935495) (lf 1007667) (lf 84122774184073)) (node (lf 106113677893777) (lf 712786) (lf 3178833) (lf 106113677893777)) (node (lf 12819243183) (lf 53332690051105) (lf 138550679928886) (lf 12819243183))) (node (node (lf 1302673) (lf 140200686117047) (lf 68726792429613) (lf 1302673)) (node (lf 102814874558611) (lf 181426532859980) (lf 68727664902236) (lf 102814874558611)) (node (lf 11611185285) (lf 977398781112287384) (lf 1753174) (lf 11611185285)) (node (lf 132504104607919) (lf 141302345441489) (lf 126456722931776) (lf 132504104607919))) (node (node (lf 1220629) (lf 4362469408) (lf 1957999) (lf 1220629)) (node (lf 121506572181645) (lf 8707854109071898083468) (lf 140754603065566) (lf 121506572181645)) (node (lf 12416589991) (lf 68725718556749) (lf 138548666662936) (lf 12416589991)) (node (lf 409620) (lf 486445941139210276) (lf 139652204838996) (lf 409620)))) (node (node (node (lf 10000343173) (lf 549473243359494170) (lf 7584161893) (lf 10000343173)) (node (lf 100615985488019) (lf 55531042054213) (lf 141303419347153) (lf 100615985488019)) (node (lf 53330676293661) (lf 51132995510293) (lf 3211553) (lf 53330676293661)) (node (lf 97318390292621) (lf 1576312652513886294) (lf 123156845821996) (lf 97318390292621))) (node (node (lf 13490069641) (lf 139101174472861) (lf 15906726059) (lf 13490069641)) (node (lf 119307280507017) (lf 6979919940) (lf 67076786634802) (lf 119307280507017)) (node (lf 123705863905425) (lf 122060287959190) (lf 3285391) (lf 123705863905425)) (node (lf 16040452267) (lf 53332488618016) (lf 116560715481146) (lf 16040452267))) (node (node (lf 9731940489) (lf 105015911309471) (lf 139104127639781) (lf 9731940489)) (node (lf 837756402579759250) (lf 15705260236) (lf 8389492828) (lf 837756402579759250)) (node (lf 1026915284114751620) (lf 6241869907) (lf 1966192) (lf 1026915284114751620)) (node (lf 106114751766673) (lf 9445746397716005191840) (lf 116561655005256) (lf 106114751766673))) (node (node (lf 5704491029) (lf 141300197744829) (lf 140203907735787) (lf 5704491029)) (node (lf 8117288054694580748428) (lf 1513271052884082760) (lf 140203706269886) (lf 8117288054694580748428)) (node (lf 15637880969) (lf 123709890977949) (lf 102265050841116) (lf 15637880969)) (node (lf 1499191) (lf 60480119693410) (lf 139652339056726) (lf 1499191)))) (node (node (node (lf 13221601413) (lf 104466222637210) (lf 15638257893) (lf 13221601413)) (node (lf 963857191877664914) (lf 112713432342661) (lf 9445818464107210014928) (lf 963857191877664914)) (node (lf 106113677910173) (lf 50583239688212) (lf 3350935) (lf 106113677910173)) (node (lf 130304812884109) (lf 140202833862871) (lf 139649520484396) (lf 130304812884109))) (node (node (lf 95117487743109) (lf 69823350956091) (lf 68727060930667) (lf 95117487743109)) (node (lf 7969822190145161576596) (lf 128107132035269) (lf 16913301716) (lf 7969822190145161576596)) (node (lf 11476967587) (lf 123709622509769) (lf 1245208) (lf 11476967587)) (node (lf 1450033) (lf 123710025179345) (lf 131953878499386) (lf 1450033))) (node (node (lf 11879587985) (lf 140200551833775) (lf 132507057823949) (lf 11879587985)) (node (lf 1286173) (lf 14832771277) (lf 1153060608667254972) (lf 1286173)) (node (lf 15503581351) (lf 122060556427418) (lf 94568200896536) (lf 15503581351)) (node (lf 16174817457) (lf 6913040483) (lf 131954818023496) (lf 16174817457))) (node (node (lf 86321931657349) (lf 141300197744801) (lf 140203907735727) (lf 86321931657349)) (node (lf 8117414157133615890572) (lf 132505178579089) (lf 141304358904033) (lf 8117414157133615890572)) (node (lf 1044936280432230536) (lf 139103322218701) (lf 117658213859356) (lf 1044936280432230536)) (node (lf 507959) (lf 131407143297191) (lf 138553766936676) (lf 507959)))) (node (node (node (lf 7231862348606289805445) (lf 106115557187757) (lf 132506789388489) (lf 7231862348606289805445)) (node (lf 2147688468) (lf 954875284611965060) (lf 9445818464106941382832) (lf 2147688468)) (node (lf 123708011454623) (lf 990910679573102740) (lf 3195211) (lf 123708011454623)) (node (lf 8707709976289488486540) (lf 1008928926708973726) (lf 116560447045686) (lf 8707709976289488486540))) (node (node (lf 112711552966797) (lf 106115691405471) (lf 62129722662957) (lf 112711552966797)) (node (lf 1269787) (lf 8560226109437932765320) (lf 8389615675) (lf 1269787)) (node (lf 6778363941) (lf 119311307448473) (lf 1523770) (lf 6778363941)) (node (lf 106114751783085) (lf 141302345474265) (lf 116561118134336) (lf 106114751783085))) (node (node (lf 10134659219) (lf 9371806279240076607646) (lf 132507057627309) (lf 10134659219)) (node (lf 121506572230797) (lf 13758931085) (lf 69827176546366) (lf 121506572230797)) (node (lf 1035927981531652258) (lf 68725987057749) (lf 109961363914776) (lf 1035927981531652258)) (node (lf 483379) (lf 59930162274341) (lf 125358553464916) (lf 483379))) (node (node (lf 954846693886673028) (lf 141300197630113) (lf 1144045712696983726) (lf 954846693886673028)) (node (lf 14966595743) (lf 132506252353681) (lf 141304224686273) (lf 14966595743)) (node (lf 129204227498147) (lf 139103053652125) (lf 138548935098396) (lf 129204227498147)) (node (lf 104465954168982) (lf 130857387475110) (lf 139654083887216) (lf 104465954168982))))) (node (node (node (node (lf 1335429) (lf 106115288719513) (lf 7584161895) (lf 1335429)) (node (lf 100615985504407) (lf 9445602264933327044768) (lf 132507192107217) (lf 100615985504407)) (node (lf 14966841503) (lf 6107603027) (lf 3187075) (lf 14966841503)) (node (lf 1053944578930204834) (lf 9298167940976408625308) (lf 109962706092076) (lf 1053944578930204834))) (node (node (lf 13490004101) (lf 139100906021021) (lf 1925227) (lf 13490004101)) (node (lf 119307280507029) (lf 15436677319) (lf 811091) (lf 119307280507029)) (node (lf 123705863938193) (lf 770135) (lf 3277149) (lf 123705863938193)) (node (lf 16040468655) (lf 53332622934096) (lf 139650191573046) (lf 16040468655))) (node (node (lf 1433745) (lf 140200686117039) (lf 132507057873125) (lf 1433745)) (node (lf 120407060603027) (lf 1794253) (lf 8389607532) (lf 120407060603027)) (node (lf 15369347237) (lf 1008925627771322520) (lf 1835104) (lf 15369347237)) (node (lf 12953460909) (lf 123709622460577) (lf 131954281152576) (lf 12953460909))) (node (node (lf 1946361877) (lf 106115691421881) (lf 69826572574823) (lf 1946361877)) (node (lf 121508719730837) (lf 1712209) (lf 140754603065534) (lf 121508719730837)) (node (lf 11879637129) (lf 68725718556701) (lf 139648178307096) (lf 11879637129)) (node (lf 3355738132) (lf 15369543845) (lf 125358687682646) (lf 3355738132)))) (node (node (node (lf 13221568645) (lf 105015911211163) (lf 62129454227529) (lf 13221568645)) (node (lf 118209782145171) (lf 1459212463857270853) (lf 141303419347121) (lf 118209782145171)) (node (lf 53330676293657) (lf 50583239802948) (lf 3277089) (lf 53330676293657)) (node (lf 95119232770189) (lf 123710025195735) (lf 125355869110316) (lf 95119232770189))) (node (node (lf 13490135177) (lf 139100905906333) (lf 16040943787) (lf 13490135177)) (node (lf 119307817394325) (lf 6979977289) (lf 2072805) (lf 119307817394325)) (node (lf 123708011454617) (lf 118761685827734) (lf 3252619) (lf 123708011454617)) (node (lf 12819226791) (lf 123710025212121) (lf 117660227125306) (lf 12819226791))) (node (node (lf 10805715085) (lf 140200551866551) (lf 130307900350637) (lf 10805715085)) (node (lf 981871590655615122) (lf 6241787981) (lf 17249050861) (lf 981871590655615122)) (node (lf 12282290339) (lf 14967087323) (lf 2064508) (lf 12282290339)) (node (lf 132504104607917) (lf 9445746397716005126304) (lf 117661166649416) (lf 132504104607917))) (node (node (lf 1243039678521868309) (lf 106115691389089) (lf 132507192090799) (lf 1243039678521868309)) (node (lf 8117414157133615939732) (lf 132505178579145) (lf 141304359002353) (lf 8117414157133615939732)) (node (lf 828759099600830600) (lf 139103053766813) (lf 105563585773596) (lf 828759099600830600)) (node (lf 4161200178) (lf 60480119693410) (lf 131956428636256) (lf 4161200178)))) (node (node (node (lf 11074183301) (lf 855787295844155546) (lf 132506789404873) (lf 11074183301)) (node (lf 963870386419859607) (lf 117111478853765) (lf 9445818464107210014896) (lf 963870386419859607)) (node (lf 123705863954589) (lf 121510599237829) (lf 3178821) (lf 123705863954589)) (node (lf 6936768500368374268044) (lf 140202833862815) (lf 102266795671606) (lf 6936768500368374268044))) (node (node (lf 95118293082253) (lf 69823350956087) (lf 68726792478821) (lf 95118293082253)) (node (lf 7969822186296669536392) (lf 128107668971721) (lf 8523849851) (lf 7969822186296669536392)) (node (lf 11476983971) (lf 123709622509721) (lf 1277980) (lf 11476983971)) (node (lf 62126769446957) (lf 123710025179297) (lf 138550948364346) (lf 62126769446957))) (node (node (lf 14027071633) (lf 140200551833759) (lf 132507057823917) (lf 14027071633)) (node (lf 121506840682651) (lf 15906513101) (lf 2089087) (lf 121506840682651)) (node (lf 15503646887) (lf 1810525) (lf 100065759117336) (lf 15503646887)) (node (lf 16174686353) (lf 1876069) (lf 138551887888456) (lf 16174686353))) (node (node (lf 117108525703317) (lf 106115557171361) (lf 1144046262788374758) (lf 117108525703317)) (node (lf 10805829787) (lf 132506252353737) (lf 141304358904001) (lf 10805829787)) (node (lf 1044936280432214152) (lf 123709890863261) (lf 125354795368476) (lf 1044936280432214152)) (node (lf 105015642742935) (lf 130857454854342) (lf 139653278580836) (lf 105015642742935)))) (node (node (node (lf 84122371432581) (lf 106115557187741) (lf 16175145189) (lf 84122371432581)) (node (lf 204820) (lf 1026932878649892996) (lf 9445818463007429755056) (lf 204820)) (node (lf 88521223381137) (lf 1761367) (lf 3244363) (lf 88521223381137)) (node (lf 8707709974640019669132) (lf 1144037465621479582) (lf 117659958689846) (lf 8707709974640019669132))) (node (node (lf 918820095555379332) (lf 140200686117051) (lf 68727060930637) (lf 918820095555379332)) (node (lf 87421711769747) (lf 8560262138234951729288) (lf 8523833451) (lf 87421711769747)) (node (lf 11611185315) (lf 123709622395033) (lf 1572928) (lf 11611185315)) (node (lf 132503030849709) (lf 141302345474257) (lf 117660629778496) (lf 132503030849709))) (node (node (lf 10403094675) (lf 1581121) (lf 139104127590605) (lf 10403094675)) (node (lf 121506840682645) (lf 15906611405) (lf 69827176415294) (lf 121506840682645)) (node (lf 11879637157) (lf 53332555767837) (lf 116558433779736) (lf 11879637157)) (node (lf 3959873587) (lf 486445941139456068) (lf 126458065109076) (lf 3959873587))) (node (node (lf 954848892909928580) (lf 7121298999747529801888) (lf 1974385) (lf 954848892909928580)) (node (lf 10671579287) (lf 1080987069898653896) (lf 141304224555201) (lf 10671579287)) (node (lf 129205167038635) (lf 9298167940976811344076) (lf 139648446742556) (lf 129205167038635)) (node (lf 101167352037526) (lf 1908841) (lf 139654889193596) (lf 101167352037526))))) (node (node (node (node (lf 1335443) (lf 12416639129) (lf 62129454243913) (lf 1335443)) (node (lf 118208171548823) (lf 9445602263833815416992) (lf 141303419363561) (lf 118208171548823)) (node (lf 1318945) (lf 1744981) (lf 3285391) (lf 1318945)) (node (lf 1053944579064422562) (lf 1826911) (lf 116559775957036) (lf 1053944579064422562))) (node (node (lf 10268844169) (lf 106115557073053) (lf 7449976939) (lf 10268844169)) (node (lf 88520954929289) (lf 15436792007) (lf 811059) (lf 88520954929289)) (node (lf 123708011454621) (lf 122060287959238) (lf 3211615) (lf 123708011454621)) (node (lf 11745452199) (lf 53332622934048) (lf 105565599039546) (lf 11745452199))) (node (node (lf 1433759) (lf 140200686117023) (lf 139104396091627) (lf 1433759)) (node (lf 120409073885339) (lf 1925325) (lf 8389607516) (lf 120409073885339)) (node (lf 15369281669) (lf 1794139) (lf 1867876) (lf 15369281669)) (node (lf 11879686289) (lf 9445746397716005191888) (lf 138551351017536) (lf 11879686289))) (node (node (lf 46731190542357) (lf 106115691421873) (lf 1648379043718709350) (lf 46731190542357)) (node (lf 121508719730829) (lf 62128917192781) (lf 140754602934462) (lf 121508719730829)) (node (lf 12416508041) (lf 105180088500219139439820828) (lf 94568469331996) (lf 12416508041)) (node (lf 3355738132) (lf 1062977070777794724) (lf 131955757547606) (lf 3355738132)))) (node (node (node (lf 10000375941) (lf 855787295844155546) (lf 7047258185) (lf 10000375941)) (node (lf 118209782210711) (lf 1459221259950293061) (lf 132507057660081) (lf 118209782210711)) (node (lf 1297089471455658008) (lf 50583239802900) (lf 3260721) (lf 1297089471455658008)) (node (lf 130303739125901) (lf 140202833862875) (lf 131952938975276) (lf 130303739125901))) (node (node (lf 900803498022609028) (lf 1135011022429847708) (lf 130857723322538) (lf 900803498022609028)) (node (lf 119309428072601) (lf 57179973951556) (lf 2072789) (lf 119309428072601)) (node (lf 123708011454609) (lf 122060220711062) (lf 3187075) (lf 123708011454609)) (node (lf 16040583343) (lf 123710025212113) (lf 123157785346106) (lf 16040583343))) (node (node (lf 14026940557) (lf 140200551866543) (lf 139104127639725) (lf 14026940557)) (node (lf 981886983952629915) (lf 6241755205) (lf 17249050813) (lf 981886983952629915)) (node (lf 15503515811) (lf 14832853147) (lf 2080894) (lf 15503515811)) (node (lf 132503030833297) (lf 9445746397715736690848) (lf 125357748158536) (lf 132503030833297))) (node (node (lf 86321931657363) (lf 141300197744825) (lf 140203907735783) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 114912724066449) (lf 141304359002337) (lf 8117414157133615939724)) (node (lf 1044936280432230564) (lf 123709890928845) (lf 109961632350236) (lf 1044936280432230564)) (node (lf 4161200178) (lf 6980165730) (lf 126459138850916) (lf 4161200178)))) (node (node (node (lf 13221666949) (lf 103366643761306) (lf 16175145191) (lf 13221666949)) (node (lf 963870386419851410) (lf 125907571875973) (lf 8892402629997261095088) (lf 963870386419851410)) (node (lf 106113677910169) (lf 14832836821) (lf 3227973) (lf 106113677910169)) (node (lf 8707709976289488486564) (lf 140202699612375) (lf 105565330604086) (lf 8707709976289488486564))) (node (node (lf 112711552868493) (lf 106115691405495) (lf 68726792478765) (lf 112711552868493)) (node (lf 7969822190145161576584) (lf 8560262142083443769540) (lf 8389615723) (lf 7969822190145161576584)) (node (lf 93469629776035) (lf 119311441666201) (lf 1409068) (lf 93469629776035)) (node (lf 167133284016172) (lf 123710025113761) (lf 139650460008506) (lf 167133284016172))) (node (node (lf 14027202705) (lf 7084410014100092207262) (lf 139104396091597) (lf 14027202705)) (node (lf 86322065875085) (lf 14832738501) (lf 69826438225983) (lf 86322065875085)) (node (lf 127005875298467) (lf 68725987057755) (lf 102264782405656) (lf 127005875298467)) (node (lf 132504104607889) (lf 59930162520101) (lf 139651399532616) (lf 132504104607889))) (node (node (lf 117108257235077) (lf 141300197728433) (lf 1080995317913796782) (lf 117108257235077)) (node (lf 10805829783) (lf 123709085524113) (lf 141304358772929) (lf 10805829783)) (node (lf 102816082665643) (lf 139103322218653) (lf 126454307012636) (lf 102816082665643)) (node (lf 855785096552431766) (lf 130857454854310) (lf 131956831289446) (lf 855785096552431766)))) (node (node (node (lf 9731907717) (lf 139101174472891) (lf 15638241481) (lf 9731907717)) (node (lf 262169) (lf 1026937276964839556) (lf 1007715) (lf 262169)) (node (lf 106113677893785) (lf 6308946002) (lf 3260747) (lf 106113677893785)) (node (lf 8707709976289488437388) (lf 1144036915530088606) (lf 125356540198966) (lf 8707709976289488437388))) (node (node (lf 918828891648401540) (lf 106115691372719) (lf 68727060930605) (lf 918828891648401540)) (node (lf 102815008792731) (lf 8560262142083443769480) (lf 8523833403) (lf 102815008792731)) (node (lf 15369281699) (lf 1008925627905638600) (lf 1638472) (lf 15369281699)) (node (lf 12953460911) (lf 123709890896033) (lf 123158187999296) (lf 12953460911))) (node (node (lf 10403111059) (lf 4362584112) (lf 139104127393965) (lf 10403111059)) (node (lf 121506840682637) (lf 14832738445) (lf 69826371108926) (lf 121506840682637)) (node (lf 11208532105) (lf 68725987057741) (lf 125354526933016) (lf 11208532105)) (node (lf 3422855189) (lf 486445941139456036) (lf 131955623329876) (lf 3422855189))) (node (node (lf 954848893111279748) (lf 9445602264933595545776) (lf 62129856946225) (lf 954848893111279748)) (node (lf 12819095707) (lf 1080978823225868432) (lf 141303419248833) (lf 12819095707)) (node (lf 129205167055019) (lf 8265136760400524181660) (lf 100067101294636) (lf 129205167055019)) (node (lf 855785096552431766) (lf 62129454243941) (lf 855785096552431766) (lf 855785096552431766))))) (node (node (node (node (lf 10872832132) (lf 12953526425) (lf 7047274569) (lf 10872832132)) (node (lf 118209782161559) (lf 1613893) (lf 132507057856721) (lf 118209782161559)) (node (lf 53328528777241) (lf 46734814781461) (lf 3227925) (lf 53328528777241)) (node (lf 1417261) (lf 69825498701911) (lf 117659287601196) (lf 1417261))) (node (node (lf 110511187435657) (lf 139101174472877) (lf 16040960235) (lf 110511187435657)) (node (lf 119307817394327) (lf 1646665) (lf 679987) (lf 119307817394327)) (node (lf 106113677861009) (lf 999917878962077846) (lf 3211631) (lf 106113677861009)) (node (lf 12819226795) (lf 53332622835744) (lf 109963645616186) (lf 12819226795))) (node (node (lf 11678236816) (lf 105015911309487) (lf 132507057873069) (lf 11678236816)) (node (lf 120409073868947) (lf 1925339) (lf 68727664902236) (lf 120409073868947)) (node (lf 125905692565637) (lf 6376104027) (lf 1884262) (lf 125905692565637)) (node (lf 16174686381) (lf 8302034753247350751392) (lf 139650862661696) (lf 16174686381))) (node (node (lf 5704458261) (lf 106115691421857) (lf 132507192090855) (lf 5704458261)) (node (lf 6936696433977169445004) (lf 62128917192777) (lf 1153061708313116862) (lf 6936696433977169445004)) (node (lf 15637815461) (lf 139103322218715) (lf 100066027552796) (lf 15637815461)) (node (lf 294932) (lf 1892455) (lf 138552827412566) (lf 294932)))) (node (node (node (lf 11074117765) (lf 104466222637226) (lf 7584161865) (lf 11074117765)) (node (lf 819742003801809042) (lf 117111747322053) (lf 141303419314385) (lf 819742003801809042)) (node (lf 88521357631641) (lf 46734747664404) (lf 3326257) (lf 88521357631641)) (node (lf 103915460010125) (lf 123710025195679) (lf 138550008840236) (lf 103915460010125))) (node (node (lf 86321394720901) (lf 1564735) (lf 1941613) (lf 86321394720901)) (node (lf 6789122479188201341064) (lf 114912455614601) (lf 1876181) (lf 6789122479188201341064)) (node (lf 11208532131) (lf 119311441764505) (lf 3219847) (lf 11208532131)) (node (lf 8781505959783715651750) (lf 123710025212065) (lf 125356808634426) (lf 8781505959783715651750))) (node (node (lf 10805715081) (lf 140200551866527) (lf 139104396091621) (lf 10805715081)) (node (lf 981886983952621714) (lf 7315628109) (lf 16980484317) (lf 981886983952621714)) (node (lf 12282355879) (lf 14967070875) (lf 85772107743256) (lf 12282355879)) (node (lf 12953460881) (lf 9445746396616225063072) (lf 126457259802696) (lf 12953460881))) (node (node (lf 117108257235091) (lf 141300197744817) (lf 132507192058031) (lf 117108257235091)) (node (lf 8117414155484147122316) (lf 132506252353741) (lf 141304359002305) (lf 8117414155484147122316)) (node (lf 1044936279761125512) (lf 123709890928797) (lf 116558702215196) (lf 1044936279761125512)) (node (lf 450610) (lf 7382827111) (lf 131956697071716) (lf 450610)))) (node (node (node (lf 13221798021) (lf 104466155389082) (lf 15638257865) (lf 13221798021)) (node (lf 1253401) (lf 1026937276964864197) (lf 9445818464107209818288) (lf 1253401)) (node (lf 123705863954585) (lf 121510330671253) (lf 3162443) (lf 123705863954585)) (node (lf 8707655931444491223180) (lf 122610245099679) (lf 109963377180726) (lf 8707655931444491223180))) (node (node (lf 95118293049477) (lf 106115691405487) (lf 68727060930661) (lf 95118293049477)) (node (lf 7969822190145161560200) (lf 7969930299079227113608) (lf 8389615707) (lf 7969822190145161560200)) (node (lf 1351717) (lf 123709622493337) (lf 1490998) (lf 1351717)) (node (lf 11879702701) (lf 123709890961617) (lf 109964048269376) (lf 11879702701))) (node (node (lf 7674638256168252833928) (lf 9371810785588751483038) (lf 139104396091565) (lf 7674638256168252833928)) (node (lf 121506572230805) (lf 15906480325) (lf 69827176546398) (lf 121506572230805)) (node (lf 127005875364007) (lf 68725718605909) (lf 105563317338136) (lf 127005875364007)) (node (lf 450611) (lf 59930430971941) (lf 117661971955796) (lf 450611))) (node (node (lf 954848893111279762) (lf 141300197695665) (lf 1144046262788374702) (lf 954848893111279762)) (node (lf 12819112095) (lf 132505178546321) (lf 141304224686305) (lf 12819112095)) (node (lf 102815948431523) (lf 121510330736797) (lf 131951865233436) (lf 102815948431523)) (node (lf 104465954168998) (lf 127558852591782) (lf 138554572243056) (lf 104465954168998)))) (node (node (node (lf 10268778629) (lf 103916399599773) (lf 16175145161) (lf 10268778629)) (node (lf 2147688468) (lf 127008023060679) (lf 1007699) (lf 2147688468)) (node (lf 123705863938201) (lf 6308946002) (lf 3342667) (lf 123705863938201)) (node (lf 11879702699) (lf 1843297) (lf 131953610063926) (lf 11879702699))) (node (node (lf 918828892453707908) (lf 106115691372703) (lf 68726792429645) (lf 918828892453707908)) (node (lf 120407194837147) (lf 8560262142083443753096) (lf 2072701) (lf 120407194837147)) (node (lf 125905692565667) (lf 1008925627905638552) (lf 1736788) (lf 125905692565667)) (node (lf 16174686383) (lf 141302345474209) (lf 125357211287616) (lf 16174686383))) (node (node (lf 84672462880915) (lf 4362584096) (lf 9298240007368016167116) (lf 84672462880915)) (node (lf 103914386137229) (lf 15906480269) (lf 140203773386943) (lf 103914386137229)) (node (lf 15637733541) (lf 68725987057693) (lf 131951596797976) (lf 15637733541)) (node (lf 409636) (lf 468429893160960036) (lf 138552693194836) (lf 409636))) (node (node (lf 100615582834835) (lf 9445602264933595545760) (lf 508967238281003088) (lf 100615582834835)) (node (lf 14966579355) (lf 1080987069898653840) (lf 1157564759124345056) (lf 14966579355)) (node (lf 837765199746654370) (lf 9298167940976811344028) (lf 102266124582956) (lf 837765199746654370)) (node (lf 104465886920854) (lf 7047274597) (lf 104465886920854) (lf 104465886920854))))))
set_option maxRecDepth 524288 in
private def p2337979 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ce407282fd0dd6155c120820109ca0ebc1c982830e33073c32746eb840a1bac09582410a2e0a0c0de84e5075a0eac38c46eb830e0d4c3a786eb075e04a43a546eb8e4a08141a986eb076e0eac3a581d30eae0b7427284e108d20b241b4803f001a003c05781f302d51d2e12984e48e4b0814012801f04a607e40fb807f0cd9094e1288253008d1bae05b80b500c2021c37585ba85fb0d4c27882fc8247021c05a40e58e260d4c09180e505fb13d43a740e582461c4c39c835301ca1d341a9874f075a0edc1de8187097e0bf41a9874f040e1d4c02080250e490bf61db83bd040e0bf40e780250a2e0a1405b823b01c608b217ec20705a20ef43a582fd037a00ac31d8085008d0396091873906a61d340918713030e0d4c3a7812b01ca073c0de871907561d4a38cc3cd0726011a072c4bf01c9048e3898739030e12fc278871903a21d5409180e58256081c1418285047608b4072874b0eaf009402b41238eaa074427883530aa6075c3ac81230476155425c875709361d6e21784c68eb313c41a587570936126416d846905911d5e20d81df027215723aac4f105f20eb43a9c68109c91d4603486ea8e97081c34082828e3316540eb874b0e3215aa3a5c71306e60da4164846903ae13c430f85bf0836110c24883ad09c11c4e1a9874b0ea2106c1c18749026e0a1c38983e48ea31d2c1a987390ea61d543a8855c8eab13cc1a984bf060a0dfc08e866b099211042d7820703a208ec14147538b7e1d4609c83828e9f1cfc2e1474d8e7e157a3a5c353099210f42a44749898a127c185474786020c823a2c441087a17ba1c1c69d03bd0dfe1c182c306fd1d0e0fb814f008e020c0fc474182a607f239fc43d09911cf60a981fa8e7712cc262473986a6019c37b47378d3a078239ac13b02ee064a0a6c13b029a05dc09a473382a211bc1fa473183a61cbe01481708e5b07cc0b8472b8966136a394c033023603c228ac52b0a291c9e21b835909911c9605a80b700b20252391c1530e4300ac0b8471f856e1ab415f471d897e0c1425846538402194a38dc1c304f91c6603481e08e2f01a437bc6f703c11c561af84c48a3f147c1604713885e1322388c1d703dd1c3e03181e083ff07e40b281fe8e1b12b42f047098e12053c0fd470b829e07da384c04701ee07e2133c26703ed1c1e20d85f28e0b018c04f470380e21c0603680068dff00ac15d46fd86b20c3237dc49f06191be60eb81de855b0b9c15641e383c61bde253830c8deb0e1419646f3839206e402346f180c2078207fc0ff019d1bbe040805e8ddb054c0fb426182120982375c30106191ba611781f88dcf022c0fd451b8a360b02372c30106151b8e043832a88170a2420583e08d9f042c04c405d80ba1b3a36fc0690dbd1916144864507bd1b86144864a8dbf0d6c14483108dbb021c0fc46db845e07da36cc0870daf08140fc46d5820a0982291c1d109350296052816a8a3b052c0fb45058a460b04282851c8da700e40ce46d1834a04cc0c246cf81f6033a366c49d07b918a608b86288d97021c0fd46c987ba127426146c7846a0842362c2db08520b2228bc127039e145a361c43709851b0607c814780a2011a09fc147027e001a35fc52d048a0e4c27346bd888a124235dc083008d1ae6082825e8d6f04dc0ef46b5837e011a010c02105260aea359c41f093514b60ea81c1008d145e1038282834701440d180468a27130424f84b7096a0c2c146c2c1051a145c29685128a07140c28b82c08d63118c1c384dc8d5f0f441ee46ad854a105c15046ab8966130a354c1d903c906a62138477035a06a410746a781fe0d3c1cd46a586020c7a351c1e1094e0c3a350c3d107d51a7e25084da8d1b070c346469d8942131234dc693008e02f412482108d2705d4349468f82ea1a3a34cc1ab02e11a5e231847e8d2b14641604693848e083a348c24d049e011a347c0bd008d1a3609d816a8d1709240fc465d846e1972344c38709b506de0db80468d0f092c0fc4685829e091c0fa468385e60cec1e7468184860914023467f82e204bc0b9467d86b20ea233dc23503f119e60df81708cef04f40b74675838e115c24d467384a607e2338c15302dd19be2598441098519b60a580068cd712e42624669893e1312333c28501ee09f2332c14b03f5198e0eb81e28cc30f441ff83de8cbf0904271465d8472011a329c14f0ca5196e0038659829607d232bc3d107bd19560d080f7008d194e11e81f48ca306f40a781708c9f06f4023464d82e605c409781488c970c04187464988a6072c17984fd0935191e14f83f68c8b128c18746438c86070c0e385c28c8716040e8858c8c830ce403780b28c7f0d6c188463d85e60af231dc33b025602d231cc1d1092518de0e884988c6b03fc065463386b604241d2463181f60174047462f82a60fda316c37306d20b22315c1df026e05ca314c129008d189e18083630619189605e82108c470d4c26446218066015a30fc13903bd187611781ea8c3704cc0ac4619823204b4023461783b2078230ac19d033204c40c24613845e18460eb81ec8c1f07640ef460d83ae0782305c4b9098518260e384928c0f087c1058198824713c427241138246044c0234605844a0494140460388e2138a300c41502a605c22ffc289061517d62fa85ed080617ba2fac40907fe17d22fec1b304b9) (q (ReplayFast.packedGroup 6 0x170c2df849d081e0a241ed40db843e04dc0f1806101ce030409f85bf081a0a24183830a81b3087c06c40d380b203941a9830501a615f42c482d50b16036c1a1855100ce198c37e8311026e127c18082870982161c21783e50b06106c208858d05460b9c19283850745036e25f830506fe03942c083530cd615fc10d80db03d608ec31241eb81ca0d4c335857f0b0208ec14640db81ca16241a9858303ae16042c880db036207442c6840f05ce0e8c24084d503d5036e0728353097e0c142c0872506fe19ac2bf821b03ae036a069c53b0386034c1a980590cd6164c16a85af097e0c141bf853b044a0b6c2aa806703c60c3409b849f098210bc369837b069619ac2aa806706220a1c0f18137061a127c260842f07ca0c042d5830506861044151832485b714ec06983530cd6164c25f83050e4a075c1bf822501b7081c17240d38a76070c29d84bf060a0dfc112875b01b6034c09080330c92039c1bd80c10e6a0b6c36980dd8282001a06dc6070cb9021609b86f88103114c2d1405981ca0d4c15380810706036c02c80850b1a154403383810c5a108c1868311093e0c0c260843701b902161a9808507031c5c2a7857700ce078c1868311026e127c14384c1085e10dc1c08572810b0d4c042843b8862154a042c1c3010910c603387368777010c0208258810b0d4c18284bf010a184c30284f50cd615542d885b500ce12cc0f18311098204dc143842f086e16bc1c0c41d07c902161b48125010a089432e862d04db05ec107408585ea00a41c0405986a601642be874f097e0c14392843106760d4c0de81cf040e00ac02380b70c76038c32780850776161c136871e8863075c25f83050e4a0cec103802b016e038c172c61d04f501660e1830500b20a3410c84bf0e4a081c14184f500f50a3625f83050ec909b614386e480f70d4c335873b0b6901661a9866b097e0c1402c822f0cba1d8202cc33b0e4a0bd40138057070200cc018834b079a09b431d80b700b201ea06dc0e501020e0c15383530c32036c2be858d0aa2019c331830d0622127c18184c107b210c406ec43b0519036e0e184bf060a0dfc3aa80db01ba04143b582a70ece0d4c33584bf060a0dfc11280d30aaa16c42c985ad05aa019c33e81e305ca04dc3b785128eab070c3b3876b06a619ac25f830506fe08943ad87690eaa10743ae476b897e0c141bf82250242072401980290eb6039c02b834d05a20dea3b3c3530eda181e25f830506fe08940218121039200cc3ad80e7069a0dec16282db0c0e185230cc4bf060a0dfc072808106a618642be81d70cd615fc30e87670c4b073c10d81bd0c4a011a3b3c35301ca075c335857f0c3a12fc182837f04361d9230cc081038618620c4c047017a084c0bb81890e06039a30cc0e501020e0c25f83050c320dfc11287658e4a186e103827a8c33070c30c84bf060a0dfc11284bf060a1c9434084ff0aad186625f830506fe089439280430392009c019805705a20dec1a680e700da01c40038419840e04ec33f868d0326105c30d438386a618641c184190eca1d9c014876a8ecf0d4c3b3876d8cba19ac29c476786a60e0c20c80290ec910662be855100ce198c09b830d0622127c14384c1085e0f642c5841907c91d9630c8383097e0c141bf83530ece1d943b6476f885e06723b6c4bf060a0dfc3b3876b8396107c3b4c4bf060a0dfc11283530cd61d6c06985550b26019c331830d062204dc24f8287098210bc1ec83e50b5d034e1bf82250eaa034c088804702ea084a3adc35300c203840f1830d026e127c3ad819c8ecf072c09086208ecb08bc32e87638cd61d863088592870700ac1c1475f870e1caa3aac6490eaa0b6c1bd475d8b260b542d7475586fe19241bd82dd01ce1a3c0cc4649869a0842310c2f70c410e0e1a981d1083e081c0b981370705186632486188d7f116424b438180ae0b7401983808c9312fc182841f0c9212c230cc6190c56164230cc4fd06a6186435f874f8e2e159230cc75503ae0d4c33581e109fa0bcc0e5874f00d218643ae821904760a023aec62d0ad11d66209846d09311d5627e82f303961d3c1a9862d0e7f1c5c2b346bf85e60da431684690d7e1cfa3a9c0d107011cfe20f873e8e9f11a422384968e9301a43064619875e04b430c868108e2139a2abc207050902061a98081083e10742e185bf06e710dc26440818b2a0d4c33585a501ca1604040860d00d215ac1b9855681b3036410a455783ae01a42b58369043e0b240bd81ed045e083a040c3530cd6169437580e50b0212fc16a85bf02860f9404082870aae019c18842d583ae13243a483d903bd0206182837f043e0d4c0a183e505aa0dec1a6834b01010c1e251830707bd02060a183e5050e0a541858301042a16ec0bb8335000e020419446eb885e188a2d1c14307c9039639c80e50dd6168c1a9873b0b8d168e2d1862b86a61cea2d1c62b06a6158c2ea87530b46080c25f83050e4a0d4c0e884c50cd6127c2da830d046a01a43a7827a8ea7075c3a48287051217cc26481df085e04dc20d83e48e9f086c2bd462b86a61a7426284c9096611042b185f30832081c01581d10c551d3638580468e7f126424d82db084e0b22392c11d02560dfa389c01300f51bae07283530dd61cec2fc46eb86a61cfa327c27f050a040432742fd847e08f402340e58e26) (ReplayFast.packedGroup 6 0x1fc320432b810e0cbc195471f86be018c39b46ff8272110437ec1df0942130a377c4390afd1b861ad87168ce3081433846d3840a020c05a46c5840a180235fc153040a07da351c2890d451ade144830e8d6b054c10286ca8ceb13dc33a43df83be12941ef46af80d21b8234ac1210d291a6e23383f48d2b0444023468f823a155a324c24104fe09f432481a28ca31944261431d8b5a0c72346c029057110d625a8435098519f621b86aa8cd315fc22085ae8cc70d6433486fc8cb70d5425b84c48cab131426182cf06aa146a328c49d07b5193e0c681de8c9303d40fc413f87fa04fa31dc309093a0fa2316c4a307d101f6253831e80ef01dc000807c8c4b0484310c1cf0509187609c81e68c37085c107821b019518660d28133030118560e986b483db075c11981ec82af080c17e81f703f2055c35d42f185c612520e6c1cd05e21afa303c38709ad18161b1873a8bd708bc273446b88d6125a2d6c4a307d9168e23484e08a0b072c00443658a0a0d920f7c1ef0a6d0b8601c82e08b1309040fb452f848207e2295c38509b514a622d852888bb1174164445b88b60b22294c4810bdd149e0ec820889db13b427585ea8a4b13bc27c85f8871314941c44521844e140a28cc00300f1144e23184d68a23016c03c4503850a09fc11f86f285d30ba428185208a1f12f4344450d897a0c22285c28907bd141e1e883ec898f089c22b84d089131634240c4550591050e05c8142881710e42054465843e00cc0c9445f846a0864229c1c30c3509b613682c88897092c10b443b804e0bdc02b443180de1bba211c4190421007600e80568833031c00343bf8a22143a1dcc52b0a0d0ebe29786948707107c3984021867200821bfc3ff0d5d0d0e100865085cb105439940e7849613a2004c00901cd062612084f3050504fe23186a081cf06242994059853e1bfa004c2e5027e14ec1128059060a002416a8225047a08fc07382fc85cb04fc00487110aa6164c033861681cf00cc07680f100b6033c03c82c7000605041724009827e14ec1128059060a039c00442e5830a064a160c01d02d5039e11280e70cb9050e03080ea827f14ec1128059097e050c101828504f608d411e823f05fa00cc39480ed00da01c406782c3058e185400382c109fa117c09f819302660b92184c46309b10b96012868c858314ec0a18225040609ec17e8033047a08d402c80ed047e1ca403680cf058e18541208285097e13fc2448756828714ec112861b0a7601641a18681058208bc1128207050a0dfc2a184fd075e0e0c03080eb017203f412c81a7032a04dc0a183b90b6a16c42d7843708120b9418483e087070b041c143af845e10bc1c1806101d602e41d783b983b212e410443af8d5616d21c1c22f0c2e1d821c0c6170a710dfe11783590ec50d0e160822500860104019872904b203b40368071019e0b0c1638615000e010c1038757004a1064142848909ea0bea160c22505821972193c0510ca9083603381e0836f07140db418d894a0f720c5c08b03f100261818009068600e40c582c9018a0832004c327031a00221b4c3630e6d039e01980e7068703c40768013018201e2160c0330e521cd4381418986c606220c6c21f0319002610f82c101e203b40c980c5018210a403c82c900120b4c02b4327843e06540ce8177006e001c188c0c1042106ee0e681bb008d0c2e0bb820e831b063410742c1843e03b4347819284f3009c310427782f204d2105c1c5008d078e16084650a3214bc29340e7843e03b4105819281cb1434294850a80f7007c05a405981ca016403d80e70b0106660128757016e0b74006803e81cf039c0cc856481cf0d4c193831101ce09dc13c835303c6073c0de830b008e01b403880830cb5039e1a980e7064f10c42a840e786a6078c18284bf0e4a080c13d821b01cd0c4618887390aa10c461a981e3060a12fc3928203050609fc07184bf060a1c94185c203039e06f40238083015e058c0fa41e3846a039e335857e80f7016407381e3038601ea046c08d03f101ee315807b097e0c141bf835304020c4410c830b09ea0a0c1d784e4862309ec1df827c861719ac2da407b846a090403d4307840a1d0a16dc471092d078e073856b03330d4c38b40e780b20b6c0cc81c301cd06e6043832681cf089409282d506a619ac11a822506d20d4c17e803301ce155403381e3026e0674362819281cf08d417e8033044a04941b48203050a0ee43ad80e700ba02c20ccc2db0c5a0c1c0cc81a1038a01641a98047049206e20ccc2db0c5a0664183c28d0b4a0c0e10f826c83330b6c02c83530332087c0dc419986d20d4c0cc842f0d8a0b942e3824b04a6169401981d90d6e064a172c4b3098d06661a9819903710b6e29d81c30a76089402c82db040209ec09081110e990b6e30382fc85ab080413d428d86a619aa0f5c21f0d3506e633585a480b3039402c85348337009405740db8196084206cc41b093501661a980590e2210ea069c41b0aed0166069805906a6036c388859701b219ac2c940d9897e0c14392835301b21cfa0c4c0690e6d036610c80d90432062206cc62d02f603640cc8193085e111c22581370b3e102c2ce41898372072432e8188833318b40bd80d90331036e069805906a616dc38b856b0c5a047c33585a5043e05ec06c80db033610bc223844b0982))) (q (q (ReplayFast.packedGroup 6 0x21c19a82a306590c3e056830f010e0c8c2dd430f815a16f42e0844f0ad60c3c2dd86850b720ce431946858ea216ea187c32f061e16e2227c0ad0b7a170422785b9065e0ce42dd86338b6e1256203831c889f02b42de85c1040a0c1418785bb067a00ac13c822f0cb207d40a783a5000e01b431942798056081428784dd0d621cac2d284610b861714342841f074a1a2c30a804704f2193417b844f09290c3e10286e9061d0e9600f80710c650c3e2de83350546136c3bd84bd0b4a0c3c2b5835b0f410c3e10286850db2092402386650ee60e9438040ad815a1f0c187808708771f643ed430f887602b42de82a3061e1f6c1c385e70e760e8412f822f0dad0c3e37a830e887702b410285bd0f5a021c03f8083014e02a43ea83390bae176c1c3831f093e136c289822f0bba107c30a81730cfe001c183800f08751f6e19185408faf1f5c3ecc3870a811f5e3eb84db04620c8c2d547d7893e12f418f85aa8f5b02b43d687c3867214fa3d6c0ad0f5a1f54187c32f0ade0424187825e8f5b16f415186f50fa91dce012811b015d1bd610286650e061dca187c22f0db102b618780ad066a1e74353c61b0bcd18ce057810f0f5902b618285bd05460cf404386f501590e960388772815b0814182833d010e199418785bd054602b431986a70f860d641ad87d90af102b604386d90fb608bc08280ad0e561f5c1d24633810e08143ee8633046216cc3aa85688fb7021c10286850db207ec12480470296009405787030f9118ce39586330af10c3e18783350f951ae63d381f4861f0c142de87db040a1ae4030833d010e07e411782a30fc21dec186830f06b60a243f1c4ab0ae51dee24f877a8d730814182833d010e07e40fd814b045e16f415186a7000e007c35c80ae8fc31b842b647df8dc215d23edc305067a021c10287db0fbb01b4336c0710cda07ea3edc305067a0a8c3b947d9800e081400f80af020a046c0878047029e1ebc0fa47c3874a0414057801f000d1dce043820503f207ec3e181ab015e00943b980468faf0d6c2bc47d5895a0cf23e9c56f0fa31d542ef47cf8ae21b842eb475186b61d423afc5bb0d6b0e1c34445bd8f9e16f42e386b50b760e1c102815303ee08bc3af83390d4a16e23afc5bb0b7a0cf4256875f0b891f3e3e785428db71b6c12f46898d12127c18f47cf8a9a1ad43e7468982a61b6c34447cf82a608140fd81f7015208bc12e81b102d604dc0ef84a10d1215023e6c20502a600ac20b817103621b6c12e47cb8e8e15023e4c6e10f8f186c2bc47c582a610541fb41e383c6135a3e1c0a70f8502b605687c382361c22353c08b00be1a9c3bc47c18a2e1ab23dfc58f044a15e23dec2030c911d0610287408e67054c39947bb824e0bf43c347b983aa126a3dbc1530e6605c23dac02501691ece0938115008d1ec6043867a8c13105430447af845e097a3d6c11b008d1cf630a8600892311841fa4279823609e202ac49100aa124a356c253060d19de0a586768037006c05b4425840a1cf203dc01f00f602cc193801302d50fe621281e287eb0fe435683f48f5712ac2df46038452180a324c4ef0c911e9602380bd0f491ea63d485ef081a17423d4c40f081217323d3c14f008d1e96111821085270a4c18c465f88aa0bac24846498c92197a280c50109a10b2e1d282cb074d1e8e03486168f4301a41864009838600223cfc203023a09ea3cec3870d4900de01b807101e11e6e24f85128f33081428e479786ea088c26846cf80ce1b3a11bc141046d0f8614483e088cb04e41bf420b8eea1e0402341778bb2019c2ae4135843e0c2c09a81a102ee03f4105417782ee087c10a413582ee087c09d8465042a04d407e80468947103414484a28f2b074413d4527897a149a3c9c44509a108de01b819c82fb08dc0be479183b2187a0bec17d041d1e3e0e882848f1b0314108478b888a0b223c4c5f304661672228c43f06ba1322221c45108860b223c3c20303f11d9e22c84470591189609c85908337081c0cd461b86b21cea28fc2010a3d180e10086248583076438741c5838a0b02011c41d00451226279860288bb122422dc44d08b91126224845a898f13e4263442386960e72200c17b04290f761af84c8842f0f4420083dc81f7085c07d861a818f031c0028001058e108c3b382148c5b101431683208efb08d40fb42c182820b02323c153082e191a312c77d0c4a0bf23c2c22f0a1d1e0e17e808d008d1e060a7824703ed1dfe114837909a11c6e113871a8efb09f413f81bd0d291d36231874c8ef714ac196477981160cb2285c40107a2142a077c21f018203ba3bbc4010a0d195639f86548eeb07ec08081f68ee7040c19647718966135a1fec43902720ff23b7c571044a161a128c14f04a207da3b6c49d07d916b62d683208a3f08d410d81f903ee053c28f81cf008e03ec363402380461dae0a281728ed30b5c14e451f84361a5413d43bf877e147a3b3c1a703011d9611a827c8c07090c3014763886e0ff61e883fd07b9109e21384788ec300ac0b9475d805205ca005c00b05391d6e03480630ab51d5625987148e9f051409e80068e9b0e1c3a1c3e9093a135a0a3c0f3028d04d60d381ab02691cfe25a843309851ce609c864e89470c3c25183da8e6f075c30f473580fe07ea399c2070e63073c0de82fd008e07f604181fc8e4b) (ReplayFast.packedGroup 6 0x160a0c6c06903cd047e179833b09ee097412f81b1020a1a0c1e68367070a1374230843b092d044e2a28113006e03041cf854b028619bc072c25d04be06d4072810c822714c406081130c0a17c2089c381042601a435186050ba60cec181841f049100de29f8037046608bc06084d30286047c3c484110b3e13dc0c681130acd06360a1859f00d21a8c2cb82f303ce04e420f86750af9047e1188539023e063411786d90e8e178a0c6c0c1045e00dc08f818d060606ce0a18548831b08bc0d98575028603040f184f7031a04e4391826d052106360ef83df04160632148c7230f26134422b845d0f1a1592105c289085e1e5c2b641e382861b643a385e4836701a4351853c823f050c01b8231045e03042ae85550abe047c2a7875b0286157c351855905e6079c09c841f0cea154208fc4f70227088c3cb878d08aa0b241ba8792806f030401b835302261cec2ef4113818200dc11981130c561682089c0c1006e0d4c089873b0be1044e1098113018208bc1818113018200dc1a9822f0e76174c14486e50db2179a089c0c1006e18ac2b040c189a6096c05685c10ab500de119822f023e00dc2ae85d90b3a0c0c1094037823e0304119822f006e16642ef84b3098610dc18185dc806f08cc11781130822168433780368227084c11783028183156c109856104621554117866f0aa218142a781b3026a087c01c82e10522001c0608112823f08cc08f85cd0b3a157411782050db21bb42f1830f0bd9047e119822f0852078c2a985990822168401bc57d0c0a159c08f803683c708bc0f1855b0b9215d410286d90dda175c2ed83d1041612520f1c531045e078c36c87470bcd078e117814309661cfc39d86a706ae1d1c259839f09aa0ebc1c481e289ab15d42834429846608bc21484d50b9e10342ba85968b9f19bc2e9828902720f7a2bac3ff081a1afc2e744d58cde1582214c66f0bbd0fe62148214868f1aac39d82cf068e0fe2170c2ef08b20b82149c075052509261028249048e18543148047004a1cb405a430b802e001a181c33b040a00ac36c86ed0cd9082e26a83e88413115c35041c588aa1e2a00dc075003506ce10f83030f1a0b220a6c5e7010e15820a1c6db0d9e07c429b847b0d9e17040d9814d04be04142fe82130a6a14cc1ba822b0a7212f40ec8617028608220a6c47b042606cc36785fd0b8214c4102825d06161ca40a683750a6a04d42a381530c7a082c0e28700829b1c8c10285650dea15d40a686930492011c0a981c503f61cf603f80068e531b3c2894723844608842b241b388f606cc1c0c06907010f8620683e080b3105c02c4037843e00da35ac2010f6d016619a8058805300a43d04401843e1002188c2030f61066e093819a861706c4255820507f617d439187a88367084c3678531040a09740d881b300d2079c0f0813709420c2429a82210d261ad42a3824902a6011c012816a806f0c441858037000d1bd610286ed0aea04fc3f1426d86ea0dc41b3826d0ac9084e2a5854904261b3c36dc06701351b3e1198537045e1ad2109c4b309b2084c26146b58a621b643e546a786c210fc26046a186ea08ac268463d843e18f2109c47d04b9044e1098175022603b2344c4990936111423c40bb883e1854338814f02d9022604480ba8ce3107c30a875d008d18ee19d802b0c7602cc04382a48cdb0a9431d4641804a02da31ec72903d518ee20f863c861f1254203830e81b7186416380da8b83134c12d83050b81022e04583288b83170429d460d8c1a16622e0c543015a14fc36785308a27118c31d45018e2214da248c3ff0d4102b638880ad0a6d0a5614a83e484f3118c13c443b888a1172200c0c108020b22208c2330462164a1f5c205010e013c33284108743142c2f943238e8e17a2056c0ad0a990c7e09b860e84f30fac24e8512835301bc13c40ad815a150a06bc79b063d02b610280ad01ae0c8c28085c503521d542b541a98b8212cc10280ad0cda0a942dd83870352125403f80830b6e186c2dc87c308750c8e06b80ad06461bd410286b502a6179c39d86db074212443b8432381ae190433883230d16179a338c0d70c82081405686710d12020c39e80250d4d1cf6344808300e6081405b811b0d4f011c3c087d68d1301cc10280b10ee61c22338c3230d4e175a320c205015a021c02786e30cda1994151802b08221f243e945018dea1d7a21dc5130b851046320827980ea001a0d4c205070e12542db802b016a046c08786b9045e09e206bc43b01ae12b40d4425788221d3c33841a9815a1bd43e78387040a1a2206bc0ad0876081437a815307ea1dd40fb81ad008e095c012811b04461cf405b81a908ee140421580d704291bd60a98205010e1b9c3a0866500f6001a21dc4ab095a10ec37a85d90dc215ca21dc0ad0cda10ea191c387064519b6102804f00da19b23e1c02b083e185401087c2863b101c18e47a1883e1e823e1c67f000d1eb60fc81050f5d1bd637a867787a20ffc1f6431d870e0c7215dc02b040a107433b82bd05760a54003807f016a014c384466d840a021c336804e8f430bdc15e46f58fbe176a345c7550ae1013e04380b30162013c3844685870e0c7a056c0ad0a9918ce2ea85bd880e16b2227c5f907fa164205dc0bb00bd0fbe25e84d8815b02b42a1430f89aa0fba056c5bd015a0c3c1c283870b76)) (q (ReplayFast.packedGroup 6 0x1b43b98089008d095e212807f04ad1a3630a849687d3101c1f446898966131438a835305f214ac1e54683871a181233ac3670cdb0dc4164466983a6078a330c2fd025a0e021e2c1530d950cc619883c48c8306ec24b4429823204b4023437d883e124a0bec21d0f260df40be84288c5b0be41e645eb85f20f0c2ed451585f2125a101c41f0c59072610c81c904fa04b432e4027810e080c09580b5004e0bf436e439b869e0e6a1fcc4b90b690a2e14585150a3506560bc844d0329097627881b1037609741c985ea85bf0bbc1e741d589f6190208ac11503a9035617a82b680f3035400682df00f2031c1fc82c884670d64119464f85f21a02323c3c900a60f12320c37109a118b6179849a8bdb0cec09583ce8a0b096c282400984b60022052c207014911f6103847c822b080c08a457d883e17b22a1c2070c5913fe093857c870308041c0445d89e61172109c0430425020620d808085270ce414940ad89f202b21cfc39f09fd0cf61cf833c867f0e7c19f437d873e0df21bdc39f06f50bfe1cf82fe85f70e7c17d439b873e0e6a1ccc39f07310f361e68542878f0f1c2a143cb8796150a1e4c3c90a850f161e28542879f0f3c2a141298252150a096c12d0a85045e08b8542823304642a1438b8716150a1b3c3670a8504ae095854287670ecc2a143338666150a198c3310a850cee19d854287630ec42a143bd877a150a1dbc3b70a850f0e1e1854285f30be42a143b5876a150a1e0c3c10a850bd617a854285e70bcc2a143ad875a150a1c9c3930a850e3e1c78542871b0e342a143918722150a177c2ef0a850db61b6854286e30dc42a144f189e2150a1b7c36f0a850dd61ba854287570eac2a144fd89fa150a19bc3370a8513de27b854289eb13d42a14125824a150a27dc4fb0a8513ae23386bc815b13ac27b80ac884f087427c81d1084d17f613487868bdb07442fe40ad815a14c42a1810b0a7502963d9814f014a194a23ec5ed08f918f6102863b80fe1a1a31ac41f0ec118be368819686930d24307462d824e190206dc0db0875167620b859c8c5712e43614629810e1092224c203089118661208517060d1016202876c8c13054c100838305fa14a212fc13904bd122624480468bfb081c39041158bfa0454296460588da13820a3c201028d1806233842c89db105427c81d1088a119c24942e18f6602d216cc2d905460caa02ac47b09da015212ac43905c10156236841509c61384249805502061a440d0825304a917fe047810101ea0a020cfc65d0421051e10e8235041e1b1c1c08765033e051a2fec1d504fa08f43d945f5843a109a2f6c529004a0bf22edc2fd05050f7e12083de8313080c0c441d5840609fc14281d505f9173e103826f03fa1c622e0c27b042202f438c459f840a14a20b7c20502a605ba2cec157004e141a2bec1cf0ead15d620f82f70d19151e231862c88bb11c412184e687cf0f9c22e41e387ce078a181c3030a8d05be0b785468acf1b142a3456587ce1a222a8c7c50a8d095e12b85468a9f1ccc2a345298dda151a284c6090a8d016602c85468a0f1ad42a34425884a151a1fac3f50a8d1376323854689ab1a6c2a3415782ae151a172c2e50a8d13063ac8546895318bc2a3415182a2151a1f8c3f10a8d05560aa8546853f0a7c2a3446f88de151a233c4670a8d054e0a98546882b10542a34417882e151a209c4130a8d11d61f3847482b30f9c0ac43f787ee151a1f9c3f30a8d11ce1f38472892b0f9c2fa446d88da151a152c3e7054910861f3842085470f9c151447d8c02151a06cc1d101b111e60e1828081831b6c060405b80b603fa1a3c207043a0d1c13f81cf0cb90f8609c83e088bb06b423c4401827210020b4c16900ad112601580870f76048a18bc22708be1a4c3d9431386260c5c05b443b846a083a21ac43707b9029e3d980a70ca510ae015820702e5048e19a812283930a1413f81c90cb90d8611a8360885319743d24427840e0d1a208c2290d1d1006206864e83c70bdc021841f0932109c0f143eb80c207921efc4f30f810efe10d82350f3d0ebe00f876a8413052c1044301860217fa1c4c4b706aa13021c0c28504fe08fc38c4361840214720b7c02b082e05ba1a4c1d9041a12e40ec866b0e7e0b3e26182cf06ca0f541a484a885b300ac19783ea852b107414a40ff869e03fa008c01105b20a721abc1d9097a12a21a3c28504fa049c32e4303825e0fd2170c4090e710a4617b8498846308c4136c4b30e56136412e86ab08fa0d1a12fc4370df9042e085809c849311043644233898a132425c8668812303d404842178cc216ba109c1290f6602b2105c1810895082609e816c83e3110409c821683c70bdc35941b583ae07642c941b3889214a422285ee828703dc12a411f80ce1a8a089c34f0c690436215861881df0efc0da40e581de00e420040c18226152c086811f01820e7c0a1860501c904362a5811f01820e7c302873b06ae0d8412f8435021a0ebc284418d804a0c1a08fc213018214c4119822f0a6e081436c83030dda150429e830f0a8d044e25580378a7e044c01b81f0822714dc2a28531022600dc06081b3031a08240a1820b023e078a105c13903ce018429e82050f9a18ea104c40d051213dc10582090a65082e1ef81390a6906360a18069031a1a8c09c811f0a79078e27b856d0412) (ReplayFast.packedGroup 6 0x2940178205004a058c2ed419b80560cec05a418980ba09e415d814b005e02941c08257040a09d40cd802b016a02bc19c81e3050607442ee87030311078e11782fd046a09940f185f90a1e16c20cdc31b04f20294102819b061e0bf4012833d01690c3e13c86d68337066c15d42798576053c0178278857700bc0528381040a1b4438c826503f9066e01780a5040a053c0a581a90336007c0578279810607cc28b804683370c6c13a8279014a00bc02e8205063a001c2e8807f03a2066c2ed4279814a095c01782050bf20744368828302960bf40f98025033609e405a4275814a095c017805d040a0aec368828302960bf40f9827503350aee01780a50702095c02e82050e320994041865903ea058c05782758352096e201874d04e902960de80a481430814050828284af00bc30c40a18da61c62017c05d005e096c0a787b305760a94183814b061e028412b85e88577081404387b50d1d095e03082050a5e13d427786e300fe179c003866300ea175a050c30f005e096c0a7830700c21ecc0a5836307de01fc05080070baa01d427a84ef0b92198c2e940a1805e096c0a783070f660c3c1b183ef01420814041871902e60fec0f9827b008e01fc02e831b054a052c15d863506d213d427781a9000e01c412b843486d30c6c152800700ea0da21f7c2050a5e1a4c05a43638b7a0172187c02f04b6053c183836301420814041871902e60fec02e85ad061d0da600a83ee86c700bc12d814f0f6608141b1430f89a60c3c017825b029e0c1c3d9814b00ba08141b480b50da601fc04381f30e32011c15285cb000e09ec2158029057601d400a83fb07df0adc21e82f486d3081401580250d1e172a187c02f04b6053c3d98205061e0d8e0c680b4861f0174153802f04b6053c18380610f66052c102809700fe020c04381f30e32001c381827b00ea15c42eb8369099a11da183c7b3040a150c35d80b084b708142e7816b031b009417e830681af06342e984f909f6035c2e8418d831a0c7427e83ee831b0c7427d402f814e0174102802f031a0ccc27a84fd06760cdc27d825b04f608bc17e8235004a05ac0b9814b03e60fec057806107de09bc38183630b920c3c2ee43638c4e15ec289857684df17942f4850d0b5506360538205031a09bc38c81cf0b9e020c347814b02c602bc13cc1a9067909be137805d031a00bc053820504f60bf41208025073e05cc255842084df00bc053820503a21afc27c82fd004a05ac0b9814b03e6106c24780af0eae003420284b0831b08140c681d10c6906360c6825b839e09bc183418d86721124015802f00ba029c12d8205012e09ec215816b045e0bf4120823503e60fec20e814b03360e7c0548275031a1ac428780d10d6909d62f0870306c502a62f282790bd100be02e80a7040a09d413486dd015200ac19c833b08560acc31a841d02d60fec0a5843d0d5a14bc277875700fe00bc21a847f0bca178c39385e6805f00bc003447f88fe10d62ee85d90ade10d42ef447f8ea215e42bb87270ae510f61cf8229064617a42f083638ea215ea191c18d0bca09e609f85e2831b0e1c13c85dd03131d442bb40a9840a09a436e827501520c1419e84f50d4e13ec10286dd00ba0fbc19186ab0e760d8c3a385e5087a1dba054c20504d21b7413a805d014e025c0c685fd00fe020c054816b02e6053c0a583030842011c0c484f9091e1d5c003802f006211dc23f84d90b9a1754337858289b31ddc18e85f288ff1a2c2f443f98d4e13ec1fc440580de001a0c6c26904ea0814202818d02e5101620d820504d21b7402e84af0b92177419e85d709ea0c3e202830f0bc111f61a5839888ef05342de85d287f31b74297839f066e17842ef85c90bba175c259830f861e0c221f7c5f70bf6174c2a385e682af055c2b943038d4e0cec210425780c2198c38185e70ea215e20abc44906761d442f1405d840a054c2a7805d02ae05aa02ec05d02af00940ab405d8a0e0fec12b813702a608142cf86cb045e090402e813b060611841f784ad07f1102e35485ae87f3141c1fd82570a9e11f435086290b16102c33e83f90d85102e0fd85fa87eb1aa42da43ef8d42167431483ef081607ee26c86cd097a1bba02ec153040a1b2c2cf824103f601fc1178157024e010c28383fb04ae04dc2a7847d0d4216740038013001e050400e80b705c60fd42308477058a0b1c17d805d066e0edc07486af08fe15fc1f7c5f307de16ba2bfc40b0872136425e857e881717542f0840b0b211abe2e885ef0bca1774357857687eb054c1fa458b8be216bc2c587450c1518a62a7847d0c511b46102816b014a00942ed462982a61a842d886290b3e08bc12085f9097a136423083f481ab00ac2ce80270a3a0a9406a82fc8d9f04a408b80468d230d8c2bb414389c213941298691035a050a364c3cb07920bcc1a046c585860bbc1e5810307391afe1038794837b06f43d946bd81d60034076407d80fa077a35ac5550b4a16c42b481d109f2104206bc38701ad1ace0158339016d1a9e27e812b050514a610085288cc3080427d83810cc2046438c827c8d4708040e886a309fa09f2351c4fd0cc118e627e86388d4308040a9877c85330bbc14c4049809a012415c469b8cba0a02349c02b0ba91a3e17e870b0f0517ae27e85ea8cf3107c17982be82a3054433c408980fe)))) (q (q (q (ReplayFast.packedGroup 6 0xbc09b80a1025e14840a6c6a90b6504be069802f029608143c38703046a004c0ad815f0c9a12ac11640d78d5206a42d840a1846a053c3d9814b097e0024381822c812f1f1c2bd402186b61cec3a885e6802f081404b83430f6604bc0108017000e01fc06980b500c201b42b780d7014207d206bc02f026e08d435485a8814b0ccc05240a1805e056c102852f00ba1b7414185d70142066c1fc40a18bc2096c2ee84f90fa1005e04b802106861ecc017805d040a051400b8013001e034c1838083010e1c6402382a502e200740f9851707820cf42ba818e804304bc1a187b3005e017410282d9004202840a28013001e050406981f901061c640238171003a07cc28b80d707be0bec16182c5073211d427440d781ae17a42f185870cde0ff42f384f90bc9035e2de85830b9a175433780d6825f00bc102812f0e6219fa07dc23f03f902860f180068043017416c82a503c60d0c3d982050672008436980070e3219fa04bc05d005e08141fd815f012e112420f841d054a063c0a683390e4a028415b82e301f6059c003854300c200bc09b805d02761e64117823503e209d413c843903f6164213cc02f026e1aa42d841fb88c607ea13ac5f30bde14342d741f186fe17cc34b85ee82cf0bf428e800681bf081406f40fb840a1622050c2050e4a0ce420e841f089200bc0af816707f60a1c18582b1051e04c409d81f10142090428e40a1840a1c94224805d005e04dc05081270f660bf432981af08c211cc16380fb0cae17cc2f185af097a181a050c33900ba00bc09b82050d660184039803f09fe0bf4050827b073e087410b426787fa161a10bc6a9042d07c602e8205025607e4369831300e60f3c1e3803f09ea0e7427f82c705fa011c23981ae829b081402e802f012e112420f841d031e057c2eb85dd0bb20534017813700ba08141bf87630872177c2c283170276089c2d480070f7a01fc2f0878503e90536102805d005e025c224841f083a063c095819b00fe001c09d814c831f0a9400b80130282053419c829303f2150c15b82d105fd05362ee85d907fa161204bc02f02be059c02e8205031e025c0a681f1028a004c007842101a60f7c04385e10bae0c7409586a7016e0bf42f5875683e300bc0af816700ba0814003813b027a1b2c2c285d90842175c1ef85e1063a19bc09586a709fa177c17e860305f20c3c27f414d80ba081403f86e70ca607d429785d70f6608bc11a85e1016a16a418e84bd014a0c242ee409783c6025c0a681f1000d0996120820509ca0a0c1cc812a83e301740178137027a10841ef81f10c1e16d20f8c02f02be08143be414d812e0174151832b031e15040f18205029a0cdc0fc807303e2001a12bc12b0d4e13f431682fc83e304ac017816700ba081409d813d08421a9c27e82fd05f206660cc83ce829b0c7402e4097831e00bc102801301a607e402e802f028a10841ef847b0282057c10280970be616440f8811504ce05320f8c52503e217ea0a6c02f001e059c1fd820505060bf400e82e30555025e02e802f028a0504151832b012e0c742f185870cde12b40a641f982560cdc05b418f805e17240f181f9000e05140c741f9805e04f40c741e380fe01bc069418f80ba10841ef85d505460cac2e5802f02be04dc102877d0b4e076439a818f000e147411782fd03c60fac2a141e38a1e0cda0c7c02f00ba10841ef85d50b9a05042c1866f095a174a0c4c013000d037e32982e081a7081432987b3015d029617e81cf005e194c3d98205014a02bc00986a309fa17ac3ab818f01be0c3a052c02f040a057401282fd03e900be017820500ba062405280d308921b742e8822f0353100c28940d38312017401780d304f208142f28403035102960c4805d005e034c1028279080e02942f281a98dd2144a052c05d080e062401780a504f208140f180af00c202d415d814b05b20ccc36e822f03f21c0c0d441f98a2617720d4c2a70546101c28981f90aed062612b854c805f034c0528279040a078c0578061016a00bc12b805d03a20a0c0b98235083606242f485b50be60b6419981d90bc2198c2fd81e50a4218920c4c20500ba00bc05282bb029609e40f180b5015e074431a8283046a05cc20d82a3045e018413281a903120cf42e4870303f215b2132c20504ae00bc05283810576052c13c81e3016a02bc06981d105060bf411783330bd61c0c3ab8571001a0b74344803f044e179a0c4c2a300c206a419e81890bb21c0c2b981f986b61dec186418987a21dec35b83570b51034e0528279040a078c017838104ae01740c4819b03f209940b9827501a617542fc87770e0d034e1b48275040a029413c818903360d8c06985d086c70da40f18205005e02941c0805d04ae09e405780b50312066c0fc826505fa08bc18d85eb0eae00341b182dd0eee00fc2b682270d12174a1b1c1e3040a00bc052838104f207e4132817308360da41b1857286d3029410282bb04f2078c057814b029e0e9438040d380ba029413c820503c61ddc13a802f070207e4132817306d2034c2b9436980ba1ddc13a854906c7078c102802f014a0e0412b8279015e02d40c481f904ca05cc17e822f063617ac20d86890eae17c40068521061f00fc16ec2dd0d8909d610280a504f206240cd81e3005e0e0402e825703f209940b983fb045e144c31941e38576) (ReplayFast.packedGroup 6 0x4143d7800c804300542a08087040a02d401580250d96053c0a98021008d006600a8541010e081419986cb029e054c00c8709008e066c010c103054606e200cc025025202d200ac6d90a8100362a08205010e109436e822f001e150400c8205010e1994010800700e215ac03a85b900460ccc1ad80ab002a16dc006801f00c20a8c19683850df6136c1d185c705c60b9c12985c303a6015a011c541040a021c3328021000e005436c807b02a60a8c371401580320054009801f010e003c1028123066a00fc2df8023083a0a541938051057e1ae424682d305fe045a01fc205003e048c00c801500b2004c1e886dd003e0814193817307f60fb2010c541001e021c10286e70316054c010802b02460cd4384832700a600fc33b85be807f10740b983e3057d00860078541003201bc2dc806d0ad60814373815300c216dc15186e30666198c2e286df0f55006610280870cca006400386e70316013c0a78153066a0a8c0174019810e081400f80af0032010c3844019801e081404383a50ad6003c0438205003e02cc19785b900d20cd419980af0d961b7438483270426012c3438021028a0064143863e804316940ec85bf03ca04dc09c80190b02008414b402f840a013c19980870112017c3bc80fd069e0e6c34380cc80430b1416b80350c5d007609c850a802f005c356854c802f005c012801d00c2078425283ec803b01fc10287ad015d005e007820507f6100c20383ff0ba216dc2e68017003a00bc0038145075e06c40e98615037e020c1d2856d00421b54057402180ea00542e4802107ca1b842ea844309160e3c3a5402f880e100c2e883ff0b9a08141fd801d001e16dc03f802f0042175431d86730b4e185418f8172805f101c1ff85cd00fe0fec20185d1003a0814037805f015e03cc30a817302e204dc0a7860f008e169c31e8212803b005c00785b7040a007c012800700fe1ab42ea801d02ba07d4117802100de017c05c80fd008e091c29385a6803b009400f8017000e1ab42ea800f0b6e008403f806f00be07fc0128205003a03f43d3816c804303042e4401d840a18540b18774802f08140a582090eea1852007c18d040a0074365802f001e037c03f80490312012400780df00fe00bc00b8145000d005e0078205016e047400b803f003a01740178137012e15f41ef80a10bd215c42f185cb00d200841448427042d025e0078543040a02dc08e8105060e00bc06f807f00920c2c00b803f00ba0a9400e80fb0e3205c421082b705c60bfc16182c5000e032c0a0809704ca13bc1d4835b06b215e204bc23d08e606bc0c1819f075208741ad8096809300fc007805d054a007410280fb0e3205c400b8305005e000c098813d0092107c05183070a8608f412881af08e60b1414e82ff056d028e00e820501f61c640b88049083e00bc09e813b002e00fc00780df00fe0fec182805d026e1c4c28e83bf045e090413a844f03f61e742f24049805e04f40988017001e007410280fb0e3205c41fd805d026e10840248485014602dc03087470bc619142e540a38f6609c40d74049803a081407d871902e200bc09e805d08420f7c00b803f001e037c03f8137009202dc08e80a10bd215c42f185cb00d200841448147042d0286050831d074102863ce85d4809304f4182813700c21c4c33184110be2142c2e9403f801e007410280fb0e3205c4017805d025600fc09e804908420f7c12b86a709fa0e741a582fd05f20f3a024c205003a03ec38c802f001e04ac05b80df00fe005c182803f0e260efc09e813b00c205c409b805d083e012420582670bc9012600b8205025602dc030864b050e035201fc02f001e081409580b700261cf406f400f803a081401f8735001d00fe053801d040a03ec38c8171002e0c14017805d000604ec09e80490afa0f7c19e83030bd613f417e875705ba00fc20884b0809300bc09e813b003a081407d871902e20174210833b0a3a08bc120823504ea09bc227850f0d6216c2007c0a7003a081407d871902e20fec00b830500ba00bc09b8007028a050400782fd06060a0c13d833d083e012405182290142055c3ce826681471df4119858b07fa163a050c4ef043a08a42bd806907e901262c685e50bde09243ce85250bed003e0a2800f05660cf417c8420803b0074017814f0142052c03f8189060d0076017815b040a053c3d980a103e60a0c02e8087054a020c023814b00fe0c2c00b8305014a012405184f509f60072051c205060a00bc0ad814b0616053c023805d054a02943d9827b0506028c266801c814700bc0ad8205029e1ecc141827b0296017427780a30732032c06780dd0459033e22f844b021a039a051c2c7000e11d427481410226082c1164049840a005c182802f02b6028404381f3029601fc185814f0106011c02e82a5014a028c3d9827b0506057c28f8229003a13d419e82b900920bb406782c708ea13a407f847d01d1033e067837b01d100761028283005e0e7c1e08007001f003c00e40a581ae1a9a050c14f0f66052c00b820501a602d4030878701420e0438180a481af15d419e40a5846a08bc017813700ba04bc05284f901ad029602e822f025e06a405285f709661cec1848690814b090411a812f014a186c0178137029904be11a8241005e04dc1fa40a18f0e09a411a8205029e1ecc0698061002e)) (q (ReplayFast.packedGroup 6 0x14b42468022807b13dc014836700fa052401e813900fe183c29c403d80fa13dc25684ab0bb21e8c03f85ae806f08a407686bd007900d601a803700ce16da03ec4ab00f9014601b853e805312ac0de8029002e15341828051006901f600b854d095a00d429f8051802e06c201ac5bf006e1762014c03500a214cc014821d003a00d40078029043a014429984ad00fa01a6034859880fb01442998029043a023403e806980d206d40f0407d895a12ac39b85d8805313dc22284d1095a0744330807d050200a430985988053074427b844509a20154298835300a200a4299407d88520ef423540558256155a028c4f706ea08a43c9403589ee0b240e2877f0a66075410e82ef09ee005c0e8849b092e10541f3801d040e1a9a00ec05d0a61005e05d8017003a0e34240401d80fa007427b80510c9e1392014c0650ded005e02a801d006a04ac05d84f7002e19b427b801d005200d402883930a5a011c24b84df0a2d00d600e84ad09ee0154014842900fa014401a83930a5a014a03ec0bb0ce9015600e82f90d0213dc2728393091100d602883cf07220d02014c1c105b5007627b801d00fa12b402a837109560bbc16f80350376025c07c839108c211b43678047054a00a4054812902e1025e2388097092d00d600e84f7006901f622a8055803a02ec27b82c9071a0d9c01ac3c90c8e050a00ec0bb01820e3424084ad003a14c436d853e803b015419d80c1075613dc26884ad09560e441c2803501c2007403e86a50bb101f6060839109ee0eac25584ad0676134401a80e1003a0e1409c807c803b178c2e5801d0bad00d606084ab07620ecc1c68393072202ec07e85e3059202e42d5847103b2077c0238139006a051c3ab40fd895a14fc0c980c1817613dc06082ef05f20edc27284e108e2011c07e8351059104a61e883e88183030427b80bb037a1b6c29881290cea0f2a0dec4ad0a7d030627b80bb0cea050c1e540bb89ee030205cc1bd071a0e4c27b80bb0592115405c40bb89ee0e4c222842d09c6069c05d41bd89ee13820ddc4f708aa0dc424b82df012e1b02067c17501be033a0dcc52d0d4d01261798048836f1a0c2a641b18a9a0f4c18280370a7506be37f854a8353048c046828483430f3c21183cc833b0d4c1af831900e701cc29940d781ae14ca0cdc36f0a6506660318532832f0494299417b87fe1024236854882c30fec1ff84090a920be4236849882b705ec0b0815a832b1d1c00640ab89fa02aa0c9c3850d4906461e783cb07160d020c7c2a305c905660ac8006831b075c29b418b8caa114403641718ab21b6c2e440a7814e05c20c4c537001e14ea09ec13d085902a605485d8830f0a7c3ce85ba804b061c0124015830e005200cc0190a6900160c380048307116c29a41818c8214d20bfc1c90a6905ee0ca853481cb039429a417984ba14d20bac1b70a6905ce281853480f3061c03c41678a0a14d20b1c5090a69057e23c853482b709dc29a4081810214d20acc2370a6904d609a853482af1d9c29a40c7830e031a0a9c71b0a690536229853482971bcc29a4149898e14d20a3c1bb0a6905160f58534806700cc29a4031806214d20a0c17b0a6904f60bc85348277064429a4131889a14d2097c22b0a69048e0e18534807b061c01e4117830e0602089c18702fd04360cb8534807300e429a4035806a14d207fc19d0a6903ee0c3822c81e7111c29a40e988b214d2073c4570a690386110853481bf050429a40dd827614d206dc1c70a69035e112853481ab087c29a4009801214d2069c1750a6901fe03f85f4819f064c29a40cb801a1652016c21d0059032617e827c81170bd41a0402f8716022c1a883c902320322010c02f004103062228469085a168c27181a7072602ee02386150a2902e6177868c816b073429a40b389e20e4430240ab85e617b2054c6db0ab9029e33f8158814b072c29a40a3843214d2050c24d041d025e0d084e2811b089c29a405d858214e2025c2010c92003c2b1802d0b6a0764106870c805b12ac0078201028e017432486a109f2198424a802d0152012c29a808d0e9a157c2bb85ef0123018c30e408d889e17ca025c14709f2080411a86490d421254330802d00ba070c13d8105012212b4191402d840208d436381f7029e051c02e83610f0602340e7818b04f6032c06d804b083205040164091801e158c382857a811312b42ad408785e60a6202ec20100ba08d42e0408388021762033c067094501fe0de834680f711ec321837c80eb10dc204865080e30a8c19240378db600da036c4b5096e146a02ec43b0d2a06943be4059882a1262010c153082e0082029c4fd04050146279845d08520f2a024c4f10981010e27c8564807f13f42148282805f0bf41348668805b132c0ce4005840207d41418091025a03d40008005029205ac05d802c804b0a0c13e81250459008e1c783ca8043080411f82fd0e321cba00cc1c70c69005e1c6836707950056094802500ae02dc0cc80e1079d0036102854100420cd400682a3078900362a080210032005410286e7029e00bc0308153010e0cb41c28335045e003400b869f03c100662a08087040a19940038541010e00841978019001a081400f803f074a008c0828109015e15bc03080c10af61a1c0f081d90ad100fe2a08205029e1b2a011c00d0f5e0052010c0150042) (ReplayFast.packedGroup 6 0xbe402381ad092601c420a4015837214b409584fd00460f3424b8037035a011c0a3801502fd006e09584fd0a5a0a0c002802905de009c00d85a08053008c1e684970696051406040278a5a008c27e812b05060be402381ad092600140d381ab05de07a4142841b0002009c04b803b010a0432013c7370be1008e37580050a95007e07880e5008d004e20f82f309fa18da000c001003e05ac00980b7015e0ccc04a401d836e0b2200dc4fd022a04ac00280d505fa08fc17c83cd0696051402780e30ea60cdc09584fd01aa0bf411f823505f2006c06683cd028a009c37186cb08620a8c0aa8006802313e400580c3026a03c429680e5008e00a40a1808301c20a840ba400b803a12b40058151043a1824008400b8a02080400e8083082613e4005802309a20d340cf81d109260a1413e846f01ee0bf40a3400b8016007427c81d1050a09f407b841300d21264157809f00ad01a623783f10706011a02bc2f7091a199c02340118e2201a2005c00b040e007420983f308de002c3d984f90f1d002e00e841307e611bc1fb84f903a2002c0b2815d0cce19c2005c4ad000a007420984f90956020c16183f30132120c005833f0aa207442378461068a0a9c23d82b90ed2004400085ff065a0e141cb804700ae041426b83a7059612ec1744099810613e4002819909a206441a982e301320ea2005c2b500160af204cc1070a61020e041801d09f2104c06280b3082604cc1f880990cbe0b22062c01d08260fcc00e84f908ce0312041c4ad003a13e42098083016713540624083882613e404182f705d60b242338445013202cc24981a502260292041c41309f213ac04182c8818b0b24175808388aa064200ec4ad0956052429e818f085e039c041800509f21b840a8801d07c207441728195018a05dc30b85ae818b0b1c06280c7033e085409081170a3203aa0c7c005029213e40cc853f031e1c5a0ccc151003a13420cac207023a0a120a4c4ed0291064620a8522829313e400281910592172422a81488323064429f4193801e14c20c8c4f9000a11ec0c881b3059205260c7871702910646164800509f2115436f814982a20524268418f86a60d6c0a884d08053104c1484017802e00a2076c03301d9056e019802c817f02fc09a412f825e056c3c885a482f705240bd417d82020ca20bdc01d059102f603180bd042105e6079818082eb10541f9417181a604d207dc4610922030a068c0d101f500ee068803a819b0344066407781a201da076c0ed0a6503ae0758532825f04bc299416186ea14ca087c10f0a6504460888532806700cc29940e381c614ca090c1210a65046e08d8532823b0474299415b844614ca0acc21b0a6505461148532807300e4299414f86ee14ca0a4c3790a6503160628532817b02f4299414789a609620a2c4d30739050e270854c828313942a6413589c61532094c4e70a9904961c9854c821713d42a640ff849a153207ec24f0a9903c6122854c81cb090c2a640e1872a153206fc23b0a990356120854c81a711c42a640c388da1532060c4df0a9902fe125854c817713cc2a640b989de1532059c17d000902a606e815a8143103c156405383a2014a013c33b004d027e20a8150813311143004097811a1efa047c5c5000a152201ec6db0a7e12bc01e407f871a153201ec6db0a7e1514256803d0a9501f636d853080f312b4020406780ce152a020c53f0db614040ca8530806301040ba803101be03fa02ac0550a99019e29f83590db613142508531032a07ba031c0d50a65015606980a080930504216404389e2153201ec10b0086078401e819880871cfc36d84a103b21a742618353087e010c0f3806306ca0d1426186c303ce018c2998061085e152437f853901b604d406a80e502b1010e0ee809a807b1cfc37f80d106921b6c0ef803d093a127c25984b70a9a010c2648365059a0f6c03a840d07fe05ec2a4817909e201240b087110b4e05142cb4043886e0f5c2a483ed01660c842a0403d8e7e0b3c262403787221532017c1d109fa0152016c0f10a6500a6051820e80470bdc3dc40218e22168200ec36b0a65005e069842902bd00160118531005213dc1b3807d095a00dc29980630042001400e821d0cba08441a786c9020a027a002c4ad000a008c010834100fa005c27b804105f204b40d0401d804600dc00e4021806e14cc0118531005213dc1b3807d07160d4401082f9007a1234016863106520f0c02e821d0d3500b603e802d004201f401e848d00520d9c01b84f7005e08042f5403d804600dc014836709ee01f4268821d003b0074299402189ee00140148367095a008c0c88105006e14cc3828530800b00a41b384f705e600141c58330800b00f41798023005213dc1b3807d029212ac00b81d1083e1a8c30480210086053c002403d895a008c29880370a66018c30682f3005213dc1b380230a6200dc2998063007a02640828193079500f603e802906ce0524255859b0e6e178a01bc017004600a427b836700fa12b40a482c304520494268803d05e60f2c1c7834f0a5a00dc07580ed050201e435183ba807b13dc014836700fa08a409284d1004612b40a482c3002e064417c848d006e0a041a780c5017e030c17e86c904b2023c0c7832c804701f4095803d0452081c011403d807a14ca011c07d00520d9c27b84d1050a))) (q (q (ReplayFast.packedGroup 6 0x15142e280490a621654056841502f604bc26884ad085e14fc25481870069004e008800f031a187c2a240118006006c29d4003803e012c001871f003e0044009850101aa035c04381050139007e02580110026000c2a2801f06be016c09183730a9202ec38a84b90a72037c051827c803f012c008801300061514018805b008a02ec2a4801f0246015c06b80df00be09ea00fc5490c56047406b802d023a035c00f402d8b52037c0a6401f829a01cc016801f00720bec01984fe80b7016c298405f81ae025202dc207002500c62a2804b0022004c00183590062011405d83730a9100c61ac82070cd61c9c091855500621522022c0d702460112025c04b00b312b42a5404b8a96012c02c853f00060d6c3ad86f680b300440098207017206a40a98127003d012e025854a809b035c09181948097004c00880d700961402008c0110a8a00fc00981390dfe009e01381de8023151401f8013002202ba022c27d050a048400f403f8cee1512018c0bb01be056404c8281028203e4038402f895a1662016c0730d65009634c80a6802701e42a281af00f2004a00bc2890141004e29d803d0a9614ec00185450062019c017853107fe0fec009810906be152406180db005a0f72009c549081a036c00983d70df2077c307869d06a6005c10280250a79005e00b8592802701cc388860b0992130c1a984a103be04dc009804c805f019c298802f007e10fc2198045007e0c14027c18b0772013c09b83d50a0214f41f6816e809f01ac0f3404d8b26169c1028018807f0c1426484c306ba0d5424e84b505160f6a017c02f086610fc01f804584c2196c077403f805e0c1401bc18b07720aa403583d903cd00be1ee830509921cfc26184a103c20d741c4802f0a35004e03180128063000c2a284370e4e0dcc261835d06be128403681e1005f0ee4035402d875210bc1784025867200ac20f86350e4a067400ec67f0615005e03180730027025c0274003803a004c0018545000a152400b82550119005e0858069003e042c04f81348007004c001800500aa1522001c013003a081c298810b011a12b400b8037005e037c078801f01ca09ac01284d1079604c4026800300ba03b4288802c804b042c00b802f01be081c298805d02c1005e08582070a6200c400b80248063042c04684ad040e080406f80f1003e09ac049804500ee016401f82070216023425680df003e09ac0228077040203c40498367019a19d4098803100be02a40034059803e03c406f810b011a01fc06080cd00b2060c2684059811a133c02f80310cea04f4003404582c2016c01fc64701160f2a014c22f0c22168200bc01700b90096091805880471e442d940138a96008c00e810b0a8a02d42a481d100ea004c01f8283008a034c09483b5004a042c0e88497025201fc0bc80288027151405a854900461bfc00e81d10216004c214827301a604a4042807f02ad00a607482c8802700742a28075003a042c00980bd0251004e00e80290a8a0744103810b02be016405b801300ba1ddc2ac40b7824a00740e8810b008e0be405b80bd81f6151205bc181093204ec0b440b5804600742a280bd00eb1bfc00b40238a8a0074085801f025a008c03a8441016a152417c8623079502d603a825f0a8901d6011801d003e04b4085807505f20f341e58315016d01d600e80df0a9202f42a24023803a007c06f810b004601a405a80d1018201fc03a40b7825a02da03ac01d01be151403a8549017b18ac29c407581e2007c08582f900e902de004853e816b007400f810b004601a42a280d70882097c2a484650051008e00e80d501be151401180b5036a1c3a05ac545003a098c06a801f025a037c05a87370a6d02d602d819b0961016e01980ed00b600b2011c263040e0354060801f025a037c2a9855509721b0c2a487370045027e13f827d0232068a009c0d30025005e08580a3002d01d605a8179059101660cb80d70501008e052810b050203c4011801e80870db416f402385f202d40bc802300fe0b2200ec041095a14ec01e85310a8a1c4400e82550a92010c37f85a101f602fc3c88538803b152c02083370a8a01d42a4804301b619dc04f805905a603cc00e407580ea1b0c1b9828709420d4c378831881671bfc2a2405981860162058c7370a8902be12a8548813f030c0b140578c56155202ac2550a89013e02b8055009e00b204cc0ff02e1020e10082350146020c043402983a210540858028812f046c087804700c6015204ac12102220154023408782460b52001c003030a033a011c3cb0046125a042c281076a125a01cc14f007200b2041c781085100a6061849905f200a2040c173022204840a580c880e304840234069825a188202bc0fd0179014e136822f0b3d013e0198046809314ec00d85450d5610bc233866f009208c429c4029803e00a2017c037028100a606180bb0269009e0ec81d70b661a842d0401b8a9612b40284015825613f4011800503a200bc00782070506005406c841b05f20edc31c83af003e19740d68147020202c407184af010e03440404015800a17c401180530ba60d4c00a83370666177c18085e6802b001400785a1025613f410381d10506005400d8239020216cc05881db0de1005609584fd040e07441418015020605f200ac00f025613f410381d10506008c0298015075a) (ReplayFast.packedGroup 4 0x14429d400789f606a2000c059000200162a2867d000500060028001000607b429b4001800214ea002c005066e00442a480db040a001c20f802b00321c9400e8678800f0014006831b0a920a842a885450eee14f2002c0010a6200f429d40018a92000400284fd040e004400180db02560a0c1178337096613141a9852b079100162a4853100221c4401185368003152400880030036023c05284fd000a0cdc0958207001e0054026804307920a0c1e780ab02060be402381ab034e000401d829b063201bc00380dd02da121c0864005800a1584010801100471a8c041805d01ad002e29f800300a21c4400581890a8a047c298400b8e22004400180510c86152403e80110006008c103800f0b42165c27c800b02a600ac20f80248047000c2a280110b8a16dc2ca80cb01ce02b4015838700f6159c23083ff0e85004e3c0867b010e03d4038401180aa0044009853101221512008c0b30022000c00d808f0a92003c0e88207000a00a43534011802600443aa80028023004c2a286e10022152c04880888023004c00880030dc2151409c861f0c1e129c0eb853900460c443428540804700bc2d0401f8d56000a009c0b30006006c2a281390a9200fc0098005004e1712009c03f0026152400185450162007c00585370d42008a00fc0030036)) (q (ReplayFast.packedGroup 3 0x14fc256800b000e00242808545001a00f4298801107fe003a008c5450002001401e8531006e013a007c05300050036003853a8017001c00f80098006006c2e24007800a14fc256854b007e001c28080110012002c14685388017004406b8201010214a404d82fd04e201840ad40098402035c11a8012800f064c280400580020c1438e800b0a02000c2a280010f9604fc26e80170a790006000853f001a001c0048197002200140b38548800b0014003c009032e004403e8207000e152a004c009000214fa004c0090a62019404d4009801a04ac00780110011003e008800d001e1d2409585a1040e001a006c0030002) (ReplayFast.packedGroup 0 0x10425780050a7e12b4003800300021d542a54007800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2337979 : (runProg 5 (evenMask 217) (s2337979,get4 s2337979 0) p2337979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h44 h58 h59 h60 h64 h84 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2337979 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z1425 84),Z2650,(R u65 Z21 65)⟩,⟨Z523,Z1656,(R (R Z2884 u64 64) u184 184),Z523⟩,⟨(R u71 Z748 71),(R u57 Z2067 57),(R Z3315 u124 124),(R u71 Z748 71)⟩,⟨(R Z1072 u69 69),Z2380,Z4002,(R Z1072 u69 69)⟩⟩,⟨⟨Z182,Z1535,(R Z2694 u124 124),Z182⟩,⟨Z574,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2925 57),Z574⟩,⟨Z798,(R (R (R (R (R Z2194 u11 11) u35 35) u44 44) u59 59) u171 171),Z3689,Z798⟩,⟨(R u71 Z1163 71),Z2439,Z4048,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1586,Z2771,(R u71 Z320 71)⟩,⟨Z631,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z3179 u58 58) u64 64) u190 190),Z631⟩,⟨(R u84 Z902 84),(R Z2273 u124 124),(R u3 Z3923 3),(R u84 Z902 84)⟩,⟨Z1217,Z2478,Z4074,Z1217⟩⟩,⟨⟨Z440,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2806,Z440⟩,⟨Z696,Z1957,(R (R Z3258 u123 123) u125 125),Z696⟩,⟨(R u84 Z1001 84),Z2346,Z3958,(R u84 Z1001 84)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2567 u58 58) u178 178),Z4139,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1470 u30 30) u157 157),(R u60 Z2658 60),(R u65 Z63 65)⟩,⟨Z531,Z1726,Z2899,Z531⟩,⟨Z774,Z2135,Z3470,Z774⟩,⟨Z1105,(R (R Z2404 u15 15) u39 39),Z4010,Z1105⟩⟩,⟨⟨(R u84 Z186 84),Z1542,(R u101 Z2736 101),(R u84 Z186 84)⟩,⟨Z581,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z581⟩,⟨Z802,(R (R Z2219 u105 105) u123 123),Z3823,Z802⟩,⟨(R u71 Z1171 71),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4056,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z361 71),Z1591,Z2784,(R u71 Z361 71)⟩,⟨(R Z646 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R Z646 u69 69)⟩,⟨(R Z915 u90 90),(R u37 Z2281 37),(R u3 Z3931 3),(R Z915 u90 90)⟩,⟨Z1222,Z2484,Z4105,Z1222⟩⟩,⟨⟨(R u26 Z459 26),Z1636,Z2834,(R u26 Z459 26)⟩,⟨Z700,(R (R Z2034 u8 8) u39 39),(R (R Z3263 u123 123) u125 125),Z700⟩,⟨(R u84 Z1016 84),Z2359,Z3964,(R u84 Z1016 84)⟩,⟨Z1341,(R (R (R Z2615 u35 35) u59 59) u179 179),Z4146,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1496 u89 89) u125 125),(R u84 Z2677 84),(R u65 Z68 65)⟩,⟨(R Z541 u67 67),Z1751,Z2906,(R Z541 u67 67)⟩,⟨Z787,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3613,Z787⟩,⟨Z1122,Z2414,Z4016,Z1122⟩⟩,⟨⟨Z285,Z1557,Z2755,Z285⟩,⟨Z595,Z1856,(R (R u122 (R Z2998 u90 90) 122) u124 124),Z595⟩,⟨(R u65 Z843 65),Z2254,(R u3 Z3895 3),(R u65 Z843 65)⟩,⟨Z1182,Z2466,Z4061,Z1182⟩⟩,⟨⟨(R u71 Z368 71),Z1597,Z2791,(R u71 Z368 71)⟩,⟨Z652,(R u101 Z1933 101),(R Z3208 u125 125),Z652⟩,⟨(R u84 Z950 84),(R (R Z2325 u105 105) u125 125),Z3941,(R u84 Z950 84)⟩,⟨(R u84 Z1226 84),(R u57 Z2490 57),Z4110,(R u84 Z1226 84)⟩⟩,⟨⟨Z477,Z1642,Z2841,Z477⟩,⟨Z704,Z2053,Z3298,Z704⟩,⟨(R u84 Z1021 84),Z2369,Z3972,(R u84 Z1021 84)⟩,⟨(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155),Z2639,Z4156,(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z87,Z1528,Z2685,Z87⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R Z1760 u97 97),Z2910,(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140)⟩,⟨Z794,(R Z2165 u105 105),Z3663,Z794⟩,⟨Z1126,(R Z2430 u103 103),Z4041,Z1126⟩⟩,⟨⟨Z293,Z1582,Z2766,Z293⟩,⟨Z599,Z1867,(R u57 Z3112 57),Z599⟩,⟨(R u26 Z882 26),Z2264,(R u3 Z3907 3),(R u26 Z882 26)⟩,⟨Z1210,Z2473,Z4070,Z1210⟩⟩,⟨⟨(R u65 Z415 65),Z1605,Z2795,(R u65 Z415 65)⟩,⟨Z687,(R u101 Z1938 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z687⟩,⟨(R Z969 u67 67),Z2341,Z3948,(R Z969 u67 67)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2560,Z4134,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R Z490 u90 90),Z1652,(R Z2858 u103 103),(R Z490 u90 90)⟩,⟨(R u71 Z740 71),Z2057,Z3305,(R u71 Z740 71)⟩,⟨Z1056,Z2375,Z3978,Z1056⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z4164,(R (R Z1390 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1426,(R u60 Z2652 60),(R u65 Z22 65)⟩,⟨Z525,Z1657,Z2888,Z525⟩,⟨(R u71 Z751 71),(R u57 Z2070 57),Z3318,(R u71 Z751 71)⟩,⟨(R Z1074 u69 69),Z2381,Z4005,(R Z1074 u69 69)⟩⟩,⟨⟨(R u84 Z183 84),Z1536,Z2700,(R u84 Z183 84)⟩,⟨Z576,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2926 57),Z576⟩,⟨Z799,(R (R (R (R (R Z2195 u11 11) u35 35) u44 44) u59 59) u171 171),Z3746,Z799⟩,⟨(R u71 Z1165 71),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4049,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1588,Z2780,(R u71 Z321 71)⟩,⟨Z632,(R u101 Z1891 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z632⟩,⟨(R u84 Z903 84),(R Z2275 u124 124),(R u3 Z3925 3),(R u84 Z903 84)⟩,⟨(R u84 Z1219 84),Z2479,Z4075,(R u84 Z1219 84)⟩⟩,⟨⟨(R u26 Z452 26),Z1633,Z2811,(R u26 Z452 26)⟩,⟨Z697,Z2011,(R (R Z3259 u123 123) u125 125),Z697⟩,⟨(R u84 Z1002 84),Z2348,Z3959,(R u84 Z1002 84)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u122 Z2587 122),Z4141,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1487,Z2659,(R u65 Z65 65)⟩,⟨Z535,(R (R Z1734 u2 2) u33 33),Z2900,Z535⟩,⟨Z777,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3472,Z777⟩,⟨Z1108,Z2409,Z4011,Z1108⟩⟩,⟨⟨(R u84 Z187 84),Z1546,(R u101 Z2742 101),(R u84 Z187 84)⟩,⟨Z585,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),(R u122 (R u121 Z2977 121) 122),Z585⟩,⟨Z803,(R (R Z2220 u105 105) u123 123),Z3854,Z803⟩,⟨(R u71 Z1172 71),Z2462,Z4057,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1592,Z2786,(R u71 Z362 71)⟩,⟨(R Z647 u69 69),(R u37 Z1907 37),(R u122 Z3195 122),(R Z647 u69 69)⟩,⟨(R u84 Z945 84),(R u101 Z2304 101),(R u3 Z3935 3),(R u84 Z945 84)⟩,⟨Z1223,Z2485,Z4106,Z1223⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1638,Z2836,(R (R Z462 u2 2) u9 9)⟩,⟨Z701,Z2049,Z3292,Z701⟩,⟨(R u84 Z1017 84),Z2365,Z3965,(R u84 Z1017 84)⟩,⟨(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),(R (R (R Z2616 u19 19) u59 59) u179 179),Z4149,(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1497 u125 125),Z2679,(R u65 Z69 65)⟩,⟨(R Z544 u67 67),Z1753,Z2907,(R Z544 u67 67)⟩,⟨Z788,Z2154,Z3632,Z788⟩,⟨Z1123,Z2418,Z4034,Z1123⟩⟩,⟨⟨Z287,Z1560,Z2758,Z287⟩,⟨Z596,Z1861,(R u57 Z3106 57),Z596⟩,⟨(R u65 Z849 65),Z2256,(R u3 Z3897 3),(R u65 Z849 65)⟩,⟨Z1197,Z2468,Z4063,Z1197⟩⟩,⟨⟨(R u71 Z369 71),Z1598,Z2792,(R u71 Z369 71)⟩,⟨Z682,(R u101 Z1934 101),Z3211,Z682⟩,⟨(R u84 Z952 84),Z2329,Z3943,(R u84 Z952 84)⟩,⟨(R u84 Z1227 84),Z2541,Z4112,(R u84 Z1227 84)⟩⟩,⟨⟨Z479,Z1644,(R Z2853 u103 103),Z479⟩,⟨(R u71 Z733 71),Z2054,Z3299,(R u71 Z733 71)⟩,⟨(R u84 Z1022 84),Z2370,Z3974,(R u84 Z1022 84)⟩,⟨Z1384,(R (R Z2641 u113 113) u123 123),Z4157,Z1384⟩⟩⟩,⟨⟨⟨Z178,Z1529,(R u84 Z2686 84),Z178⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),(R Z1761 u97 97),Z2911,(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨Z795,Z2170,Z3665,Z795⟩,⟨Z1127,(R Z2432 u103 103),Z4042,Z1127⟩⟩,⟨⟨(R Z295 u69 69),Z1583,Z2767,(R Z295 u69 69)⟩,⟨Z626,Z1868,(R u57 Z3116 57),Z626⟩,⟨(R u84 Z891 84),Z2267,(R u3 Z3909 3),(R u84 Z891 84)⟩,⟨Z1212,Z2475,Z4071,Z1212⟩⟩,⟨⟨(R u65 Z418 65),Z1606,Z2796,(R u65 Z418 65)⟩,⟨Z691,(R u101 Z1939 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z691⟩,⟨(R u84 Z997 84),Z2342,Z3951,(R u84 Z997 84)⟩,⟨(R u57 Z1248 57),(R (R Z2562 u58 58) u178 178),Z4135,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z491 u90 90),Z1653,Z2859,(R Z491 u90 90)⟩,⟨(R u71 Z742 71),(R Z2058 u103 103),Z3306,(R u71 Z742 71)⟩,⟨Z1058,Z2376,Z3979,Z1058⟩,⟨(R (R Z1391 u89 89) u123 123),Z2647,Z4167,(R (R Z1391 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u84 Z1428 84),Z2653,(R u65 Z31 65)⟩,⟨Z526,Z1658,Z2890,Z526⟩,⟨Z758,Z2117,Z3324,Z758⟩,⟨(R Z1075 u69 69),Z2382,Z4008,(R Z1075 u69 69)⟩⟩,⟨⟨(R u84 Z184 84),Z1540,(R u37 Z2703 37),(R u84 Z184 84)⟩,⟨Z577,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2927 57),Z577⟩,⟨Z800,(R (R Z2217 u105 105) u123 123),Z3752,Z800⟩,⟨(R u71 Z1167 71),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4050,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1589,Z2781,(R u71 Z330 71)⟩,⟨Z635,(R u101 Z1892 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z635⟩,⟨(R u84 Z906 84),Z2276,(R u3 Z3927 3),(R u84 Z906 84)⟩,⟨(R u84 Z1220 84),Z2482,Z4077,(R u84 Z1220 84)⟩⟩,⟨⟨Z453,Z1634,(R (R Z2829 u23 23) u39 39),Z453⟩,⟨Z698,Z2025,(R (R Z3260 u123 123) u125 125),Z698⟩,⟨(R u84 Z1004 84),Z2351,Z3961,(R u84 Z1004 84)⟩,⟨(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R Z2590 u113 113),Z4143,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1494 u89 89),(R u60 Z2661 60),(R u65 Z66 65)⟩,⟨Z538,(R (R Z1735 u2 2) u33 33),Z2901,Z538⟩,⟨(R (R Z780 u8 8) u15 15),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3548,(R (R Z780 u8 8) u15 15)⟩,⟨Z1112,Z2411,Z4013,Z1112⟩⟩,⟨⟨(R Z189 u67 67),(R Z1551 u90 90),(R (R Z2748 u113 113) u125 125),(R Z189 u67 67)⟩,⟨Z591,(R (R (R Z1844 u4 4) u44 44) u164 164),(R u122 (R u121 Z2978 121) 122),Z591⟩,⟨Z804,(R (R Z2222 u105 105) u123 123),Z3866,Z804⟩,⟨(R u71 Z1175 71),Z2463,Z4058,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z364 71),Z1594,Z2788,(R u71 Z364 71)⟩,⟨(R Z649 u69 69),(R u37 Z1910 37),(R u122 Z3197 122),(R Z649 u69 69)⟩,⟨(R u84 Z947 84),(R u101 Z2311 101),(R u3 Z3937 3),(R u84 Z947 84)⟩,⟨Z1224,Z2486,Z4108,Z1224⟩⟩,⟨⟨Z467,Z1639,Z2837,Z467⟩,⟨Z702,Z2050,Z3293,Z702⟩,⟨(R u84 Z1018 84),Z2366,Z3968,(R u84 Z1018 84)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R (R (R (R Z2618 u19 19) u35 35) u59 59) u179 179),Z4153,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1498 u89 89) u125 125),(R u84 Z2680 84),(R u65 Z70 65)⟩,⟨(R Z545 u67 67),Z1754,Z2908,(R Z545 u67 67)⟩,⟨Z790,(R u122 Z2155 122),Z3635,Z790⟩,⟨Z1124,Z2420,Z4035,Z1124⟩⟩,⟨⟨Z289,Z1580,Z2762,Z289⟩,⟨Z597,Z1865,(R u57 Z3110 57),Z597⟩,⟨(R (R Z859 u89 89) u113 113),Z2258,(R u3 Z3901 3),(R (R Z859 u89 89) u113 113)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z2470,Z4064,(R (R (R Z1205 u8 8) u20 20) u23 23)⟩⟩,⟨⟨(R u71 Z370 71),Z1600,Z2793,(R u71 Z370 71)⟩,⟨Z683,(R u101 Z1936 101),Z3231,Z683⟩,⟨Z958,Z2332,Z3944,Z958⟩,⟨Z1228,Z2548,Z4113,Z1228⟩⟩,⟨⟨Z481,Z1647,(R Z2855 u103 103),Z481⟩,⟨(R u71 Z736 71),Z2055,Z3300,(R u71 Z736 71)⟩,⟨Z1051,Z2371,Z3975,Z1051⟩,⟨(R Z1388 u89 89),(R (R Z2642 u113 113) u123 123),Z4158,(R Z1388 u89 89)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z1530,(R u84 Z2689 84),(R u84 Z179 84)⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),(R Z1763 u97 97),(R u57 Z2923 57),(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨Z796,(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171),Z3666,Z796⟩,⟨Z1128,(R Z2434 u103 103),Z4044,Z1128⟩⟩,⟨⟨(R Z296 u69 69),Z1584,Z2768,(R Z296 u69 69)⟩,⟨Z628,Z1869,(R u57 Z3118 57),Z628⟩,⟨(R u84 Z894 84),(R Z2270 u124 124),(R u3 Z3915 3),(R u84 Z894 84)⟩,⟨(R u84 Z1213 84),Z2476,Z4072,(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2799,(R u65 Z424 65)⟩,⟨Z693,(R u101 Z1940 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z693⟩,⟨(R u84 Z999 84),Z2343,Z3954,(R u84 Z999 84)⟩,⟨(R u26 Z1296 26),(R (R Z2563 u58 58) u178 178),Z4136,(R u26 Z1296 26)⟩⟩,⟨⟨(R Z492 u90 90),Z1654,Z2863,(R Z492 u90 90)⟩,⟨(R u71 Z745 71),(R Z2060 u103 103),Z3310,(R u71 Z745 71)⟩,⟨Z1064,Z2377,Z4000,Z1064⟩,⟨(R Z1392 u123 123),Z2648,(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u84 Z1437 84),(R u60 Z2655 60),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z529,Z1712,Z2897,Z529⟩,⟨Z771,Z2126,Z3415,Z771⟩,⟨Z1076,Z2388,Z4009,Z1076⟩⟩,⟨⟨Z185,Z1541,(R u101 Z2729 101),Z185⟩,⟨Z579,Z1818,(R u57 Z2928 57),Z579⟩,⟨Z801,(R Z2218 u105 105),Z3820,Z801⟩,⟨(R u71 Z1169 71),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4053,(R u71 Z1169 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1590,Z2783,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z644,(R u101 Z1901 101),(R (R (R Z3183 u30 30) u58 58) u190 190),Z644⟩,⟨Z909,(R u37 Z2278 37),(R u3 Z3929 3),Z909⟩,⟨(R u84 Z1221 84),Z2483,Z4078,(R u84 Z1221 84)⟩⟩,⟨⟨(R u26 Z456 26),Z1635,Z2833,(R u26 Z456 26)⟩,⟨Z699,Z2028,(R Z3262 u123 123),Z699⟩,⟨(R u84 Z1009 84),Z2358,Z3963,(R u84 Z1009 84)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2594,Z4145,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1495 u89 89) u125 125),(R u60 Z2664 60),(R u65 Z67 65)⟩,⟨(R Z540 u67 67),Z1749,Z2902,(R Z540 u67 67)⟩,⟨Z785,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3551,Z785⟩,⟨Z1119,Z2412,Z4015,Z1119⟩⟩,⟨⟨Z284,Z1553,Z2753,Z284⟩,⟨Z593,Z1851,(R u122 (R u121 Z2980 121) 122),Z593⟩,⟨(R u65 Z840 65),Z2253,Z3868,(R u65 Z840 65)⟩,⟨Z1177,Z2465,Z4059,Z1177⟩⟩,⟨⟨(R u71 Z365 71),Z1595,Z2790,(R u71 Z365 71)⟩,⟨(R Z651 u69 69),(R u37 Z1913 37),(R u122 Z3201 122),(R Z651 u69 69)⟩,⟨(R u84 Z948 84),(R u101 Z2317 101),Z3939,(R u84 Z948 84)⟩,⟨(R u84 Z1225 84),Z2487,Z4109,(R u84 Z1225 84)⟩⟩,⟨⟨Z470,Z1641,Z2839,Z470⟩,⟨Z703,Z2051,Z3294,Z703⟩,⟨(R u84 Z1020 84),Z2368,Z3971,(R u84 Z1020 84)⟩,⟨(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R Z2619 u19 19) u35 35) u59 59) u179 179),Z4154,(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1499 u89 89) u125 125),(R u84 Z2683 84),(R u65 Z71 65)⟩,⟨Z546,(R Z1759 u97 97),Z2909,Z546⟩,⟨Z791,Z2161,Z3661,Z791⟩,⟨Z1125,Z2421,Z4038,Z1125⟩⟩,⟨⟨Z290,Z1581,Z2764,Z290⟩,⟨Z598,Z1866,(R u57 Z3111 57),Z598⟩,⟨Z864,Z2262,(R u3 Z3905 3),Z864⟩,⟨(R u84 Z1209 84),Z2472,Z4067,(R u84 Z1209 84)⟩⟩,⟨⟨Z386,Z1603,Z2794,Z386⟩,⟨Z685,(R u101 Z1937 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z685⟩,⟨Z961,Z2335,Z3945,Z961⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2554,Z4132,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R Z489 u90 90),Z1650,(R Z2856 u103 103),(R Z489 u90 90)⟩,⟨(R u71 Z739 71),Z2056,Z3304,(R u71 Z739 71)⟩,⟨Z1054,Z2373,Z3976,Z1054⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z4163,(R (R Z1389 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z1534,(R u84 Z2692 84),(R u84 Z181 84)⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),Z1799,(R u57 Z2924 57),(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140)⟩,⟨Z797,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3670,Z797⟩,⟨(R u71 Z1158 71),Z2435,Z4046,(R u71 Z1158 71)⟩⟩,⟨⟨(R Z298 u69 69),Z1585,Z2770,(R Z298 u69 69)⟩,⟨Z629,Z1870,Z3158,Z629⟩,⟨Z897,(R Z2272 u124 124),(R u3 Z3921 3),Z897⟩,⟨(R u84 Z1215 84),Z2477,Z4073,(R u84 Z1215 84)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2800,(R (R Z436 u89 89) u105 105)⟩,⟨Z695,(R u101 Z1941 101),Z3257,Z695⟩,⟨(R u84 Z1000 84),Z2345,Z3956,(R u84 Z1000 84)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),Z4138,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z522,Z1655,(R (R Z2880 u64 64) u184 184),Z522⟩,⟨(R u71 Z746 71),(R Z2061 u103 103),(R Z3311 u124 124),(R u71 Z746 71)⟩,⟨(R Z1070 u69 69),Z2378,Z4001,(R Z1070 u69 69)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u60 Z2649 60),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2337979 ok2337979)
