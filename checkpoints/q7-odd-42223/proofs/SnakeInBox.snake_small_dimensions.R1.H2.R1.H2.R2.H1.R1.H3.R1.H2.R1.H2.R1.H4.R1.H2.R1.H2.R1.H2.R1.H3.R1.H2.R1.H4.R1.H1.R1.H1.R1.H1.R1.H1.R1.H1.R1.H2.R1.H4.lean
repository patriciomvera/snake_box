import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2375948 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 132507057823917) (lf 1161964990027055108) (lf 1161964990027055108)) (node (lf 1417261) (lf 69827176611934) (lf 1417261) (lf 1417261)) (node (lf 7315628109) (lf 1695768) (lf 7315628109) (lf 7315628109)) (node (lf 139103322218715) (lf 15033172047) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 647185) (lf 62129722499121) (lf 647185) (lf 647185)) (node (lf 3959840803) (lf 3326211) (lf 3959840803) (lf 3959840803)) (node (lf 62127843418185) (lf 14362001448) (lf 62127843418185) (lf 62127843418185)) (node (lf 53332622934048) (lf 16912449620) (lf 53332622934048) (lf 53332622934048))) (node (node (lf 2147688470) (lf 2048226) (lf 2147688470) (lf 2147688470)) (node (lf 55531042021381) (lf 3227973) (lf 55531042021381) (lf 55531042021381)) (node (lf 531476438915366982) (lf 138550008840236) (lf 531476438915366982) (lf 531476438915366982)) (node (lf 7248584772) (lf 138554572243056) (lf 7248584772) (lf 7248584772))) (node (node (lf 2214797329) (lf 16980599003) (lf 2214797329) (lf 2214797329)) (node (lf 8560262142083443769480) (lf 196615) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846135515) (lf 15033172035) (lf 16846135515) (lf 16846135515)) (lf 136905372803273))) (node (node (node (lf 581639) (lf 139104127590573) (lf 581639) (lf 581639)) (node (lf 15906250925) (lf 17249050873) (lf 15906250925) (lf 15906250925)) (node (lf 15906611405) (lf 15301640216) (lf 15906611405) (lf 15906611405)) (node (lf 138553499295948) (lf 16107044943) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 1687696) (lf 9445818464107210014928) (lf 1687696) (lf 1687696)) (node (lf 8389107771) (lf 3326221) (lf 8389107771) (lf 8389107771)) (node (lf 101553310987325458780586000) (lf 16643981352) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445746397716005191840) (lf 136353804124246) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 3959676955) (lf 17181909224) (lf 3959676955) (lf 3959676955)) (node (lf 13691846853) (lf 3195211) (lf 13691846853) (lf 13691846853)) (node (lf 14899929286) (lf 647226) (lf 14899929286) (lf 14899929286)) (lf 1908963)) (node (node (lf 15100813457) (lf 68727664902204) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519692063703106) (lf 688135) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 68725987057755) (lf 13422420040) (lf 68725987057755) (lf 68725987057755)) (lf 68726792478821))) (node (node (node (lf 40134926016521) (lf 69826572574827) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941189365801) (lf 17249018081) (lf 26941189365801) (lf 26941189365801)) (node (lf 647239) (lf 1032216) (lf 647239) (lf 647239)) (node (lf 69825498701855) (lf 16912449615) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 3288604689) (lf 9445818463007429755056) (lf 3288604689) (lf 3288604689)) (node (lf 17181311136) (lf 3260687) (lf 17181311136) (lf 17181311136)) (node (lf 132505178546321) (lf 109962706092076) (lf 132505178546321) (lf 132505178546321)) (node (lf 7181475939) (lf 131956428636256) (lf 7181475939) (lf 7181475939))) (node (node (lf 6241624097) (lf 8523849851) (lf 6241624097) (lf 6241624097)) (node (lf 14430052551) (lf 3211601) (lf 14430052551) (lf 14430052551)) (node (lf 136904298930377) (lf 15033172026) (lf 136904298930377) (lf 136904298930377)) (lf 16175145189)) (node (node (lf 393257) (lf 141304224768237) (lf 393257) (lf 393257)) (node (lf 1925339) (lf 16912449543) (lf 1925339) (lf 1925339)) (node (lf 53332555767885) (lf 125357748158536) (lf 53332555767885) (lf 53332555767885)) (lf 68727060930605))) (node (node (node (lf 1638537) (lf 1974385) (lf 1638537) (lf 1638537)) (node (lf 62125695639569) (lf 3187075) (lf 62125695639569) (lf 62125695639569)) (node (lf 1695943) (lf 13422362664) (lf 1695943) (lf 1695943)) (node (lf 105785658223678075989245982) (lf 15033172052) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 10805715085) (lf 811091) (lf 10805715085) (lf 10805715085)) (node (lf 811075) (lf 3277079) (lf 811075) (lf 811075)) (node (lf 50583239802948) (lf 123156845821996) (lf 50583239802948) (lf 50583239802948)) (node (lf 1876069) (lf 131956697071716) (lf 1876069) (lf 1876069))) (node (node (lf 6375596055) (lf 8523833435) (lf 6375596055) (lf 6375596055)) (node (lf 43985364631560) (lf 3285391) (lf 43985364631560) (lf 43985364631560)) (node (lf 6376087635) (lf 16912449594) (lf 6376087635) (lf 6376087635)) (lf 16175145161)) (node (node (lf 3221561352) (lf 139105000063196) (lf 3221561352) (lf 3221561352)) (node (lf 6241787981) (lf 475160) (lf 6241787981) (lf 6241787981)) (node (lf 6510321741) (lf 13422805064) (lf 6510321741) (lf 6510321741)) (lf 139104127639781)))) (node (node (node (node (lf 4630585349) (lf 139104396091597) (lf 4630585349) (lf 4630585349)) (node (lf 59927477755949) (lf 69827176546398) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832771277) (lf 688152) (lf 14832771277) (lf 14832771277)) (node (lf 139103322218701) (lf 15034081376) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 647199) (lf 62129789829200) (lf 647199) (lf 647199)) (node (lf 4501275802401721630746) (lf 3350935) (lf 4501275802401721630746) (lf 4501275802401721630746)) (node (lf 62128917192781) (lf 15033172008) (lf 62128917192781) (lf 62128917192781)) (node (lf 53332622835744) (lf 1032276) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 1677901832) (lf 8523817079) (lf 1677901832) (lf 1677901832)) (node (lf 97926090784102505085681668) (lf 3260741) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122060287959238) (lf 11543756844) (lf 122060287959238) (lf 122060287959238)) (node (lf 15906676963) (lf 16107159664) (lf 15906676963) (lf 15906676963))) (node (node (lf 6509830169) (lf 2072701) (lf 6509830169) (lf 6509830169)) (node (lf 647245) (lf 327687) (lf 647245) (lf 647245)) (node (lf 137453853442267) (lf 15301640259) (lf 137453853442267) (lf 137453853442267)) (lf 16040960235))) (node (node (node (lf 1122313) (lf 139104127393965) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907596) (lf 17249050865) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832738445) (lf 16107044888) (lf 14832738445) (lf 14832738445)) (node (lf 1826911) (lf 16107823216) (lf 1826911) (lf 1826911))) (node (node (lf 1187857) (lf 8892402629997261095088) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 3162383) (lf 8389107757) (lf 8389107757)) (node (lf 101553901283135817486237712) (lf 16912449576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445746397716005126304) (lf 138552827412566) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 6107389979) (lf 17181909208) (lf 6107389979) (lf 6107389979)) (node (lf 15302492357) (lf 3244363) (lf 15302492357) (lf 15302492357)) (node (lf 123709622509769) (lf 1695802) (lf 123709622509769) (lf 123709622509769)) (lf 1908935)) (node (node (lf 15033704592) (lf 68727664771132) (lf 15033704592) (lf 15033704592)) (node (lf 1794253) (lf 15033171975) (lf 1794253) (lf 1794253)) (node (lf 6510321755) (lf 13893173320) (lf 6510321755) (lf 6510321755)) (lf 68726792478765))) (node (node (node (lf 40134926082057) (lf 69826572574767) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695688745) (lf 17248952545) (lf 62125695688745) (lf 62125695688745)) (node (lf 778319) (lf 11543085096) (lf 778319) (lf 778319)) (node (lf 69825364451415) (lf 16913129596) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 5436088337) (lf 1007735) (lf 5436088337) (lf 5436088337)) (node (lf 565315) (lf 3326223) (lf 565315) (lf 565315)) (node (lf 132506252353681) (lf 13892943916) (lf 132506252353681) (lf 132506252353681)) (node (lf 6778806307) (lf 136354475212896) (lf 6778806307) (lf 6778806307))) (node (node (lf 50579682574348) (lf 8389615723) (lf 50579682574348) (lf 50579682574348)) (node (lf 117661570236615) (lf 3342673) (lf 117661570236615) (lf 117661570236615)) (node (lf 123159866687688) (lf 15301640250) (lf 123159866687688) (lf 123159866687688)) (lf 16712016101)) (node (node (lf 3221561352) (lf 139105067180253) (lf 3221561352) (lf 3221561352)) (node (lf 128657491869900) (lf 1032199) (lf 128657491869900) (lf 128657491869900)) (node (lf 68725987057749) (lf 131954818023496) (lf 68725987057749) (lf 68725987057749)) (lf 68726792429645))) (node (node (node (lf 9887797121270329483268) (lf 62129856946257) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879686289) (lf 3195139) (lf 11879686289) (lf 11879686289)) (node (lf 1827023) (lf 647208) (lf 1827023) (lf 1827023)) (node (lf 123160269373646) (lf 15301640276) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 14026940557) (lf 679987) (lf 14026940557) (lf 14026940557)) (node (lf 1613893) (lf 3195163) (lf 1613893) (lf 1613893)) (node (lf 6174711890) (lf 125355869110316) (lf 6174711890) (lf 6174711890)) (node (lf 59380406698052) (lf 138553766936676) (lf 59380406698052) (lf 59380406698052))) (node (node (lf 1318945) (lf 8523833403) (lf 1318945) (lf 1318945)) (node (lf 43985364615176) (lf 3252619) (lf 43985364615176) (lf 43985364615176)) (node (lf 6376087579) (lf 1032250) (lf 6376087579) (lf 6376087579)) (lf 16712016073)) (node (node (lf 32438613270563) (lf 140754468831452) (lf 32438613270563) (lf 32438613270563)) (node (lf 7315529805) (lf 548888) (lf 7315529805) (lf 7315529805)) (node (lf 8389402717) (lf 688207) (lf 8389402717) (lf 8389402717)) (lf 139104127639725)))) (node (node (node (node (lf 73735) (lf 139104396091565) (lf 73735) (lf 73735)) (node (lf 270242368941539340) (lf 69826908110942) (lf 270242368941539340) (lf 270242368941539340)) (node (lf 15906513101) (lf 14362001432) (lf 15906513101) (lf 15906513101)) (node (lf 123160135155916) (lf 15301640271) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 647215) (lf 62129789829168) (lf 647215) (lf 647215)) (node (lf 4094124077) (lf 3178761) (lf 4094124077) (lf 4094124077)) (node (lf 62128917192777) (lf 15301640232) (lf 62128917192777) (lf 62128917192777)) (node (lf 53332488618016) (lf 123159664394326) (lf 53332488618016) (lf 53332488618016))) (node (node (lf 17593863946248) (lf 8523800663) (lf 17593863946248) (lf 17593863946248)) (node (lf 97926681079912863791333380) (lf 3227975) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14899937495) (lf 548922) (lf 14899937495) (lf 14899937495)) (node (lf 15906709733) (lf 138555109113976) (lf 15906709733) (lf 15906709733))) (node (node (lf 6509830161) (lf 68726792364093) (lf 6509830161) (lf 6509830161)) (node (lf 745551) (lf 475143) (lf 745551) (lf 745551)) (node (lf 1810525) (lf 16912449603) (lf 1810525) (lf 1810525)) (lf 1941613))) (node (node (node (lf 22541666164741) (lf 8855504637150434525356) (lf 22541666164741) (lf 22541666164741)) (node (lf 7449485359) (lf 17249050849) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 16643981336) (lf 1695823) (lf 1695823)) (node (lf 69825498701915) (lf 16643981391) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 3288473609) (lf 9445818464107209818288) (lf 3288473609) (lf 3288473609)) (node (lf 2105521) (lf 3211535) (lf 2105521) (lf 2105521)) (node (lf 132506252353741) (lf 1032232) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445746396616225063072) (lf 14362329174) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1270064576834289691) (lf 16712007896) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1630279) (lf 3342667) (lf 1630279) (lf 1630279)) (node (lf 136904298930391) (lf 688186) (lf 136904298930391) (lf 136904298930391)) (lf 1859783)) (node (node (lf 1876141) (lf 563017030879117372) (lf 1876141) (lf 1876141)) (node (lf 1925325) (lf 15301640199) (lf 1925325) (lf 1925325)) (node (lf 68725718605909) (lf 13422461000) (lf 68725718605909) (lf 68725718605909)) (lf 68727060930661))) (node (node (node (lf 79791760605864921497911300) (lf 69826438324271) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695672361) (lf 1157563659344281824) (lf 62125695672361) (lf 62125695672361)) (node (lf 909391) (lf 475176) (lf 909391) (lf 909391)) (node (lf 69825364418591) (lf 1032271) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 5436219409) (lf 1007715) (lf 5436219409) (lf 5436219409)) (node (lf 581699) (lf 3211543) (lf 581699) (lf 581699)) (node (lf 5839167571) (lf 11543412780) (lf 5839167571) (lf 5839167571)) (node (lf 1876195) (lf 138553498501216) (lf 1876195) (lf 1876195))) (node (node (lf 2214846487) (lf 8389615707) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 3277151) (lf 1646665) (lf 1646665)) (node (lf 1794139) (lf 16107044922) (lf 1794139) (lf 1794139)) (lf 15638241481)) (node (node (lf 335880) (lf 140754468946156) (lf 335880) (lf 335880)) (node (lf 1679437) (lf 327704) (lf 1679437) (lf 1679437)) (node (lf 6510321749) (lf 136352864600136) (lf 6510321749) (lf 6510321749)) (lf 68726792429613))) (node (node (node (lf 112711552868493) (lf 62129856946225) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 3227907) (lf 16174686381) (lf 16174686381)) (node (lf 1958095) (lf 1695784) (lf 1958095) (lf 1958095)) (node (lf 1843297) (lf 16107044948) (lf 1843297) (lf 1843297))) (node (node (lf 7674638256168252833928) (lf 549504032302579762) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 55531042054213) (lf 3350935) (lf 55531042054213) (lf 55531042054213)) (node (lf 5704925252) (lf 131952938975276) (lf 5704925252) (lf 5704925252)) (node (lf 7248584802) (lf 15301853284) (lf 7248584802) (lf 7248584802))) (node (node (lf 2214846489) (lf 8255135803) (lf 2214846489) (lf 2214846489)) (node (lf 8560262142083443769540) (lf 3187075) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 4501428942933745877018) (lf 1695811) (lf 4501428942933745877018) (lf 4501428942933745877018)) (lf 132506789388489)) (node (node (lf 58826892337187) (lf 572024230805094494) (lf 58826892337187) (lf 58826892337187)) (node (lf 6241755205) (lf 13422362648) (lf 6241755205) (lf 6241755205)) (node (lf 68725718556749) (lf 1695828) (lf 68725718556749) (lf 68725718556749)) (lf 139104396091621)))) (node (node (node (node (lf 188423) (lf 139104127590605) (lf 188423) (lf 188423)) (node (lf 486421748326441002) (lf 141304224751841) (lf 486421748326441002) (lf 486421748326441002)) (node (lf 14832738501) (lf 15033171992) (lf 14832738501) (lf 14832738501)) (node (lf 138553499295962) (lf 15302516836) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 9961593105864873607174) (lf 62129655382064) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 68723570860077) (lf 3195149) (lf 68723570860077) (lf 68723570860077)) (node (lf 62128917192721) (lf 16107044904) (lf 62128917192721) (lf 62128917192721)) (node (lf 123709890961569) (lf 125358687682646) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 2147688456) (lf 2039929) (lf 2147688456) (lf 2147688456)) (node (lf 125907840344261) (lf 3162443) (lf 125907840344261) (lf 125907840344261)) (node (lf 14497276102) (lf 13422362682) (lf 14497276102) (lf 14497276102)) (node (lf 1062977070778040516) (lf 16912466044) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 53328528744465) (lf 68727664902236) (lf 53328528744465) (lf 53328528744465)) (node (lf 876623) (lf 1695751) (lf 876623) (lf 876623)) (node (lf 53332555817045) (lf 1032259) (lf 53332555817045) (lf 53332555817045)) (lf 62129722712165))) (node (node (node (lf 22541666230281) (lf 1957999) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450033) (lf 17249018097) (lf 1450033) (lf 1450033)) (node (lf 663631) (lf 16912449560) (lf 663631) (lf 663631)) (node (lf 69825498701911) (lf 16644694136) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 5435957257) (lf 9445818464106941382832) (lf 5435957257) (lf 5435957257)) (node (lf 2105505) (lf 3244303) (lf 2105505) (lf 2105505)) (node (lf 132506252353737) (lf 11543199788) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859683) (lf 125359358771296) (lf 1859683) (lf 1859683))) (node (node (lf 2214813709) (lf 2056315) (lf 2214813709) (lf 2214813709)) (node (lf 12027628456416746422278) (lf 3178833) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136903762043081) (lf 14362001466) (lf 136903762043081) (lf 136903762043081)) (lf 130857454813382)) (node (node (lf 1867948) (lf 68726725247036) (lf 1867948) (lf 1867948)) (node (lf 1794255) (lf 16107044871) (lf 1794255) (lf 1794255)) (node (lf 6241869909) (lf 123158724870216) (lf 6241869909) (lf 6241869909)) (lf 62129722662957))) (node (node (node (lf 1179785) (lf 131957436268750) (lf 1179785) (lf 1179785)) (node (lf 62125695672337) (lf 3162371) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712335) (lf 548904) (lf 1712335) (lf 1712335)) (node (lf 105784551419033653416149022) (lf 1695870) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 9731940489) (lf 1007699) (lf 9731940489) (lf 9731940489)) (node (lf 680003) (lf 3227927) (lf 680003) (lf 680003)) (node (lf 6107603027) (lf 117659287601196) (lf 6107603027) (lf 6107603027)) (node (lf 1925347) (lf 15033417824) (lf 1925347) (lf 1925347))) (node (node (lf 6375612447) (lf 8389615675) (lf 6375612447) (lf 6375612447)) (node (lf 43985364631620) (lf 3342687) (lf 43985364631620) (lf 43985364631620)) (node (lf 6376104027) (lf 16643981370) (lf 6376104027) (lf 6376104027)) (lf 16712081641)) (node (node (lf 3221561352) (lf 140754468946140) (lf 3221561352) (lf 3221561352)) (node (lf 5436448837) (lf 11543085080) (lf 5436448837) (lf 5436448837)) (node (lf 68725987057741) (lf 138551887888456) (lf 68725987057741) (lf 68725987057741)) (lf 139104396091627))) (node (node (node (lf 13691617421) (lf 62129856716849) (lf 13691617421) (lf 13691617421)) (node (lf 16174686353) (lf 3252619) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 688168) (lf 1712209) (lf 1712209)) (node (lf 53332622934096) (lf 16643981396) (lf 53332622934096) (lf 53332622934096))) (node (node (lf 1252047977422446598) (lf 2056419) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 55531042086981) (lf 3178821) (lf 55531042086981) (lf 55531042086981)) (node (lf 6174711876) (lf 136350985551916) (lf 6174711876) (lf 6174711876)) (node (lf 6778798148) (lf 136355548954736) (lf 6778798148) (lf 6778798148))) (node (node (lf 53328528793625) (lf 16980599019) (lf 53328528793625) (lf 53328528793625)) (node (lf 8560226109437932765320) (lf 3219847) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 14967087323) (lf 688195) (lf 14967087323) (lf 14967087323)) (lf 136904835899593)) (node (node (lf 1917099) (lf 69827176611950) (lf 1917099) (lf 1917099)) (node (lf 7315497029) (lf 647192) (lf 7315497029) (lf 7315497029)) (node (lf 8389369941) (lf 14362992726) (lf 8389369941) (lf 8389369941)) (lf 132507057823949)))))
set_option maxRecDepth 65536 in
private def p2375948 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e609181790349 0xd4c1a680bd0271 0x60c07943c9868e 0xa7c14e43cb8302) (w 0x1fc045429d8002 0xf360bd81a0853f 0xa8e01382a30565 0x5415582dd0549)) (q (w 0x5fc1354015804e 0xace0f28274854b 0x6821e7c20701e5 0x74c12443d1831e) (w 0xab416f82c887a7 0xf3a1eac02701d2 0xb7c15d43cf83f2 0xf5e0ba813e8577))) (q (q (w 0xd621ecc1350279 0x9aa1edc0ab014a 0x3440a343dd84ae 0xf7e13080f2828f) (w 0x63c14043e184be 0xb2616480e887c7 0xa0a1f2c0d10291 0xf7a119c2850466)) (q (w 0x9ec13b81f70406 0xa1612882688507 0xa6614c82c701d1 0xa2163c20301e5) (w 0x7b413443df813e 0x9d408383e087cf 0x8d413442838506 0x97c1e543e9837a)))) (q (q (q (w 0x6f21e5c27b04ea 0x9ea1f5c26d046a 0x4c02343ed8512 0x4fa1f8c06307df) (w 0x2f41ec43f3817a 0x6fc11c813c87eb 0xfe60ba83f287ef 0x1e21fdc0bd0381)) (q (w 0xb2c07443fd8026 0xffe05e83f68597 0xc42200c1250349 0xf2c1db832d07e2) (w 0xf841ff83bd040e 0x4c18843cb872e 0x1b41a1809500f2 0xef414583c3065a))) (q (q (w 0x1c21e5c3cb07fe 0xf0c1a18403812a 0x31c0e381dd00da 0xe5c1f0823f040e) (w 0x4ea1e5c3cb06f2 0x40c13d4405826a 0xa241244105820a 0x42e085829e880f)) (q (w 0x97c037820b04f6 0x1c4047839707c2 0x8e40de44098796 0x5d40d2813b0442) (w 0xf0c1db831100c6 0x1c4204828b051a 0x922110c3cb077a 0x88419643cb83b6))))) (q (q (q (q (w 0x53c0ed824c8443 0x102e11083a28813 0x692156c2ad004d 0x26c014440d80c6) (w 0x10460a6824a881f 0x4ea06dc12501b5 0x79413c4413846e 0x3a616680e8882b)) (q (w 0x95c166c17b04d5 0xb0616d82c0882f 0xa5e16e82970001 0x51220cc2510501) (w 0x94413541458316 0x62407581868837 0x61e0da81ce81d7 0x8ba0c4c2370271))) (q (q (w 0x37220ec11d022e 0x50a081c1070206 0x78c079414382be 0x8be11782310212) (w 0xf52158c2d90561 0x99a20fc1950326 0x5cc133442184a2 0xa6e14d80008847)) (q (w 0xdfa158c2b1004d 0x47410b44258292 0x66e08d819a842f 0x4a201fc007007d) (w 0x240674129821e 0x30e05980c28013 0x662067c113032d 0x2cc06241978226)))) (q (q (q (w 0x4ae087812a818b 0x8ba00ac0050029 0xa840004199883a 0x8be15780268003) (w 0x9e16e82ab004d 0xa6a150c2df054d 0xb7c164429b85be 0xaae16d82c4854f)) (q (w 0xb0a157c2db056d 0xaf415442b785b2 0x615e80008553 0x2608880b50011) (w 0x8f205ac11901a5 0x71403740d38366 0xb0e0c581a0857b 0x97c130820b01e5))) (q (q (w 0xdda162c27704f6 0x922164c3ab029e 0x48c1ea42d983ae 0xb761a582c485b7) (w 0x22613d80890161 0xb7e0078067008d 0x10760c6819107a9 0x9ea213c38f0589)) (q (w 0x9141f14429840a 0x10ae10882a687c7 0x9ea216c22104ed 0x92404482bd857a) (w 0x85c0e740898512 0x10be12d83e2842f 0xaf2218c1750275 0x3ca15ec24905ba)))))) (q (q (q (q (q (w 0x416944338716 0x4ac14c82ce85a7 0x33410781ce886b 0x1c0028042819b) (w 0x10de0b7813a841f 0x9da21cc40f0161 0x7e413c443b8816 0xb0c0b1443d84be)) (q (w 0x9e40fd820b01e6 0xa7a0b1c3b3071e 0x2b401482c3803a 0x97c130827101e6) (w 0xe3c031817502c6 0x902056c28d0766 0x58e13c806f0386 0x31e06381d5038d))) (q (q (w 0x1bc06383fd06e9 0x97c130827101e6 0xcfc04a8163047e 0xe7c14583bf015a) (w 0x1ba056c38f061a 0x3cc13d8427040e 0x9dc12f838f04c2 0x79c11240ad815a)) (q (w 0x59c09d40c78422 0x6c40de4163826e 0x87c119416783ce 0x22405641c38346) (w 0xf8c20483aa815b 0x2f406d421f84b6 0xdda06dc3770026 0x18c0ba821f0802)))) (q (q (q (w 0xf1c1878291076a 0x36e10f80da8467 0x5341bb83f50755 0x36e06d83b502a2) (w 0x92c06d83d30775 0xe84119830f078e 0xa3c16c40db86b2 0xf1406d83c1043f)) (q (w 0x97c13c40ad815a 0x8ce18e80f281b7 0x2b419580890651 0x2b60b880c48113) (w 0x704138c0bf054d 0x9c41fb42d982ce 0x84c13f427182ce 0x48c21543e384b6))) (q (q (w 0xa02215c227044a 0xfa21fc25b0322 0xb7c220c2b10572 0x44c13e44438082) (w 0x15c1404445822a 0x111e07e80c480af 0x112612d80590501 0x4ea225c16304e1)) (q (w 0x1020abc13702ae 0x113612d80570892 0xf0a227c20904f1 0xfc02144518516) (w 0x2b41ec4453801a 0xab42258443080a 0xfbc1078027057e 0x4f2056c047001a))))) (q (q (q (q (w 0x2b2221c0b70166 0x96c22280ad80c6 0x90c1f18443089a 0x6cc09b823c88ab) (w 0x21211ec44304e2 0x25403d80a3009e 0x8f41d7806d0672 0xa6c0068074809f)) (q (w 0x110c12d8445009e 0x4dc13883ae809f 0x14419c813b00da 0x96c222804f014a) (w 0xce2027c28d0886 0x1e41d7809500da 0x4f414d800d0182 0xa34027823b0142))) (q (q (w 0x55c0ae404f8886 0x12e09b804b02de 0x83c1f1804f0559 0x90c226825b088a) (w 0xf6411e8446809f 0x110c01f829b080a 0xae401382bf055a 0x28414d40518562)) (q (w 0xfbc023800d00a2 0xab422a804f0082 0x83c12d844507c6 0x13e1218443089a) (w 0x4d40c780090281 0xaac15882b9007e 0x2612d8445045e 0x5c41eb80f70349)))) (q (q (q (w 0x110c01f82b5054e 0x9fc217821502c6 0x18c1f780410012 0x1134107825b088a) (w 0xa2c1d840098486 0x13c0048051851a 0x11c01880768013 0x260048031801e)) (q (w 0x13e09d80fd0279 0x1de0918171033d 0x114c1f880c507ad 0x10c409a819700ee) (w 0xafc221844b02c6 0xae416a82ad004e 0xa9a013c20f0562 0x24c038407b809e))) (q (q (w 0x28e0068078810b 0x9a052c0ff027d 0x9e1ca8451010a 0xafc05080d30189) (w 0x607482990002 0x10402c81750341 0x11a013c02700be 0x3dc09f4085801a)) (q (w 0xa341db40a181f2 0x34a013c02701a7 0x224004802705be 0xce403683ae8013) (w 0x10ac09382ac804f 0x1940d240d3844e 0x9fc108821b083a 0xbec06980ff0502))))))) (q (q (q (q (q (q (w 0xf8c12d82ff05c2 0x1b41844065887e 0x26417b82ad0896 0xf5c0ba8065012a) (w 0xf8c17f82e105f6 0xa2c1858163087e 0xc4414683070486 0x3e618083e080cb)) (q (w 0x26044800900c9 0x3cc10880f50839 0x97c130827f0502 0x79413c8065849e) (w 0xd14172834b01a6 0x93c20a40ff8692 0x3120aec27f044a 0x3409e82c1037a))) (q (q (w 0x8d411b821b0596 0x68c03b83ef008e 0x3fc0c8805f0502 0xd140ae82110426) (w 0x90c0b182df0692 0x82416c835280ef 0xcbc1a4834503ca 0xd2c03240ff812a)) (q (w 0x1961a4834505ca 0xab40c8805f0385 0x24c032827901fe 0xd541a482e500ee) (w 0x90c0b182df0516 0xbe4146835106b6 0x2b2004c0890012 0x96c22280310886)))) (q (q (q (w 0x17e12183e3089a 0x33c108813500f5 0x1114140827f02ae 0xab402f80658886) (w 0xf8c01882a305ae 0x96c222844d041e 0xb1a02fc42d0486 0x10ca03bc3b9070e)) (q (w 0x203dc1fd040e 0x2fc06082390362 0x12c1ff83f7037a 0x97c130807b00ee) (w 0x111413d827703ca 0x90c221820f04b6 0x33e048807080ef 0x17e02f80770859))) (q (q (w 0x80c197840306a9 0x984079827b05ba 0x17c1a5827704be 0xc1a02fc0090112) (w 0xa040c5841d0356 0x89c03c8105005e 0xbec10c8095041a 0x79412d82ff05c2)) (q (w 0x33c13b825f04f6 0x31c18082c505ee 0x81c1858309012a 0xbdc07c80f50406) (w 0x90c1808277058a 0x17c17c842d04f6 0x3ca004c0890012 0x48c206405f86fa))))) (q (q (q (q (w 0x59c0e080e901fa 0x55406980990546 0xa341cc843f00be 0x82c0fd839d07c6) (w 0xdec1af82e9040a 0x1de1d1824303ca 0x49c06182c1045d 0x89c1fe80a30246)) (q (w 0xe641ce843f012a 0x33c0e0828d0516 0xdec1748077066a 0x1de0f283a30486) (w 0xe641f1843f01a5 0x17c04a8155051a 0x7f41038335073a 0x1dc1cd843d0412))) (q (q (w 0xdec1af82e903ca 0xa0203bc3a30486 0x1c40b38099083a 0x96c1bd835f05d2) (w 0xe6a063c24307c6 0xe6406380cf80da 0x17c07a834d051a 0x3fe13c825f04c2)) (q (w 0xe8c07f84030669 0x3fc145839c81ff 0xa0203bc34d00ee 0x31c1cc81ab0316) (w 0x3d408282070736 0x9dc12f826100be 0x10ec12d824304f6 0x3fe1308276818f)))) (q (q (q (w 0xe7410181f700be 0xc0c03b827b018e 0x260448009069a 0xa5203bc2d30251) (w 0x31e10c8247033a 0xac415682d500c9 0xf1c121825b089a 0x1c40498099018e)) (q (w 0x24e1ac839105e2 0x2661e382430899 0x2418780930741 0x90c1e340938112) (w 0x4f614983b4818f 0xae401f80630081 0x9fc217808d0562 0xb7c06383c704b6))) (q (q (w 0xf041c882f1027a 0xc3c04c830f00e2 0x22400483590126 0xc41b280ac811b) (w 0x19412183e30722 0xac416a82ad04b6 0xbc412183e30062 0x52c1bb40658722)) (q (w 0x65400981a90756 0xa041da80450316 0x194224843f00ae 0xf041e3824304b6) (w 0x2c2022c30f0742 0x1141c9805787be 0x234044800906b2 0xc1ec803e8013)))))) (q (q (q (q (q (w 0x1041178015055e 0x18c12183e3008e 0x90c21f82e30636 0x63c1f283208007) (w 0x49c03381a30316 0x1002001c3190006 0xc00ac06302ea 0xc9c146832d0646)) (q (w 0xcac14582f50656 0x10b418f4003863e 0x10fc04b80d2808b 0x6ac191818d083a) (w 0xa0413f818b0422 0x3d4082820b0626 0x97c13081e50466 0xb8c18d827704f6))) (q (q (w 0x90c1f1825b062e 0x116001832b008a 0x80c0fb82610465 0x114193827b04ee) (w 0x2418a80030656 0xbb41ea40038112 0x6f2022c38506c6 0x45411140658366)) (q (w 0xb3c0944089821e 0x4fc00680c4811b 0x312049c3ef008e 0x2cc09c40978146) (w 0x44c0cf4099816e 0x2a415240ad821e 0x33c19a40b784ae 0x2a413481f103da)))) (q (q (q (w 0x31e0018257016e 0xb32067c1370271 0xe7414983990152 0xc12b80c7016e) (w 0x34e06083f6818f 0x4160bf841304cd 0xd4c094c06d065d 0x55e0f681f1027b)) (q (w 0xc40b184350349 0x7a40f983f100c6 0x5761328349068a 0xb2c16080c5027d) (w 0x1e4006801302c6 0xd1409e81eb0106 0x57405282650692 0x55c1aa829306a2))) (q (q (w 0x412041c10504ca 0x5cc20d40a582ae 0xd54149835106b6 0xd340018083014a) (w 0x9aa041c0c705f2 0x6cc14e40a58152 0x5fc00140c58596 0x2960018257014a)) (q (w 0x29c063c4390669 0x4f61be825704d2 0x4f41be81f1018d 0xe741be8056818f) (w 0x20c00180a5018e 0x15402c81a0814b 0x4f61a58438818f 0x62c1ad82430831))))) (q (q (q (q (w 0x5cc08f83510356 0x7c404a8267044e 0x57402b835482bb 0xd341a5813d065e) (w 0x4f4128835a827b 0x20e05280830006 0x6b2052c17f04dd 0xde41d6812f0296)) (q (w 0x5cc135413d876e 0x5be0bf841a82bb 0x2c20cac1ed0845 0x33413e41a3813a) (w 0xb22066c2450282 0x77c1dd840507e6 0x5060d2812506ee 0x78419583f106ed))) (q (q (w 0x5d403181408353 0x5061da81a90782 0x4d41d581450341 0x50403181750862) (w 0x10441d54141876a 0x76c1bb80bd07b2 0x74c1dd41458282 0x5060a08291028a)) (q (w 0x6040a2c34b079d 0x9ea0d4c27704ea 0x97c0a280f30306 0x5161a581a904c2) (w 0x71a0d4c2870491 0x7f413a8283047e 0x59409a83c88357 0xaf41438411069e)))) (q (q (q (w 0xd34143814503b6 0xfc41a841458352 0x92c0a78347028a 0x6a617c83150512) (w 0x6ce06a81530495 0x6a40d981db068d 0x51620381450512 0xb6a0d4c1e50379)) (q (w 0x6dc1204127824e 0x32606481c68367 0x106a0dbc23504cd 0x7c409441c382f6) (w 0x5140ca83588253 0xd4c094826683d7 0x5cc1ad825103d6 0x5141ac829106a2))) (q (q (w 0xa3c1aa4129869a 0x55c1ac41298252 0x18c1e64157828a 0x84c10883d483d7) (w 0x83e0b98404841b 0xd620dbc1b70375 0xd340ab8145014a 0xcbc0a283590156)) (q (w 0xd32109c35500da 0x84c1a9815707f6 0x83c1a7415786aa 0x5440a78351069a) (w 0x5141ac8157068e 0xfca0a2c1290496 0x75c0a2415782e6 0x35a094c1290492)))))))) (q (q (q (q (q (q (q (w 0x57c0cd40d7817a 0xb40178226828b 0xbe0d880c4805b 0x3160b5818d0341) (w 0x10120b5c0a906b5 0x7b421041b182fe 0x1360ad804c83af 0x6120adc2890741)) (q (w 0x7c414240f181e2 0x18c0bd81a4841f 0x3c2092c1250427 0x5fc13640f181da) (w 0x3b40f180c8842b 0x3260da81cf042e 0x3ca0f1c1f904e9 0x7ec13a4217872e))) (q (q (w 0x8d61448276845f 0x3ca094c12906ad 0xa2c214423b8666 0x1ee0fc807a847b) (w 0x12a0fcc0a9082d 0x44c20f404b84ba 0x49e0878126848b 0x2106c1150419)) (q (w 0x86c0cf40018166 0x63612c818d04fa 0x42613a810904ed 0x232045c1a90115) (w 0x2ac142408d8532 0x46408e8186833f 0x6a6211837c830f 0xe4c1cb819f0665)))) (q (q (q (w 0x3bc03dc20100f6 0x6f210dc1e50716 0x86c1c381cf035e 0x73e0f28119023a) (w 0x7641b583fb06f9 0xe1c1c581cf03ca 0xe2c07781e500f6 0x7741fe836a80f7)) (q (w 0x23c0cf81f5070e 0x3be04e8333072e 0x73e1be84050849 0xe4c13d821b82ca) (w 0xc0408c811b01de 0x1ec08e8293045a 0x522077c38b022e 0x9ea116c1190236))) (q (q (w 0x6841c981650516 0x18c03d838b03d6 0x8b41bf8397031e 0xc7418080ef0706) (w 0x474145822881df 0x3bc03d838b022e 0x3bc149822883d7 0x1ec1c58117023a)) (q (w 0x5ec055841a8453 0xe4c1998397045b 0x8ac114809d0706 0x45c03d838b01de) (w 0x61a03dc1eb023a 0xfd41be40ef83a6 0xdfc1b580ef070e 0x45e125841102a2))))) (q (q (q (q (w 0x45c1c183f106d5 0x45e180824903b6 0x1b41c381ed0351 0x944148838300f6) (w 0x45c1cb82890726 0x45c077806e822f 0x5e4106827e81df 0xb9c21f8063018a)) (q (w 0x45e12d807b06ba 0xe0c146821b04ed 0x46408d8031022e 0xe4c1cb82430696) (w 0x45e18080ef071e 0x12c02781670001 0x1b409a83d9070e 0x524199837f06fa))) (q (q (w 0x1d404a8013001a 0x464086811b00e2 0x90c127834b05ce 0x1ec08b83970602) (w 0x414000c0ef071e 0x1c60f88268801b 0x3be0008285072d 0xccc0f6806d070d)) (q (w 0x403d80ef03e2 0x994006837c80f7 0x46c0e7807b0002 0x37a000c31d0232) (w 0x4014400d8176 0x1ee00083de8053 0x3ca077c001081d 0x421c40f38002)))) (q (q (q (w 0x15e0008056821b 0xfa000c0010355 0x4c40cc4117856a 0x81c0794119813e) (w 0x4760fd80f28237 0x97c0d941318672 0x3260e980c8830f 0x7020ccc1c504e9)) (q (w 0x4fa07ec0fd0202 0x80c13d4101817e 0x6ae0b981d68353 0x99a0d9c1f304cd) (w 0x1c22041cf83d2 0x47608e8330800f 0x6ca0f4c26101e5 0x2e401741b382fa))) (q (q (w 0x7ae1458000805f 0x2cc05c81bf06c5 0x6ee0f981ba8173 0x33a101c18b0291) (w 0xbc0df40cf82da 0x9d2067c0cf037f 0x4dc09d41fd83fa 0x86e0ba84048277)) (q (w 0x32114c1650809 0x7dc1d8400b8016 0x5c4080400d81e6 0xcc4105811c8203) (w 0x4fc0058046823b 0x5c60f6839a8017 0xcfa0ffc1ff0461 0xa2413a422b8512)))))) (q (q (q (q (q (w 0x8d6205823484bb 0x9ba0e7c253039d 0x94e0bd81f10156 0x3c0d2803500f1) (w 0x7d41f4400f80ce 0x83409b8436806b 0x89c01980550242 0xce0238043044a)) (q (w 0x106a023c14f0495 0x1c202ac17f0152 0x2540514067814e 0x9540b4826680e3) (w 0x29e01781bc8147 0x1062033c25700cd 0x7b411141218316 0x4ee0b6813a826f))) (q (q (w 0x7a20a7c1710739 0x5b61f682770416 0x5c61d880510351 0xc8c13d80af0105) (w 0x30403b41a9876a 0x1e40e08065005a 0x89c175836107f6 0xebc19c802d812a)) (q (w 0x6a40f282070416 0xe6419183b501ea 0x70405f802c80cb 0x2fc0e0402d83de) (w 0x4c406d40778732 0x29a06dc3b501e6 0xe64175838101a6 0x19406d815500ee)))) (q (q (q (w 0x7941918399005a 0xb406d826104f2 0x1941cc83b50646 0xd840098032805b) (w 0x284046403385d6 0xd841c080310066 0xc1c1128211044e 0x113c0f28339012a)) (q (w 0x3cc0aa826104f2 0xc8c01683af087a 0x1941db8399076a 0xdbc0a283e4805b) (w 0x10141fb83a5017a 0xe640168165004e 0x32013c3230806 0x5c413b827b04c2))) (q (q (w 0x361da802700a2 0x612016c1d103d5 0x27413a82610216 0x1ba019c0f1040a) (w 0xec4019802d805a 0x341da802700a2 0x97c0b6806e801b 0x9ec13b8407038a)) (q (w 0xed400683b30512 0xce14483d2804f 0x59401983f3075d 0xecc1da8399004e) (w 0xed2013c36f001a 0x76c00683b3080e 0x3600683b3004e 0xeda013c0ab0149))))) (q (q (q (q (w 0xe64006817f0836 0x144054835080a3 0x4c06c400d801a 0xe32028c111021e) (w 0x5cc05640658522 0x1961238065001a 0xe5203bc1510019 0x44c08a824f04fa)) (q (w 0x286146800c811b 0x32052c14d0019 0xa4c00640a78522 0x36e0c1800c81b3) (w 0x32078c12d0019 0x4cc00640f5825e 0x4b60a5800c8227 0x32097c1a70019))) (q (q (w 0x1a400641318302 0x360d6800c80d3 0x66a075c19d01d5 0x6740a94133833a) (w 0x1ae0ce806a828b 0x2240f2808d04f1 0xe54121828b0712 0x2b60b280ac8297)) (q (w 0xe220a5c0a10296 0x9d40f281f70112 0x3ca044c14b04be 0x9dc084814d8262) (w 0x102c121808c82a3 0x52c0448151011b 0x23405682768113 0x101a044c14b0112)))) (q (q (q (w 0x226044838d03b6 0xcc1c682430889 0x8c022834904b6 0x8401280e301ca) (w 0x96c1a4402181ce 0xa2011c243088a 0x11602b802580d2 0x44408780d706f5)) (q (w 0xe54010808906d2 0x15e06d827a8043 0x4da044c0db0299 0xe441c48115021e) (w 0xe52046c3850042 0x14417f40238046 0x7840ef808c80a3 0x841c880650492))) (q (q (w 0x1441b4402186f6 0xe32010c31b0042 0x372010c0210046 0x46a011c0d1025a) (w 0xff2028c26104be 0x2bc0014065812a 0x3cc083827b0007 0x97c11f8263038e)) (q (w 0xe72046c05104c2 0x1b419a806503a2 0xdb2032c31f0606 0x196046806503aa) (w 0x2b60ea84030661 0x1b405681d506e5 0x75418c40ad83a2 0x1ca056c08d015a))))))) (q (q (q (q (q (q (w 0x4c0e883bf012a 0x1b419f8329061a 0xc2a06bc0ad011a 0x25403a801303a2) (w 0x4d4027824481bb 0x62c0a483050886 0x72c13f82810422 0x440e8830b07c6)) (q (w 0x93c03980050026 0x35c2058243011a 0x23406e8065015a 0x4c03a4005815a) (w 0x1b400282f70023 0x4417c4005815a 0x15a002c0ad000a 0xc9c00a80118142))) (q (q (w 0x1411982f503a2 0x97c0468065015a 0xb2a002c05104c2 0x8407440158042) (w 0x15e010829880a3 0xf52032c02104e1 0x8401740738042 0x1e0108006805f)) (q (w 0x33a03ac021037d 0x8421a408d8042 0xce01980048043 0x2b606182c10029) (w 0xde420283e50759 0x57c09883f10187 0x4240b281f7042e 0x1144110827704ea)))) (q (q (q (w 0x6bc12040cf8786 0x114401981fc81af 0x4b40a340dd8786 0x3408180ca81c7) (w 0x4b406880250046 0x2d2065c0f503b2 0x50a05ac077014a 0x2a414240e581a2)) (q (w 0x3a61d1834d01cf 0xe7a06bc0d70379 0x35c1cd41038492 0x7ec02f82610412) (w 0x3a607483a10416 0xa2083c09d0215 0x17c076c0ed0586 0x9ec13a816104be))) (q (q (w 0x3a41a680e70742 0x3b2073c0ef0746 0x97c130805f01de 0x3a607381e504ea) (w 0x3a41d0806d029d 0x1a2074c21f01ce 0xd34086802903f2 0x984083805e80d3)) (q (w 0x79413a827b04be 0x41e03483a101ce 0xf8c0c681270349 0x79c1818063087e) (w 0x90c06d8107073a 0x14205805f0736 0x9d412f826102ca 0xe7c03483a104f6))))) (q (q (q (q (w 0xd3407381e501d2 0x1bc002c2e906be 0x1a60e183a280bf 0x59403480250105) (w 0x2ac18f83a30836 0x7440818005066a 0x41d0406980be 0x602f81d100d2)) (q (w 0x902034c03303c5 0x17c06dc1b50066 0x39e019827680bf 0x17c1d081f1033d) (w 0x41ce8005066a 0x3640d140018746 0xec01b80de800b 0xee1158340806f))) (q (q (w 0xcd405281b1066d 0x29c125405f867e 0x17e02f80df867e 0xcfc05381c50491) (w 0x3a41fa833a81d3 0xcdc19a80770662 0x29619f80df014a 0x97c13080110475)) (q (w 0x97402f8341014a 0xcfc02f8341014a 0x17e01981988023 0xcfc131803b07a5) (w 0x18c200403b80de 0x9440ae8010814b 0xcd401d83410686 0xd0405481288023)))) (q (q (q (w 0x9da008c0110076 0x1bc1a080330142 0xcdc20281650362 0xa0201dc0e3066a) (w 0x4412180d10406 0x37e1a1832f04b6 0xcbc06f842f066d 0xbda01dc03b0686)) (q (w 0xec198831307e2 0xcf410e842081bf 0x2c405080d90682 0x20c1fe8165011e) (w 0x9fc17b80df004a 0xcbc12d803b0662 0xc4c00883430486 0x8e40dd808c8023))) (q (q (w 0x236050827a8077 0x8e07a81d90045 0x4e2007c00f0041 0xee05e80d30076) (w 0x432047c10d0021 0x3ac053824b025e 0x36403d82308163 0xd6055803481bf)) (q (w 0x6ca074c2010021 0x42075c0bf0312 0x90c188410380da 0x39c0348088820f) (w 0x1bc012810c81cf 0x39e05080e7021b 0x81407680f904e9 0xb6145802d013a)))))) (q (q (q (q (q (w 0x10fc039802b0051 0x58c080831107c6 0x59c17082fb05f2 0xc2c08380e70612) (w 0xae06d8303005a 0x82c04e810b0479 0x3d40ee8230805b 0x16002801080e7)) (q (w 0xd5204ec2b705a9 0x1561ce83c300aa 0x9040e481cd006d 0x22c00e843304c2) (w 0x1fc1b9802f0136 0x2f405f804b0052 0x34c1fb81870176 0xbbc03683b906aa))) (q (q (w 0x7406d806e803b 0x7602a83c1073a 0x42017c2050021 0xa7c00840378416) (w 0x1b6040806e80ab 0x7a037c1fb0021 0x109c008401f8102 0x206077801080ff)) (q (w 0x42045c22f0021 0xb4008409b8162 0xb60c980cc8023 0x29c058c025011d) (w 0xdc03781e8814f 0x22a05ec3ed04ee 0x504187408b84be 0x5cc2098422819b)))) (q (q (q (w 0x2a40e140d383da 0x91c06983bd0252 0x26c05381030006 0xe144828f003a) (w 0x40c0bd814f04cd 0xc0ad83a304a2 0x2001c0a7051e 0x11c1bc800307e6)) (q (w 0xf2c0a240478006 0x26e001824b014e 0x5940b982350199 0xc0008249008e) (w 0xef2023c09b014e 0x11e023809b8206 0x29c0ba80a50771 0xc000810306e2))) (q (q (w 0x2f406640d3843e 0x924000816502e6 0x41f980a70006 0x332073c0d30006) (w 0x92406980010356 0x39c10f83730006 0x902023c047014e 0xe402a82730392)) (q (w 0x2f4045808100d6 0xc1248047014e 0xc1e58003011e 0xe408183088073) (w 0x15600183ca808f 0x29c02a83f905f9 0x11c01c80030002 0x7fa01cc06d0007))))) (q (q (q (q (w 0x2ec011404781e2 0xfbc09f83ad06f2 0x33c1e3817f0362 0x8e1d1832d0432) (w 0xf1c02ac0cf0745 0x864196803500d7 0x15610c8054806b 0xd41de821901b9)) (q (w 0x20621883a2806b 0x5ec055826b046e 0xd60118035078e 0x20202ac0550659) (w 0xf1c0b481a102b2 0x65a040c02300aa 0xec007405980b2 0x5cc0d2809302e6))) (q (q (w 0xb041d180cf078e 0xd9c1798081002a 0x3e10c8023065a 0xf1c0b981cf0135) (w 0x8c01a832d019e 0xe8a00ac3a30432 0x3dc13382370272 0x8c0bb81a501f6)) (q (w 0xcb40358015001e 0x1e4196400f8432 0x79401380e8802b 0xf1c06c837900e6) (w 0x8e03d83a300aa 0x4c0218091000d 0x1840d880150206 0x1541e3800f00ba)))) (q (q (q (w 0xe8c011832d0026 0x6c401d813c800f 0xef402d82f302fe 0x1541e3800701b2) (w 0xfaa00ac3a3001e 0x594002816b03ea 0x1c1de805b002a 0x18c0078055078e)) (q (w 0x440794005801e 0xbc13a825f04c2 0x1dc05a80c8800f 0x2a41ee400f843e) (w 0x5601981088023 0xf1c011c1ed0209 0xf0c0028310805f 0x7c4013402f805e))) (q (q (w 0x40c18880050786 0x9e1e3802f077a 0xe8a017c2530005 0x12401f4027804e) (w 0x18c02984050082 0x9e4050801b02ca 0x79415982b50552 0x59c06b806500a2)) (q (w 0xfdc05f80c10096 0xd6c20583a30062 0x141e1832d06ce 0xef403680270622) (w 0x18c20080c2806b 0x85c1d1813102be 0x9dc00a806902ca 0x141e180350066))))))))) (q (q (q (q (q (q (w 0x27402c40158622 0x58c02084050126 0x5d403181a102f2 0xf0c00a80a10746) (w 0x6e41968311000a 0xc9a002c027006a 0x91c094821f00ce 0x17c12440158006)) (q (w 0xcac013c2890072 0x39408c4015802a 0x4b4070800d002e 0x3d401280d901a2) (w 0x5e06c8044801b 0x3fa019c0d90195 0x2b201ac1310142 0x5f407540398166))) (q (q (w 0xb612c802c8077 0x2a41e282510429 0xfe10f83c50252 0x4b4021c4050755) (w 0x12607b8038808b 0x682025c06307a1 0x2dc1a9405180c6 0x62c1f240558736)) (q (w 0x86c02883a700b3 0xfbc1cd837102ea 0x16e1848063064a 0x432003c28b000d) (w 0x1541dd805b0142 0x5600a832880ab 0x8202dc06f0465 0x8c01d813b0062)))) (q (q (q (w 0x18c0d281cf07e2 0x1240db402182f6 0x8e05181a5039e 0x692018c03700b5) (w 0x14a01bc12301fa 0xa8415d801b009a 0x8c0f9812b05a2 0xfc416f8041018e)) (q (w 0xf340bd8011010a 0x1d2008c21300c6 0x1c195401b8072 0x522011c32700da) (w 0x63c19080d10242 0x1540ab83190502 0x8c12880150486 0xc40464039800a))) (q (q (w 0x22c0444031806a 0xcac05080310077 0x284058403180da 0x1541f983188093) (w 0xc82026c03102fe 0x7b419381b10066 0x5fc00280550842 0x232018c04d0062)) (q (w 0xce1bb8035023a 0xddc01980a10075 0xce02a806d07fe 0x2c4004c0af0011) (w 0xc60b2803100da 0x12402281470755 0xcc018840500da 0x5e00b801c8063))))) (q (q (q (q (w 0xce00281d700a9 0xc600b803102fe 0x1541f380a90699 0xe8412880d9073a) (w 0x1401880010142 0x1540ca80388063 0xd600282510062 0x5cc13580a905f1)) (q (w 0x84018800504a2 0xc40b980550132 0x2403f4021806a 0xdd41f2813302be) (w 0x841e2801507f2 0x15420283a900da 0x1b4001803102ea 0x84015830e8013))) (q (q (w 0x64408b40098012 0x86c02880650082 0x240b1817500c6 0x2e400280550062) (w 0x1b4003801c8013 0x8418740158012 0x68402c83aa8057 0xfc4031804b06ee)) (q (w 0x2401181750056 0x5400280310042 0x2403680108013 0x154018817b0066) (w 0xc0c1d08009063e 0x31400d40118012 0x2141f8803702ce 0x44003831f073a)))) (q (q (q (w 0x1b4174830300c6 0xc400280550012 0x1a004c1b9000f 0x2404b4011838e) (w 0x560e980068013 0x1a00dc1d1000d 0x6d4003402183aa 0xae08180068047)) (q (w 0x1a018c047000d 0x3c003403381b6 0x3e116802a800f 0x406c820f0039) (w 0xac055800f02de 0x84068800a8003 0x6941bb83ab023e 0x5d403183f1080a))) (q (q (w 0x8a41d5400b8742 0xe84012800d0106 0x21a006c0210656 0x79414b805700fa) (w 0x2ec0048011057e 0x1c401683d9009e 0x8c006801d012a 0xc3c195836505e2)) (q (w 0xe8409a802101aa 0xac07183ab07b6 0x4187832b0016 0x1e404a80168013) (w 0x2c00483770026 0xac000830f0656 0x12000c033000a 0x2600083c5001e)))))) (q (q (q (w 0x3d401f81e501bd 0x84004839f077e 0x7c410a400b8002 0xac055839f0016) (w 0x1400083c504a2 0xf4018801e8017 0x940148113013e 0x2400d80d90032)) (q (w 0xefa004c02b0016 0xac0558009041e 0xcc0028001078a 0xc11683a08003) (w 0x54002824d000e 0xbc00040038002 0x102400181750086 0x934003821f003a))) (q (w 0xc0a001c001002a 0x161d0836d024a 0xbc18780a506ed 0x87c00e800502ea) (w 0x400a824d000e 0x80270006 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2375948 : (runProg 5 (evenMask 217) (s2375948,get4 s2375948 0) p2375948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h52 h58 h64 h73 h84 h90 h91 h94 h96 h122 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u78 := (R u14 Z652 14)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u96 (R u91 (R u90 Z1421 90) 91) 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u75 := (R u74 (R u73 (R u65 Z415 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z418 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z422 65) 73) 74)
  have u10 := (R u74 Z440 74)
  have u76 := (R u90 (R u74 (R u73 Z469 73) 74) 90)
  have u106 := (R u90 (R u74 (R u73 Z476 73) 74) 90)
  have u18 := (R u82 Z864 82)
  have u95 := (R (R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92) u123 123)
  have u83 := (R (R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u19 := (R u83 Z917 83)
  have u115 := (R (R (R u83 (R (R Z966 u67 67) u81 81) 83) u84 84) u87 87)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2375948 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z2792,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,⟨Z1076,(R (R (R Z3234 u31 31) u64 64) u191 191),Z1076,Z1076⟩,⟨(R u37 Z1913 37),(R Z3950 u76 76),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2358,Z4118,Z2358,Z2358⟩⟩,⟨⟨(R u7 Z306 7),Z2875,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1253 57),Z3327,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2023,(R Z3991 u84 84),Z2023,Z2023⟩,⟨(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4138 u106 106),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z1732,Z3635,Z1732,Z1732⟩,⟨(R (R Z2191 u44 44) u171 171),Z4015,(R (R Z2191 u44 44) u171 171),(R (R Z2191 u44 44) u171 171)⟩,⟨(R (R (R (R Z2567 u18 18) u52 52) u58 58) u178 178),Z4163,(R (R (R (R Z2567 u18 18) u52 52) u58 58) u178 178),(R (R (R (R Z2567 u18 18) u52 52) u58 58) u178 178)⟩⟩,⟨⟨(R u14 Z769 14),(R u121 Z3137 121),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1869,(R Z3895 u76 76),Z1869,Z1869⟩,⟨(R u101 Z2310 101),Z4089,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z2690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2797,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z1115 82),(R u96 Z3303 96),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u101 Z1939 101),(R Z3954 u76 76),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2381 u78 78) u106 106),Z4124,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),Z2906,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨(R u14 Z1510 14),Z3380,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2033,(R Z3996 u84 84),Z2033,Z2033⟩,⟨Z2484,Z4144,Z2484,Z2484⟩⟩,⟨⟨(R u14 Z602 14),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u106 106),Z3663,(R (R (R Z1760 u66 66) u97 97) u106 106),(R (R (R Z1760 u66 66) u97 97) u106 106)⟩,⟨(R (R (R Z2222 u75 75) u105 105) u123 123),(R Z4054 u93 93),(R (R (R Z2222 u75 75) u105 105) u123 123),(R (R (R Z2222 u75 75) u105 105) u123 123)⟩,(R u115 (R u83 Z2624 83) 115)⟩,⟨⟨(R u96 Z804 96),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z3921 u106 106),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2332,Z4103,Z2332,Z2332⟩,Z2758⟩⟩,⟨⟨⟨Z160,Z2808,Z160,Z160⟩,⟨Z1183,(R u96 Z3309 96),Z1183,Z1183⟩,⟨(R u37 (R u7 Z1971 7) 37),(R (R Z3959 u76 76) u127 127),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2392,Z4128,Z2392,Z2392⟩⟩,⟨⟨(R u7 Z342 7),Z2911,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z3386,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2056,Z4005,Z2056,Z2056⟩,⟨(R u57 Z2493 57),Z4149,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u14 Z668 14),(R u57 Z3106 57),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u115 Z1799 115),Z3690,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨Z2266,(R Z4058 u93 93),Z2266,Z2266⟩,(R u115 Z2674 115)⟩,⟨⟨(R (R (R (R (R Z992 u18 18) u19 19) u28 28) u52 52) u148 148),Z3186,(R (R (R (R (R Z992 u18 18) u19 19) u28 28) u52 52) u148 148),(R (R (R (R (R Z992 u18 18) u19 19) u28 28) u52 52) u148 148)⟩,⟨(R u101 Z1901 101),Z3935,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2340,Z4108,Z2340,Z2340⟩,Z2768⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84),Z2859,(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84),(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84)⟩,⟨Z1201,Z3318,Z1201,Z1201⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z3987 u84 84),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2408,(R Z4133 u106 106),Z2408,Z2408⟩⟩,⟨⟨(R u71 Z362 71),(R u57 Z2926 57),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3427,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R (R Z2138 u44 44) u58 58) u170 170),Z4010,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨Z2541,Z4154,Z2541,Z2541⟩⟩,⟨⟨(R u7 Z723 7),(R u57 Z3117 57),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),Z3823,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩,⟨(R u37 Z2287 37),(R Z4063 u93 93),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u115 Z2679 115)⟩,⟨⟨(R (R (R (R Z996 u18 18) u28 28) u52 52) u148 148),(R (R Z3209 u94 94) u122 122),(R (R (R (R Z996 u18 18) u28 28) u52 52) u148 148),(R (R (R (R Z996 u18 18) u28 28) u52 52) u148 148)⟩,⟨(R u37 Z1907 37),(R (R Z3944 u76 76) u93 93),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u14 Z2344 14),(R Z4113 u127 127),(R u14 Z2344 14),(R u14 Z2344 14)⟩,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,(R (R (R Z3235 u31 31) u64 64) u191 191),Z1091,Z1091⟩,⟨(R u101 Z1933 101),(R (R Z3951 u76 76) u106 106),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2369,Z4119,Z2369,Z2369⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1472 u157 157),Z3328,(R Z1472 u157 157),(R Z1472 u157 157)⟩,⟨Z2025,(R Z3992 u84 84),Z2025,Z2025⟩,⟨(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4139 u106 106) u127 127),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u57 Z3000 57),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z1734,Z3637,Z1734,Z1734⟩,⟨(R (R Z2217 u105 105) u123 123),(R Z4016 u127 127),(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩,⟨(R u82 Z2574 82),(R Z4164 u127 127),(R u82 Z2574 82),(R u82 Z2574 82)⟩⟩,⟨⟨(R u14 Z771 14),Z3158,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u37 Z1873 37),(R Z3899 u84 84),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2325 u77 77) u105 105),Z4091,(R (R Z2325 u77 77) u105 105),(R (R Z2325 u77 77) u105 105)⟩,(R u101 Z2729 101)⟩⟩,⟨⟨⟨Z141,Z2799,Z141,Z141⟩,⟨(R Z1126 u94 94),(R u96 Z3305 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u101 Z1940 101),(R Z3956 u76 76),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2382,Z4125,Z2382,Z2382⟩⟩,⟨⟨Z334,Z2908,Z334,Z334⟩,⟨(R u14 Z1520 14),Z3382,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2034,(R Z3997 u84 84),Z2034,Z2034⟩,⟨Z2485,Z4145,Z2485,Z2485⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u106 106),Z3665,(R (R (R Z1763 u66 66) u97 97) u106 106),(R (R (R Z1763 u66 66) u97 97) u106 106)⟩,⟨Z2254,(R Z4055 u93 93),Z2254,Z2254⟩,(R u115 (R u83 Z2630 83) 115)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨(R u101 Z1891 101),Z3925,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u14 Z2333 14),Z4104,(R u14 Z2333 14),(R u14 Z2333 14)⟩,Z2762⟩⟩,⟨⟨⟨Z161,Z2815,Z161,Z161⟩,⟨Z1189,(R u96 Z3310 96),Z1189,Z1189⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z3980 u84 84),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2394,Z4129,Z2394,Z2394⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z2919 57),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3390,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2057,Z4007,Z2057,Z2057⟩,⟨(R u57 Z2497 57),Z4150,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R u14 (R Z674 u10 10) 14) u142 142),(R u57 Z3110 57),(R (R u14 (R Z674 u10 10) 14) u142 142),(R (R u14 (R Z674 u10 10) 14) u142 142)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3696,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2271 u76 76) u106 106),(R Z4059 u93 93),(R (R Z2271 u76 76) u106 106),(R (R Z2271 u76 76) u106 106)⟩,(R u115 Z2675 115)⟩,⟨⟨(R (R (R (R Z993 u18 18) u19 19) u52 52) u148 148),Z3192,(R (R (R (R Z993 u18 18) u19 19) u52 52) u148 148),(R (R (R (R Z993 u18 18) u19 19) u52 52) u148 148)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z3937 u127 127),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2341,Z4110,Z2341,Z2341⟩,Z2770⟩⟩,⟨⟨⟨(R Z270 u5 5),Z2862,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1222 96),Z3319,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z3988 u84 84),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R (R Z2432 u79 79) u127 127),(R Z4134 u106 106),(R (R Z2432 u79 79) u127 127),(R (R Z2432 u79 79) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R u57 Z2928 57),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1712,Z3443,Z1712,Z1712⟩,⟨(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z4011,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170)⟩,⟨(R (R (R Z2562 u52 52) u58 58) u178 178),Z4156,(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩⟩,⟨⟨Z758,(R u57 Z3118 57),Z758,Z758⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z3854,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨(R u37 Z2291 37),(R (R Z4064 u93 93) u127 127),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u115 Z2681 115)⟩,⟨⟨Z1028,(R (R Z3210 u94 94) u122 122),Z1028,Z1028⟩,⟨(R u37 Z1908 37),(R Z3946 u76 76),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u14 Z2345 14),(R Z4114 u106 106),(R u14 Z2345 14),(R u14 Z2345 14)⟩,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2794,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1097 u18 18) u150 150),(R (R (R Z3236 u31 31) u64 64) u191 191),(R (R Z1097 u18 18) u150 150),(R (R Z1097 u18 18) u150 150)⟩,⟨(R u101 Z1934 101),(R Z3952 u76 76),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2377 u78 78) u106 106),Z4120,(R (R Z2377 u78 78) u106 106),(R (R Z2377 u78 78) u106 106)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u14 Z1508 14),Z3351,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2028,(R Z3993 u84 84),Z2028,Z2028⟩,⟨(R (R (R Z2461 u44 44) u64 64) u176 176),Z4140,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u57 Z3011 57),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z1735,Z3645,Z1735,Z1735⟩,⟨(R (R (R Z2219 u75 75) u105 105) u123 123),(R Z4051 u93 93),(R (R (R Z2219 u75 75) u105 105) u123 123),(R (R (R Z2219 u75 75) u105 105) u123 123)⟩,⟨(R u82 Z2580 82),Z4165,(R u82 Z2580 82),(R u82 Z2580 82)⟩⟩,⟨⟨(R u14 Z773 14),Z3178,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u37 Z1879 37),(R Z3907 u93 93),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2329,Z4099,Z2329,Z2329⟩,Z2753⟩⟩,⟨⟨⟨Z155,Z2802,Z155,Z155⟩,⟨(R u7 Z1139 7),(R u96 Z3306 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1958,(R Z3957 u76 76),Z1958,Z1958⟩,⟨Z2385,Z4126,Z2385,Z2385⟩⟩,⟨⟨(R u7 Z340 7),Z2909,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u95 Z1641 95) 96),Z3384,(R u96 (R u95 Z1641 95) 96),(R u96 (R u95 Z1641 95) 96)⟩,⟨Z2051,(R (R Z3998 u84 84) u127 127),Z2051,Z2051⟩,⟨Z2487,(R Z4146 u127 127),Z2487,Z2487⟩⟩,⟨⟨(R (R Z625 u5 5) u9 9),(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,⟨Z1765,Z3670,Z1765,Z1765⟩,⟨Z2255,(R (R Z4056 u93 93) u106 106),Z2255,Z2255⟩,(R u115 (R u83 Z2636 83) 115)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z3183 u58 58) u190 190),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u101 Z1892 101),Z3927,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2335,(R Z4105 u106 106),Z2335,Z2335⟩,Z2764⟩⟩,⟨⟨⟨Z164,Z2821,Z164,Z164⟩,⟨Z1195,(R Z3311 u127 127),Z1195,Z1195⟩,⟨(R u37 (R u7 Z1974 7) 37),(R (R Z3983 u84 84) u93 93),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2401,(R Z4130 u127 127),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z2923 57),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3424,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2067 57),(R Z4008 u106 106),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u115 Z2516 115) 121),Z4151,(R u121 (R u115 Z2516 115) 121),(R u121 (R u115 Z2516 115) 121)⟩⟩,⟨⟨(R u7 Z710 7),(R u57 Z3111 57),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,Z3754,Z1818,Z1818⟩,⟨Z2276,(R Z4061 u93 93),Z2276,Z2276⟩,(R u115 Z2676 115)⟩,⟨⟨(R (R (R (R (R Z994 u18 18) u19 19) u28 28) u52 52) u148 148),(R (R Z3206 u94 94) u122 122),(R (R (R (R (R Z994 u18 18) u19 19) u28 28) u52 52) u148 148),(R (R (R (R (R Z994 u18 18) u19 19) u28 28) u52 52) u148 148)⟩,⟨Z1905,(R (R Z3940 u76 76) u84 84),Z1905,Z1905⟩,⟨(R u14 Z2342 14),Z4111,(R u14 Z2342 14),(R u14 Z2342 14)⟩,Z2771⟩⟩,⟨⟨⟨Z289,Z2863,Z289,Z289⟩,⟨(R u96 Z1223 96),Z3321,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z3989 u84 84),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2435,(R Z4136 u106 106),Z2435,Z2435⟩⟩,⟨⟨Z386,(R (R (R u57 Z2929 57) u58 58) u185 185),Z386,Z386⟩,⟨Z1726,Z3613,Z1726,Z1726⟩,⟨(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z4013,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170)⟩,⟨(R (R (R (R Z2563 u18 18) u52 52) u58 58) u178 178),(R Z4157 u127 127),(R (R (R (R Z2563 u18 18) u52 52) u58 58) u178 178),(R (R (R (R Z2563 u18 18) u52 52) u58 58) u178 178)⟩⟩,⟨⟨(R u14 Z759 14),(R u57 Z3124 57),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1865,Z3866,Z1865,Z1865⟩,⟨(R Z2299 u173 173),Z4082,(R Z2299 u173 173),(R Z2299 u173 173)⟩,Z2685⟩,⟨⟨Z1030,(R (R Z3232 u64 64) u191 191),Z1030,Z1030⟩,⟨(R u37 Z1910 37),(R Z3948 u76 76),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2346,(R Z4115 u106 106),Z2346,Z2346⟩,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2796,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u18 18) u150 150),Z3302,(R (R Z1098 u18 18) u150 150),(R (R Z1098 u18 18) u150 150)⟩,⟨(R u101 Z1936 101),(R Z3953 u76 76),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2378 u78 78) u106 106),Z4121,(R (R Z2378 u78 78) u106 106),(R (R Z2378 u78 78) u106 106)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1509,Z3373,Z1509,Z1509⟩,⟨Z2031,(R Z3995 u84 84),Z2031,Z2031⟩,⟨Z2474,Z4141,Z2474,Z2474⟩⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z3052,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z1750,Z3661,Z1750,Z1750⟩,⟨(R (R (R Z2220 u75 75) u105 105) u123 123),(R Z4053 u93 93),(R (R (R Z2220 u75 75) u105 105) u123 123),(R (R (R Z2220 u75 75) u105 105) u123 123)⟩,⟨(R Z2588 u122 122),(R Z4167 u127 127),(R Z2588 u122 122),(R Z2588 u122 122)⟩⟩,⟨⟨Z776,(R (R (R Z3179 u58 58) u64 64) u190 190),Z776,Z776⟩,⟨(R u37 Z1880 37),Z3918,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2330,(R Z4101 u127 127),Z2330,Z2330⟩,Z2754⟩⟩,⟨⟨⟨Z158,Z2806,Z158,Z158⟩,⟨Z1182,(R u96 Z3308 96),Z1182,Z1182⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z3958 u76 76),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2388,Z4127,Z2388,Z2388⟩⟩,⟨⟨(R u7 Z341 7),Z2910,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R u95 Z1642 95) 96),Z3385,(R u96 (R u95 Z1642 95) 96),(R u96 (R u95 Z1642 95) 96)⟩,⟨Z2054,(R Z4001 u93 93),Z2054,Z2054⟩,⟨Z2488,Z4147,Z2488,Z2488⟩⟩,⟨⟨(R u14 Z654 14),Z3105,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1788 u51 51),Z3689,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2257,(R Z4057 u93 93),Z2257,Z2257⟩,(R (R u115 Z2641 115) u123 123)⟩,⟨⟨(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84),(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84)⟩,⟨(R u101 Z1895 101),Z3931,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u14 Z2336 14),Z4107,(R u14 Z2336 14),(R u14 Z2336 14)⟩,Z2766⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u76 76) u84 84),(R (R Z2856 u87 87) u127 127),(R (R (R (R Z188 u66 66) u67 67) u76 76) u84 84),(R (R (R (R Z188 u66 66) u67 67) u76 76) u84 84)⟩,⟨Z1198,Z3317,Z1198,Z1198⟩,⟨(R u101 (R u71 Z1988 71) 101),(R Z3985 u84 84),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨Z2404,(R Z4131 u127 127),Z2404,Z2404⟩⟩,⟨⟨(R u71 Z361 71),(R u57 Z2924 57),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3425,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2070 57),Z4009,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 (R u115 Z2525 115) 121),(R Z4152 u127 127),(R u121 (R u115 Z2525 115) 121),(R u121 (R u115 Z2525 115) 121)⟩⟩,⟨⟨(R u7 Z714 7),(R u57 Z3112 57),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z3757,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨(R u37 Z2278 37),(R Z4062 u93 93),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u115 Z2678 115)⟩,⟨⟨(R (R (R (R Z995 u19 19) u28 28) u52 52) u148 148),(R (R Z3207 u94 94) u122 122),(R (R (R (R Z995 u19 19) u28 28) u52 52) u148 148),(R (R (R (R Z995 u19 19) u28 28) u52 52) u148 148)⟩,⟨(R u37 Z1906 37),(R Z3941 u76 76),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2343,Z4112,Z2343,Z2343⟩,Z2781⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z2869,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R u96 Z1228 96),Z3322,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2011,(R (R Z3990 u84 84) u106 106),Z2011,Z2011⟩,⟨(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4137 u106 106),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩⟩,⟨⟨(R (R Z519 u9 9) u27 27),(R u121 Z2939 121),(R (R Z519 u9 9) u27 27),(R (R Z519 u9 9) u27 27)⟩,⟨Z1729,Z3632,Z1729,Z1729⟩,⟨(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z4014,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170)⟩,⟨(R (R (R (R Z2565 u18 18) u52 52) u58 58) u178 178),Z4162,(R (R (R (R Z2565 u18 18) u52 52) u58 58) u178 178),(R (R (R (R Z2565 u18 18) u52 52) u58 58) u178 178)⟩⟩,⟨⟨Z765,(R u121 Z3136 121),Z765,Z765⟩,⟨Z1867,Z3868,Z1867,Z1867⟩,⟨(R u101 Z2304 101),(R Z4085 u106 106),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z2687⟩,⟨⟨(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93),(R (R (R Z3233 u31 31) u64 64) u191 191),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93)⟩,⟨(R u37 Z1911 37),(R Z3949 u76 76),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u14 Z2348 14),Z4117,(R u14 Z2348 14),(R u14 Z2348 14)⟩,Z2791⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2375948 ok2375948)
