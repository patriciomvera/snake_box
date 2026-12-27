import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2296096 : Store4 := (node (node (node (node (node (lf 155653) (lf 59926672416811) (lf 5704933395) (lf 3244315)) (node (lf 11879587985) (lf 169328347856916) (lf 121510733455517) (lf 3490125)) (node (lf 1269787) (lf 106115557138589) (lf 15638012073) (lf 1277980)) (node (lf 35736342732817) (lf 869299194305118368) (lf 208915598770268) (lf 35736342732817))) (node (node (lf 22541666164741) (lf 3288719399) (lf 5839151127) (lf 3195179)) (node (lf 29139004497941) (lf 11437512784544503578646) (lf 69825498701915) (lf 3342687)) (node (lf 51129237069845) (lf 35738356244511) (lf 16980484269) (lf 138550545711156)) (node (lf 123705863938193) (lf 5839069255) (lf 17114710238) (lf 123705863938193))) (node (node (lf 1155085) (lf 35737416605737) (lf 6510157849) (lf 3506485)) (node (lf 1237015) (lf 106115288703145) (lf 1144036915530088606) (lf 3285391)) (node (lf 8117414157133615939724) (lf 106115691405487) (lf 130857723297968) (lf 2064508)) (node (lf 29140078338053) (lf 1794253) (lf 3350935) (lf 29140078338053))) (node (node (lf 1302673) (lf 106114751766673) (lf 68725718605909) (lf 3440961)) (node (lf 18143619768341) (lf 12752224443) (lf 1603340847951675428) (lf 3473789)) (node (lf 14966595743) (lf 9371810785588751483038) (lf 7986667575) (lf 14966595743)) (node (lf 10920940892388331929608) (lf 1712209) (lf 3211535) (lf 10920940892388331929608)))) (node (node (node (lf 2483101701) (lf 59926672416805) (lf 1744981) (lf 3440925)) (node (lf 1812111379) (lf 103916265447573) (lf 123709890928797) (lf 3277139)) (node (lf 50031738707987) (lf 139101174472861) (lf 7449960491) (lf 116559507521576)) (node (lf 53330676293649) (lf 1613893) (lf 16980345020) (lf 53330676293649))) (node (node (lf 40134926016521) (lf 4228243499) (lf 14899929238) (lf 3391789)) (node (lf 46732801155093) (lf 105015777091735) (lf 69825364418591) (lf 3375461)) (node (lf 10478164982626875768844) (lf 69823350956087) (lf 1957999) (lf 1523770)) (node (lf 123708011454617) (lf 1646665) (lf 140203706269886) (lf 123708011454617))) (node (node (lf 42334217805837) (lf 11215908654132681343016) (lf 6376104027) (lf 3424567)) (node (lf 47832446984211) (lf 864792845495992472) (lf 6510321697) (lf 3359091)) (node (lf 2214846487) (lf 106115691372703) (lf 129757943038128) (lf 2214846487)) (node (lf 30239724216359) (lf 7315628109) (lf 3514795) (lf 30239724216359))) (node (node (lf 1187857) (lf 12953460905) (lf 68725987057741) (lf 3178821)) (node (lf 10330320810210796666888) (lf 12752216218) (lf 7449944135) (lf 3383707)) (node (lf 12819095703) (lf 1441187619047604256) (lf 8389615675) (lf 12819095703)) (node (lf 101166882300040) (lf 1513254010118275088) (lf 3326223) (lf 101166882300040)))) (node (node (node (lf 4630618117) (lf 11068532859376786243596) (lf 12544200348022960848916) (lf 3522847)) (node (lf 5570256915) (lf 12349513876) (lf 139103053717709) (lf 3359063)) (node (lf 120407194837147) (lf 139100905906333) (lf 7315742765) (lf 109962706092076)) (node (lf 123705863954589) (lf 5704884293) (lf 2089087) (lf 123705863954589))) (node (node (lf 9740205152083657170948) (lf 7449600047) (lf 5839167561) (lf 3178801)) (node (lf 46732801122309) (lf 12349530262) (lf 140202833862875) (lf 3539301)) (node (lf 121506572230805) (lf 34638576148511) (lf 17114718383) (lf 116561655005256)) (node (lf 8265006124671624773784) (lf 1044949476249747652) (lf 3219847) (lf 8265006124671624773784))) (node (node (lf 112711552868493) (lf 106114751783085) (lf 104576584825608357357961242) (lf 3391803)) (node (lf 10256777044239291965458) (lf 1531963) (lf 1013431976714698912) (lf 3252619)) (node (lf 4228112411) (lf 105015911309487) (lf 1007667) (lf 4228112411)) (node (lf 1324087980348211239) (lf 14832771277) (lf 3178761) (lf 1324087980348211239))) (node (node (lf 3288473609) (lf 3959857203) (lf 51132995575837) (lf 3260743)) (node (lf 88520954912905) (lf 139101174472891) (lf 1612349146718060582) (lf 3539327)) (node (lf 18144022470681) (lf 1441187619047604256) (lf 8255266875) (lf 18144022470681)) (node (lf 1044936280432255112) (lf 123709085556881) (lf 3211543) (lf 1044936280432255112)))) (node (node (node (lf 1122313) (lf 1062952877965025420) (lf 14765695124) (lf 3424553)) (node (lf 46730922074131) (lf 34638307581975) (lf 8265136760400524181660) (lf 3211615)) (node (lf 119859250970779) (lf 9298010295745849426076) (lf 7315497005) (lf 105565196386356)) (node (lf 88521223381137) (lf 117111747322053) (lf 14093884496544365527102) (lf 88521223381137))) (node (node (lf 110512261243017) (lf 130854635831471) (lf 5839069209) (lf 3375413)) (node (lf 117110136316053) (lf 101717107974297) (lf 140202699612375) (lf 3539303)) (node (lf 121508719763613) (lf 69823216672815) (lf 16040927409) (lf 1736788)) (node (lf 3020234789) (lf 1044949476249747592) (lf 3285391) (lf 3020234789))) (node (node (lf 112161730035853) (lf 12953460911) (lf 122060556427418) (lf 3326271)) (node (lf 100066162573463) (lf 11585104751532957909018) (lf 123709823778976) (lf 3375485)) (node (lf 6375858207) (lf 140200551866527) (lf 8523800663) (lf 6375858207)) (node (lf 26940786647049) (lf 15906611405) (lf 3244301) (lf 26940786647049))) (node (node (lf 11879456909) (lf 3959840787) (lf 123709890978005) (lf 3260747)) (node (lf 828750302635278484) (lf 103916399599773) (lf 860233) (lf 105563317338136)) (node (lf 53330676293663) (lf 106115691389089) (lf 1711436586065690716) (lf 53330676293663)) (node (lf 1342130966160048171) (lf 14027399313) (lf 3424537) (lf 1342130966160048171))))) (node (node (node (node (lf 17314234372) (lf 24741897609229) (lf 6107619411) (lf 3277083)) (node (lf 14027071633) (lf 1387137825643986964) (lf 139103053766813) (lf 3178833)) (node (lf 32437673631771) (lf 139101174472885) (lf 15638003880) (lf 98967321215016)) (node (lf 53330676293661) (lf 869299194305052832) (lf 139104127525053) (lf 53330676293661))) (node (node (lf 40133852209157) (lf 4228259887) (lf 103367511432038389123694614) (lf 3309867)) (node (lf 46731190542357) (lf 11437512780695877238806) (lf 69825498701911) (lf 3408225)) (node (lf 10477894764999764770828) (lf 69823350956091) (lf 15906480301) (lf 116560447045686)) (node (lf 123708011454621) (lf 179226167279687) (lf 17114710206) (lf 123708011454621))) (node (node (lf 24740957921293) (lf 26941055115281) (lf 1549291054145634376) (lf 3522869)) (node (lf 30238247673875) (lf 106115288703129) (lf 1843297) (lf 3309935)) (node (lf 8117414157133615890572) (lf 106115691405471) (lf 1071986469257216176) (lf 2080894)) (node (lf 3557138469) (lf 1786060) (lf 3416479) (lf 3557138469))) (node (node (lf 1433745) (lf 12953460909) (lf 68725718605853) (lf 3473729)) (node (lf 2214797335) (lf 104466222637210) (lf 195720049623076) (lf 3506557)) (node (lf 10671579287) (lf 9371806279240076607646) (lf 8523849851) (lf 10671579287)) (node (lf 10920940892388331913224) (lf 53331750395977) (lf 3244303) (lf 10920940892388331913224)))) (node (node (node (lf 4630585349) (lf 11068262641749675245580) (lf 5704933445) (lf 3473693)) (node (lf 5570207763) (lf 103366442524820) (lf 139103322218701) (lf 3342675)) (node (lf 10404368998033204142098) (lf 103915996946589) (lf 13355992209000642732074) (lf 1376296)) (node (lf 87046200935750735069642768) (lf 5167980613) (lf 139104060407996) (lf 87046200935750735069642768))) (node (node (lf 40134926082057) (lf 7449468971) (lf 14430027926) (lf 3440941)) (node (lf 29139004465157) (lf 104465954168982) (lf 12913153249393756520478) (lf 3391845)) (node (lf 88521223397517) (lf 69823350956079) (lf 8523735147) (lf 109964048269376)) (node (lf 123708011454609) (lf 40136939708425) (lf 3162371) (lf 123708011454609))) (node (node (lf 9887797121270329483268) (lf 11215841098488869093392) (lf 6241869907) (lf 3473719)) (node (lf 47832447049751) (lf 833265998702641304) (lf 12986944728738600452128) (lf 3391859)) (node (lf 4228128799) (lf 140200686117047) (lf 1007735) (lf 4228128799)) (node (lf 3154452519) (lf 7315496973) (lf 3522821) (lf 3154452519))) (node (node (lf 2214731789) (lf 11879653521) (lf 53332555702301) (lf 3227973)) (node (lf 84122774184073) (lf 106115557187765) (lf 7449944103) (lf 3408255)) (node (lf 14966579351) (lf 175926223028272) (lf 8523833451) (lf 14966579351)) (node (lf 127555698294953) (lf 123709085556937) (lf 3457297) (lf 127555698294953)))) (node (node (node (lf 2483200005) (lf 103365905588364) (lf 121510330671253) (lf 3178785)) (node (lf 1220629) (lf 12617949332) (lf 121510330736797) (lf 3227993)) (node (lf 120409073885339) (lf 7084401006900703232156) (lf 68726792478765) (lf 116559775957036)) (node (lf 106113677910169) (lf 46734412128261) (lf 14093884496544902529118) (lf 106113677910169))) (node (node (lf 92919001391241) (lf 12819243183) (lf 5839167513) (lf 3211569)) (node (lf 83418980732527781374738436) (lf 12752183446) (lf 140202833862871) (lf 3359079)) (node (lf 103914386186381) (lf 69823216705591) (lf 17047609518) (lf 1638472)) (node (lf 8265006124671624773776) (lf 936859236700815496) (lf 3227907) (lf 8265006124671624773776))) (node (node (lf 112711552966797) (lf 11879702701) (lf 14967087323) (lf 3440955)) (node (lf 100615985504407) (lf 34638576050203) (lf 123709958095008) (lf 3449251)) (node (lf 6375596059) (lf 105015911309471) (lf 679987) (lf 6375596059)) (node (lf 1384489) (lf 14832738501) (lf 3211529) (lf 1384489))) (node (node (lf 3288604689) (lf 3557187603) (lf 68725718556701) (lf 3342663)) (node (lf 101715631349909) (lf 103916399665325) (lf 1612353544764571686) (lf 92369177608216)) (node (lf 35736342749213) (lf 175926222913568) (lf 8255135803) (lf 35736342749213)) (node (lf 1044936280432255112) (lf 14027432081) (lf 3227927) (lf 1044936280432255112)))) (node (node (node (lf 13745036271621) (lf 129754989961356) (lf 14295793812) (lf 3457321)) (node (lf 29139004465171) (lf 65424633159703) (lf 9298167940976811278492) (lf 3244383)) (node (lf 1286173) (lf 1564735) (lf 68726792233005) (lf 109963242962996)) (node (lf 106113677893785) (lf 13691846853) (lf 14093884494345342271550) (lf 106113677893785))) (node (node (lf 92369178460297) (lf 1450033) (lf 6510256201) (lf 3391797)) (node (lf 117110136348821) (lf 106115288719529) (lf 140202699612319) (lf 3539307)) (node (lf 121506572181645) (lf 69823216672799) (lf 16040730801) (lf 138552693194836)) (node (lf 29139809902597) (lf 1044949476249731208) (lf 3293443) (lf 29139809902597))) (node (node (lf 253969) (lf 106114751766697) (lf 1810525) (lf 3350935)) (node (lf 117658348617879) (lf 11585104751532957843482) (lf 7315726373) (lf 3391869)) (node (lf 86441664369572614550798358) (lf 140200551833775) (lf 8523800631) (lf 86441664369572614550798358)) (node (lf 10920940892388331929636) (lf 14832738445) (lf 3293453) (lf 10920940892388331929636))) (node (node (lf 10805715081) (lf 1482805) (lf 139103322218715) (lf 3293515)) (node (lf 828746454143238280) (lf 139100906021037) (lf 860201) (lf 109961363914776)) (node (lf 18143888220177) (lf 106115557171361) (lf 208915598884972) (lf 18143888220177)) (node (lf 1342130966965370923) (lf 15101206673) (lf 3490073) (lf 1342130966965370923))))) (node (node (node (node (lf 872488965) (lf 59926403964965) (lf 5839151123) (lf 3326235)) (node (lf 7674638256168252833928) (lf 1387137825643986964) (lf 123709890928845) (lf 3195219)) (node (lf 32437539397651) (lf 106115557073053) (lf 7449976939) (lf 105564391079976)) (node (lf 35736342700049) (lf 869299194036617376) (lf 16980476124) (lf 35736342700049))) (node (node (lf 22541666230281) (lf 7449485359) (lf 14899929286) (lf 3326251)) (node (lf 29138736029701) (lf 11437512784544503480342) (lf 69825498701855) (lf 3490145)) (node (lf 10478164982626875818004) (lf 35738356211759) (lf 139104127393965) (lf 1490998)) (node (lf 106113677861009) (lf 1638599) (lf 17114579134) (lf 106113677861009))) (node (node (lf 42333143965709) (lf 35737416605713) (lf 1549291054145536024) (lf 3359031)) (node (lf 30238650343447) (lf 101716973658265) (lf 6510338141) (lf 3342703)) (node (lf 1302559) (lf 140200686117051) (lf 130857723101360) (lf 1302559)) (node (lf 3020201989) (lf 1679437) (lf 3449251) (lf 3020201989))) (node (node (lf 1433759) (lf 11879686289) (lf 68725987057749) (lf 3522881)) (node (lf 1677910025) (lf 104466222637210) (lf 195720318058532) (lf 3539325)) (node (lf 12819095707) (lf 1581121) (lf 8389615723) (lf 12819095707)) (node (lf 101716705222793) (lf 53331750395921) (lf 3260687) (lf 101716705222793)))) (node (node (node (lf 1409392645) (lf 11068532859376786292772) (lf 6241820693) (lf 3490077)) (node (lf 1812127763) (lf 12617973941) (lf 123709890863261) (lf 3424597)) (node (lf 10404369013426501148690) (lf 139100905971885) (lf 1941613) (lf 98967589650476)) (node (lf 88521357631641) (lf 5704851525) (lf 139104060407996) (lf 88521357631641))) (node (node (lf 9740205143287027277828) (lf 4228243495) (lf 122060220711062) (lf 3457325)) (node (lf 46731190509573) (lf 12752191671) (lf 12913288357382577635358) (lf 3424613)) (node (lf 103914654638235) (lf 69823350956063) (lf 8523735087) (lf 116561118134336)) (node (lf 7084274890716363292816) (lf 110514274869385) (lf 3187075) (lf 7084274890716363292816))) (node (node (lf 95118293082253) (lf 11215908654132681342992) (lf 6241869851) (lf 3522871)) (node (lf 10256632915856673923090) (lf 864792845495894168) (lf 123710025212113) (lf 3424627)) (node (lf 6375612447) (lf 140200686117039) (lf 974899) (lf 6375612447)) (node (lf 3691323431) (lf 100344827939109294114897932) (lf 3547567) (lf 3691323431))) (node (node (lf 3288473613) (lf 12953460881) (lf 68725987057693) (lf 3211591)) (node (lf 101715094462613) (lf 106115557187757) (lf 1612353545167503430) (lf 3441023)) (node (lf 14966841503) (lf 175926223028256) (lf 8523833435) (lf 14966841503)) (node (lf 127555161366664) (lf 14027432137) (lf 3490065) (lf 127555161366664)))) (node (node (node (lf 4630683653) (lf 129754989985965) (lf 14765695172) (lf 3260711)) (node (lf 15944596496403) (lf 1499191) (lf 139103053717661) (lf 3359067)) (node (lf 102265185861787) (lf 9298023808194401697948) (lf 8389501005) (lf 1409068)) (node (lf 123705863954585) (lf 5704818693) (lf 14093884496544902529086) (lf 123705863954585))) (node (node (lf 110511187435657) (lf 16040468655) (lf 6510272585) (lf 3309873)) (node (lf 99516339658901) (lf 106115288719541) (lf 123710025162911) (lf 3408231)) (node (lf 103914654638229) (lf 69823216705583) (lf 16040960233) (lf 138551887888456)) (node (lf 8265006124671490523280) (lf 8560226109437932765320) (lf 3252619) (lf 8265006124671490523280))) (node (node (lf 112160656195725) (lf 106114751783081) (lf 14832853147) (lf 3522875)) (node (lf 118209782161559) (lf 67623924883483) (lf 1013431976714698912) (lf 3187075)) (node (lf 4228112407) (lf 140200551866551) (lf 1666398940255895602) (lf 4228112407)) (node (lf 26940786663461) (lf 15906480325) (lf 3227913) (lf 26940786663461))) (node (node (lf 82209907429036952849055752) (lf 3959873587) (lf 68725718491165) (lf 3195211)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 1612353545167224870) (lf 94568200896536)) (node (lf 35736342749209) (lf 106115691421881) (lf 2072701) (lf 35736342749209)) (node (lf 32438747504683) (lf 15101206729) (lf 3277079) (lf 32438747504683)))) (node (node (node (lf 22541129293829) (lf 1062952877965025420) (lf 120960574849172) (lf 3522857)) (node (lf 46732801122323) (lf 11437260579116744491030) (lf 9298154428528259072156) (lf 3277151)) (node (lf 18143888236565) (lf 35738356244535) (lf 13429788191944845393964) (lf 123157382692916)) (node (lf 123705863938201) (lf 14228750533) (lf 115457101795695841518534718) (lf 123705863938201))) (node (node (lf 109961364504713) (lf 35737416622125) (lf 6510256153) (lf 3424565)) (node (lf 98966516727957) (lf 106115288719513) (lf 140202699579551) (lf 3178861)) (node (lf 8117288054694580748428) (lf 96114251522628260181950494) (lf 15906513073) (lf 1753174)) (node (lf 3557105701) (lf 876635) (lf 3318163) (lf 3557105701))) (node (node (lf 385041) (lf 97318390276241) (lf 53332555817045) (lf 3375425)) (node (lf 117659959279767) (lf 11585104749883086422042) (lf 195720318353476) (lf 3416479)) (node (lf 10805829783) (lf 140200551833759) (lf 974935) (lf 10805829783)) (node (lf 89464347790445215167578120) (lf 15906480269) (lf 3326221) (lf 89464347790445215167578120))) (node (node (lf 11879456905) (lf 1387137825643986964) (lf 123709890977949) (lf 3342667)) (node (lf 828750302635278472) (lf 139100906021021) (lf 7047028777) (lf 1245208)) (node (lf 35736342732825) (lf 7121298999747529801888) (lf 208915598884956) (lf 35736342732825)) (node (lf 1417261) (lf 5839167571) (lf 3522841) (lf 1417261))))) (node (node (node (node (lf 1409359877) (lf 26941055082509) (lf 12470404365078758055954) (lf 3391773)) (node (lf 1543675923) (lf 169328347742228) (lf 139103322218709) (lf 3227987)) (node (lf 50031738724379) (lf 139101174472877) (lf 7315742763) (lf 109962437656616)) (node (lf 53330676293657) (lf 869298094524989600) (lf 16980476092) (lf 53330676293657))) (node (node (lf 40133852274697) (lf 3154468903) (lf 122060220711062) (lf 3375405)) (node (lf 46730922074117) (lf 93696104730988573316399126) (lf 69825364451415) (lf 3514795)) (node (lf 10478164982626875817996) (lf 35738356211743) (lf 138554371571884) (lf 138550679928886)) (node (lf 123705863905425) (lf 1753287) (lf 140203706269886) (lf 123705863905425))) (node (node (lf 24740957888517) (lf 35737416572945) (lf 1794139) (lf 3408183)) (node (lf 47832447000599) (lf 106115288604825) (lf 6510338081) (lf 3482023)) (node (lf 2214846491) (lf 106115691372719) (lf 130857454665904) (lf 2214846491)) (node (lf 3557072901) (lf 7315497029) (lf 3482023) (lf 3557072901))) (node (node (lf 11678236816) (lf 106114751733905) (lf 53332555767837) (lf 3547567)) (node (lf 2214797333) (lf 12617998490) (lf 1603340847951675428) (lf 3359103)) (node (lf 14966579355) (lf 35738356162593) (lf 8389615707) (lf 14966579355)) (node (lf 128105521160329) (lf 53331750363153) (lf 3293455) (lf 128105521160329)))) (node (node (node (lf 2483134469) (lf 11068532857727317475340) (lf 5704818709) (lf 3522845)) (node (lf 5570224147) (lf 103366442524820) (lf 139103322218653) (lf 3490133)) (node (lf 102815008792731) (lf 139100905971869) (lf 8389501035) (lf 105564659515436)) (node (lf 106113677910173) (lf 4899512325) (lf 139104060407996) (lf 106113677910173))) (node (node (lf 9740205152083120300036) (lf 7449468967) (lf 6510272597) (lf 3522861)) (node (lf 46732801187861) (lf 104465954168982) (lf 123710025195735) (lf 3457381)) (node (lf 86322065875085) (lf 34638576148527) (lf 1648386740300103726) (lf 1572928)) (node (lf 8264866511433774596240) (lf 128106595131529) (lf 3195139) (lf 8264866511433774596240))) (node (node (lf 112710479126669) (lf 97318524526761) (lf 6376087579) (lf 3359035)) (node (lf 10256777031044749778962) (lf 864792845361676440) (lf 123709958095056) (lf 3539315)) (node (lf 2080595991) (lf 140200686117023) (lf 1007699) (lf 2080595991)) (node (lf 3691372583) (lf 14027432133) (lf 3383707) (lf 3691372583))) (node (node (lf 2214731785) (lf 3691421747) (lf 68725718556749) (lf 3227975)) (node (lf 88520954929289) (lf 106115557187741) (lf 1612353545167503398) (lf 3473791)) (node (lf 1318945) (lf 1441187619047604256) (lf 8523833403) (lf 1318945)) (node (lf 127555698237576) (lf 15101206733) (lf 3178773) (lf 127555698237576)))) (node (node (node (lf 78582687194285503361908741) (lf 129754184654988) (lf 120960574849172) (lf 3408169)) (node (lf 29138736029715) (lf 30239992635415) (lf 139103053652125) (lf 3277149)) (node (lf 119857371906203) (lf 9298023808194401632412) (lf 8389500973) (lf 100067638165556)) (node (lf 123708011454623) (lf 11953868503918762827780) (lf 14093884496544902398014) (lf 123708011454623))) (node (node (lf 110512261177481) (lf 16040583343) (lf 6510272537) (lf 3326257)) (node (lf 117108525703317) (lf 101717107974313) (lf 140202833862815) (lf 3457383)) (node (lf 121506840682637) (lf 69823216705567) (lf 16040960209) (lf 123159530176596)) (node (lf 29140078370853) (lf 1044945627757707400) (lf 3260675) (lf 29140078370853))) (node (node (lf 112161729937549) (lf 11879702697) (lf 14967070875) (lf 3277119)) (node (lf 118209782210711) (lf 11585104751532957909034) (lf 123709957996704) (lf 3219847)) (node (lf 6375596055) (lf 140200551866543) (lf 1040503) (lf 6375596055)) (node (lf 26940786663433) (lf 13758931085) (lf 3195149) (lf 26940786663433))) (node (node (lf 10805715085) (lf 3691405331) (lf 105180088500219139439820828) (lf 3244363)) (node (lf 720660063086346376) (lf 139100906021045) (lf 1908841) (lf 98966247473176)) (node (lf 53328528793625) (lf 106115691421873) (lf 68727732019293) (lf 53328528793625)) (node (lf 58827831877675) (lf 123709085524113) (lf 3408153) (lf 58827831877675)))) (node (node (node (lf 40133315338245) (lf 3288719403) (lf 1761367) (lf 3162411)) (node (lf 15944596496389) (lf 11437512784544503578662) (lf 1826911) (lf 3318163)) (node (lf 15944730714125) (lf 35738356244527) (lf 16980484301) (lf 1474612)) (node (lf 106113677893777) (lf 1630279) (lf 140203773386943) (lf 106113677893777))) (node (node (lf 109962438246537) (lf 35737416622121) (lf 5704851481) (lf 3473717)) (node (lf 116558702772373) (lf 101717107875993) (lf 1144037465621479582) (lf 3309933)) (node (lf 8117414157133615939732) (lf 106115691405495) (lf 130857723298000) (lf 1835104)) (node (lf 2751766533) (lf 181426532859980) (lf 3326211) (lf 2751766533))) (node (node (lf 148437157003280) (lf 11879686313) (lf 68725987057755) (lf 3408193)) (node (lf 1253401) (lf 105016045559963) (lf 195720318353444) (lf 3441021)) (node (lf 12819112095) (lf 7084410014100092207262) (lf 974903) (lf 12819112095)) (node (lf 10920940888539839889416) (lf 8707854109071898083468) (lf 3162383) (lf 10920940888539839889416))) (node (node (lf 14026940553) (lf 169328347856932) (lf 139103053766869) (lf 3440973)) (node (lf 828750302635262088) (lf 106115557138605) (lf 7047028777) (lf 138548666662936)) (node (lf 53328528777241) (lf 869299194305118384) (lf 1711436586065690716) (lf 53328528777241)) (node (lf 26941055131685) (lf 6107603027) (lf 3195163) (lf 26941055131685))))))
set_option maxRecDepth 524288 in
private def p2296096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c0048007000a000414386390c7a173c2e286450c1218ac0948211041611341e48507077e07ec33c85b10b7217c430180cd019e04342b082d28b6b14042da461f858a0a32305c5170fcd0b4e13a82d3053d06a628b8473035208422dac2c503e609a4397405d80ba187a14bc46d025107462908586835304a431686c70c15017600d81a90dfa001c004806f00e2016c02e801b003a074414c82970fa6002c00c85b4884312cc21441a9803606a437e427d88e615fa0d4c019000a002c003800900d2006c00f801d00de030402d805d03a201c414c8297035209f421082830c7e171c357870703de13dc27145ff8be21b5c2ff44218efa1bd437c84710ded09f613e842106d2082c32f86278dba18a213ec27d0416189c31e442188421bec3ef86f8884310843ee84210e11189e369862a8c43116c20c41a98352187e00e870a8353006c0d486fc88e3096c16081e88353017400e81a900b6006c0e8829705320304038806f0012001c005801908e2187c3e985b58b7a07bc27b85b509c5187e00480070016006430f82830c7e171c35784e309ee1c1c0f8825f04d21c3a30fc4210c3e16b438c87d70e59187e38687d70e2511c602e801d0352016c00d81d1052e03040348009000e002c00c847105061df430f862709c5187e02d805d003600740e8829900e201bc2dac5b50d5516b612d81e888e3017400e805b0036074414b829b0012001c00580010c7218fc32085cf0b8e172436486af0d1e139428381f90c3e18842d685b10d7a17c406783fd0f1a10442bb84710a391df6210877d03d2096c397477d88421c3c3be81e88fb3116c20a47d386d209f43e6c74b0cbd1df612a8067032603f239bc6d70c411cc6186828c8de71df4303462789ee18562de81ee88430b14163871885ab1c7c3eb873883f7017431081fb0f9906a6060805b00ba006c00e81d105320a5c0008627019e06a414d807100de007c0048007000a006421083690cba197c2e785c30d92181c314863b0252084413e844d0a0e0efc33c85b90c06043416a878d0dfa185437985bd0e1314040f7470387ea0ee2379c7090fb21c0a30ac71b0fb21cc22dec2c50e3d108602d805d003600740e882970002189c067829b00e201bc0048007000a1bcc13e86150c7219e433d85cf0b7216f436486030c4607ec08682d508421552383c2c70e5d1c161fa84d88de7030400d801d003e00643e986f30e6e1c143ed87070fbb1cac13481e88fa7007402e80c100b6006c0e88299052e000431380cf03520064002800b000e002400f806f00e21f8c226829b08ce0ff43f38507077e19e42dc8603021a0b542aa86c90b9e1aa427184f70dfa1f7438287d28fcf0844272862b0fcb1b4c35647d381821f4a3f1c1290c12182c2e285c70d1a18b410887e10a2e1bcc39b87050fb61cac39a830305191f6e38287d70e121f6c39647e187fa10420d4c07100de007400d8009000e001400c87e30b86197c1b481a904fa18f42e286090c561f823f1c6070c521f8609483c9042106a628c82110c5a171c305812908b611ac238847503521bfc37c86f70e3b0c0c2c441a983521c72379c6fb0df21bcc3efc6f705821f6e28087da8e6f1c6c38185010fb906a638287d70e6e06a4396471d8e321c0c38e82c7035306a407e462780b6017400085f10b6217fc310868503f604343e682d500e201bc0048007000a189c094860b0b8e18b428c821089d713ac2ca47dd8e321c0c16387db84d207c2382c2c3058a1c12313c05b00ba006c00e81d1052e0a6c0388009000a00041e484710422189c2e786c90aaa108420347d98faa1f5e05c80fa8fab0b1438547d381fa1cbc3e8c1a90e7d1f3e25985a0877b09a42a341fb877a041c0fd47cd8cea17fc02d8001021a07dc1df461584fa18f42e286090c5604a410883c9089a141c1df41d1800203340e885f50d8218523b5c31d0ed51f2e0b381168f930f4c1cd47c78666165a3e2c05f077e17843e1c6d70ce91f0615682b102d2036a3dfc38908351ef61b6876905411eee24484188f7312542c447b78eee0dca352c6a70d491ed632f83728f571eac37347b3890e1062326c5cd0c991ec637486e68f5f058c06c47ad8dda192636986488f571ba432e46438b9a190a3d4c63b0dba17da3d3c5550afa1b243d2c6e90db11e8e239857c87b7069c033405987b601623d0c6c90aa91e7e1348193070900be02f802f0bbe1b542e8479d81760a4a3cdc2f5052517a633985c180be17042f44799836e09fa3cbc04d01091e560e1827e8f270b5c2bd820106d51e46138878f837a09fa3c6c3fd0aa91e2e0c3836c8f1309c42bf82810f0f1d3c36f47858b921a3a3c1c27105011e0623c848507851dfe3bb836c8efb1b7432f477b830e0db43bcc57d0eef197c36dc6dd0db51dd61fd84d48ee7045422c47718abe06e40e684df09de1dbe354876d8dd21aca3b5c55f048207341b4829f0ed319743b3c6e90c891d9636986608ec7000c02f85af0dae17822dac5c30cbe0da22d9c0030b6a16ca3b0c27f0ebf137c3aec63f0eb71b1c357475984e209fa3abc26f050119962e686648eab000c1df85b30da219da3a9c4870b091d4618185868e9f171431e474d8ad215ea2dfc0030b8216fa3a5c6dd0c751d2602f824b0bbe1b5431841918342064403347478a62168a3a2c1cd09dd) (ReplayFast.packedGroup 6 0x177e2f6807480bf179c02f45cb8bbe017a2ddc5e300bd005e2e58016800716ec00145b78b6e000a3fac55d0fe91dc627d87708f3f0b1c3cf4873867e21ca431c50110c51c6e13a871a900f04c440348bb8bea17962f2805e90df11cc43748b984e61f0e0dd85b28d3312ac1df87c30d3116be2d780028dcf1b9c3c148b78ca21b7437548b5839a077a459c0c1085519563338654916318e4327c6e90c9d183e040860e915f12c42d248ad896622ae1fa84ce915309941298066914f18e43d0c6e90f411e5e01a8796914b035c15748a3857a0aba450c4530b49227e3c38286913b0afc15646b38dd21acc276463d807203fa2cdc59b0c79226e15e8870803b0be400e44a98952129c3e2461380be177c36a861290df02bc43748998ac615f22f2c6c10bc9225e13788148b37166c355479787f21e5a44ac5230a89127608d849c91270b1c1c348798ebe0a0a02cc05910f121ae2b1886a91231524447c3d9078522360b48066911700e407e488986920d1c033488786362052442c8430ec1220e1378798910312cc212420b84ce082a43fc35b06ba019a43ec3f709ad21ee06a80fc90f300cc042487787ea12cc26b486990d2139243ac35d10e121ce17782e290e3034c157486f90d60a02436c0c1085121ae31e859b0af921a61c483ba90cf0304432c49f0851218e135803703e12186138828490bf158c2cb45ab8daa16ac001466b8da219aa42ec03903e1175636885d490b7147c2c2460b8576182a078c07b01e200ea42cc25b06fd215e2b4885588da15f233ec67d077d214e14087a98f5203a2428c76906d9213e1798292909b13ec408884b9046137a424c26f0545211e138831d106d211623f8458908715442bf88418bfa137a41fc31d04ea0da43b48836907b09bc13f483b818a030c3b14839837a18aa30dc38d09b9173e2e7861a906f031c2b082a0906b0e84279483384c2094403346af8bfa1372316c5790bfb18b435745f98da617e22e6c5cd0bf917862f0805e90630e84276482f81720a3a416c167023120ae3308649102920a6029821a8b8f171c30d47658eca078a30cc6d30c31209e160828c8ecb1d9430c46778cee0efa412c17d06d9208e02e861690430354215481f81aa0aba40ec0ef03d11a5e28085488cf31a5c2dcc3bf0b7219e20e4c1c9065e0a7a2fdc6a70bf5206e3b285f8903309c43cc43db832a0f6a40bc0d5056120562af81cd053d1df63be857a902715a418e857b0eee0daa408c4fb039a076a407c1cd09fa077a406c1870f6e15ea405c47f0839202605482868d231ba4348480788aa045a402c1a504ce0b1c1c2465780be0cf42f286c10cad17be0b0808100cd02ce00180b30b561b542f74803895e133a400c4af08491ffe194836a8f4b1e9432746e78dce1ba431c47fd8ece1b6212bc25700cd1fee136825900cd1fe628f83c28fef020411a80668feb0a8414f80c9039e1d8a2d4c2e308ae16a23f9c5630af51fc63c3857a8b371b4c36f41b582ca04520d8c1b100c206d22ccc59b0a9616623f7c56f05ad1fb62a685510b2d1fae2a887e989c61f763ae827e8d1f06f438f468d8a62095c2a3454f88ca153a2e4c569063a15f43bb836e8a9f153c14285510aa615f420886df0b8b1b4c346454f8c7a19042e285c90dbe1a3c2a7471b8ab60ccc15047138aa215f200ec60900ce043c1a982e280030074000870a8df30ffc23084108ceb19d41df401b81761c62000c01b00021bf2306c2f305c518261a882e0868714342c243418b92183216ac35706b2019a169c4b30b49093e05b871883530d041a1406f8946165a00fc24f00cd0016304828680030004060807100de002400380050032007c0d4811b0fb906a606086f90e020b1413d82d50e5e11c4169871503521d0237cc6f90e01007e00c801f02361c4c38d47e7892a1f8e17e85888e37030438d470786ae0b8200fc01f0e0e1cca356c5c50d5a138a383c06900321f8c38380c101fa1cbc0c9806704aa14040f846098e9e18223f1c701000201c40378007000a1be637c81228e6b145c2c04001803a1c2c00d86fd0032030400087dd0e691f7e30a839c8fbb0b1438080b501f51f6e1f584d88faf125418485888f6b113c22684ca8f1b123c0ce87048e6b0004060801b00321c4c39a477d8b2e1ec436c47358e361bf2395c33f055d1c6e38387010e5e066c07e4719892a1062389c07100de0024003863b0e3d1c4627186af0b8e18fc1434001803a000438546f38de604a2303c6dd0c0d1c3e3e682868003006c00086fc8b1f14842c7470d8a1a150a384c25f0a42152237dc4cf09b205840d6461587aa0f4c2c24001800e00240378615000201c431dc2870b87170c31d46f98de60dca338c5f50d8219c237bc31d06d1170e2e187b48deb158c364c5170af5185600f86150a021cca35ec4730d5715a42be464584be07ca2a7c4110a9e15f230ac0190c29000600d80010df916c610885b10af518b636386e080030004397462b84de0a0a314c2830b5b1d74271400180320b1c2d6800086870d0c033460f8466057c033460b868e0aaa2e7c5c70c7d16d62e6860e8b631b840fdc6c70c590006038801f0012002c00281fb0e561c44000871b05a6182c39a42d38606187a0fdc1fb0e29082e12a806683f700642da80010e3d017636e86aa80030174038806f0036)) (q (ReplayFast.packedGroup 6 0x266e4cd8414910b070c44249c790821bd24ddc463137526a6143827f013602ac2a887130b6615ec231847513511efe0e18517138e09fa334c7bf09c516ae2d58669072d03ee07f815d01f5279627184df078e0e5a4f1c419082a024c388c3890e2127860e386950b5e277e04d828093b7067c4ed49dd84d20b040f549db831e019a2a3c3f50a8d2766088845893af01744a149d38c8e1d9c36d865d06da18c619283270b82172c31889d308be11a433e824b13ab1594289857a93a7172c318857d0b0215942b387c50a36092a224c26f0ab6158c06388370d6e191c32480a10db61bb43f9857d10be165422483c90a0a11da4e8c0630079273e3d5878a939b117c23486668c430a04310857c814f16543d682a48133026405385ae939711843e249c981761eea4e3c5510af527160e683290ab61a144e1c6470e9625fa0eac26f0cca190c32681d506d5270622f8580937f0e3423286af0b0126f622f89bb8ace15f24dcc57d0af60f2422f867683ab0a7c0ea827e936f0dac1b9896d064a06243e249b5848e06241b947a98f520a1a310c0930c4126ce143827f1363029434a49af8912134a4d6c5e10b7616bc34a8097050126ae0ae82ae932b067c0c78889132926a628786768dc306f427387eb0dc1269e2f081bb04e616ba4d2c32b065a1f124d1c389083922e614388b905011f661c487d89343024c20c499f8fe60ca43bf499d81720a424cdc38909b9266617f890e932f13ec3a2499590660dfa4c9c5250b1926064c0878a81b310ac212816b01b1264605c8418931b15ac4c6498f871e1a524c6c56d0f89262e23f8418931314844c3c30d0b0d261635986a8846b152429f82350a6523660de88d89307060c26549818f9a0a024bfc26f0f1d25f61ec858892f7067c133838692f302a435b497783860a1a4bac0af050d25ce1c4841492e30adc3e047c98f9210624b7c61507351d963b28372801b0034025496d864e25ae0bc836c92d305bc07f49678eee15ea141c1c70505095e135825692cb09bc19482a092c70bcc146496187120eca4afc1250252054402585d70bc117a627784ed039617a41d1495d87ea0eea4adc0b70831256633f864a92af0e6c20a49558a221b3a4a9c2b90561254620184050ea9253e13b85ae912b09941f988948f6f1edc2c0494d80f21b724a5c799036e18fc2e3880e9293250c28b86e18eb61b842bd49478f0e09fa4a2c26305fe0e1a4a1c5170d9d25061c684ff09b924fe16c808d127b0b5c16c85070216181433e4171820605c4092477b88ca1dea197c331065e16ea22ec10708b924ee120880c9273127c42f414786420db40a382d8839309d40e4491f84ea031448f4937848224d60c38372926708fc195836a8e6f1cdc2f04931872a06fc271492f848e1f12496c5050f89246648c82d6925709d440a463586661652126c635049924a61df86be8cf3091c0c2837288ef19e423b4927829e0b62492c2b511ef0e1c47b8380924706142dd4021804206fc0f1492182ea0db248fc3310541247615a891b86960ab248cc2790b65245e12181e2922b0fbc26a491384760e0a19cc33b06721782488c6950ced243e15a828c921b09cc0dd85b311b502fe08d80be9217060c1b641e184f21004308400983b600240f0490986461b52483c2b5051d24160ba832106d9240e11f831f06d511761ff845d094211420a5c14b029a165a478c56f094a23c2480c4010f4123fe0e384e291fb0e3431448fb860e23aa47cc7ab06d923de1a487fa91eb09c443948f3887a1bf2478c3370b2d23be3e6827e91db0c8c412413d8a52168a08cc119027923ae1c38381069220ca474c74b050d176633585d891cb1e0c19188e48b87170c3c148e78f06061c472c7cd06d9238e188858c91c319bc34a83a3050613b446fc67f0c7d23760db863a91b70cac19685ba91b313ec26f48d78d62138a46ac56f064601ba469c56f00df156403748d18abe073427d84f2919f13fc466c38d09c5232e21e873f05a62326219873c918f0c1c2c748c58042077a461c5290ee123061218043042122fe38a83110b1d22f621e873e90e702a4140476b90ca165a374c5090007000c31181f88dbb04640a046d7821617fc06746d584820daa369c31b0b491b460fa87628d9f06e426f46cd83722132365c55b053d1b1e236818302491b061fd84d88d770fec2a4437d867e0bb415e837d10e220ca35bc26f0d0e0a043a586468d4f00d41fc80848d3f044c439469584e616ca0f3c1e705591a4e1aa82e08d17128425185b90bd61e82344c45505cd1a1e13782a08d0b09bc14f46818b66145433b465b84ea1daa32cc65b0cb118de32d86368c4b196c31246058cb618122eec65b0bb90efe34f83be80bf1a7c02f40038d3e000a2edc69f0bb516de36085b6880f1b4420346758da21a4a2f9c6d10be519be368866e8bcf1b5c2f346678dae19d22d7c6d70b5d175e36b85d68b971b542e5415b8cce056a00bc667002d1876333861c8c5f199c317467b8da619ea308c6dd0c21194636e86508bc71a9c2f145df8d4e177a03ac6c700e919fe36386b688a31ba422845558d9e155233dc6cd0aa9184636585548a171aec28544518d2a1142203c687080d17b634584068bd71a2420345e78d0a101a1e6c67f0799178e34083cc877f19ec1df415b8c22056a03ac5eb00e9) (q (ReplayFast.packedGroup 6 0x155c3a18aa1096604c455a842901ae14c428083f500ce020423c84ce8a8f157c392805b0aae1d0c55084b302622ad421480d704ae14042a341378abe1c9402d85570e862a8425980df04f604dc169873910fe10fc39983f7155d1c6645783c280b7016c4d84659861225ea31bc483092e0f0a02dca9f00b604c42af87250576246a312c45f0d010e663ae84e4867b0d54159424b87320f0a02dc72f0e7e1c642af8aa90fb6107c02d809301421c04524841901a312041e1405b830e04c40e985570a96153414086390c821d3c32785fb0cc21b7c49a836d0af615f442a89e704460f2428b845f0cfa189431b86590496016c038833d01d2034453e47db886e1cf238cc73f0e822a7c2ae873d0abe1c9454e8aa9026209ac2a68501006e0fe438c854907761c24140850d07121c5431f81c30eb613922ecca89083104c6098870a8a730b4c39e4315890a1f6a098c31502622a7c2ae85390e7915ce2af87248a730b4c2af834b0e490c5639f843d0e7e2a8455481310aae1d0c2af872506961ce455284fb04f61a3c3a083a90a9a2a742d2806907f21f7413f84b90786143428a85170c8218fc1cc871506821d6c02884e307be124c38080a102fe0a5c008804b0bb2279210ec58912fa2a8a09bc4b3090e1ecc2c484d3026a02f2098c131153e037c13d82cf0a9615344b98741157221cc219843f0e9e1cf439986df09660fd426784d708b6157c2bf87250a1a15cc3fb85170e2a1f3c169853906aa04dc18a81ad00ee087209bc139026e08723fbc5490fee14fa55cc131153e2ad439c83f50aba1cf42598781099d2ade27d870a956b0e942ae8ab391021cf24b9c70b02622a7c13d868f12e61ce421f873308661cf42598ab187ea2abe2678aad89162a9e23d83c292e71534243875304fe143431f875b12e61392098c13113631cfc477c43d0e7104c63858aa70e5e1cfc3a0818704f6152c2a6868f136209fc477865f0c721d3c1238241047e193c36f87150afa21544f3846908be1c043e2814702621ca2555c73f155311043994aa78e162a9613d868f09f62a3c2ff4aa388fe0f0a550c55d0e7908ce11983c2953f155c3a14145828a12fa54ec87f0b4a168c25e8a9b8a62019a54cc48307852a5e1a187dc8b9f06dc12085ce952b11fc4b747b986221ee242ac54b10a9268e4d184e49527145423b4a9185f61c5238cc09301421c643804a8f88fe2a3624883c292df25bc20a49eb8e0221ae41487288c2b21ac13f45ff8a9a106420a8093071218a2085c4870c2a1052068c08d021617fc06846158c2a27aa545c43f0e65173e2a685cf03c523be2a688ef06e52a2639c8701092a1d022c7c7410b1e1c52543c2f105c52a1615d82ac9507025c05285be950302e407f80390f9129fe063897894fb07e416e4a7b8712139a417c2c3105d29e608d8116947f28fc14345d58baa00b253bc2b9052129d60db828694e70ae41474a71891e0bf42c54a6f85ee0a3a536c02d14d717542dd479b81761e6a534c1cd0539291613a8a4494cf06f40ef4a6586460db2365c26f06521b2a531c667047a09142f0483f82fa20fa403c8070b11030e13b80c3054529860de88d90eba1d623eec1bd0fba236252fc1c30fb9297623287b694b70dac52cc7770de9295e291821894ab1f343ab42a5816a0a2a14ec2a50a9a0a7251ec6eb0b2920a64148a3d05f228b410d4a5390ce165a528c0a90df9293e06384aa803f097400f4a4d89121342525c56300dd20a651e8053078504c651e813114920f0a098c2f90f9220a420a813105cd20a617c839b07aa20a2524c39909261052523c0a102fa18ea4bec97d0b0d291619986ca94871d2c36d8713050129061b9836d050e09fc12388db147f02ac34a4a3d85f2044c1734a3b8e9e1b7c37a4a398a2e070c143874f0dbe1fca51bc2711411223628b81b90b611b0e02f86c28d5f145c357423382260b8a03ec387070208cc03e888c946b17942fa80d0946713ec4a449fd8a2a11a42c049b18e961b6c143827f13622852309c0b513f9062e309818a94631fb440a4a2f89f628ba4b2c55b12c928be2af81cd1072237c2794a2d8a460f0a515c47f0b09033620180cc929709bc4a549bf89f226fa4cac30513291d162af87448d671574359497b857625ea2b9c35d135511762b9845c8c3713e430d4a29906e155632685548b9f173c13f4a278c3a076a512c00701652146428868494470bdc2c44a218f0e160250fc0610066037407e48ff871e23fa040c3fb09ae133c0408890943b13e426f4a1b888210d437e89db90421cf24bdc9db12f6222250cc33f0559285e18484970b152166183885893b70dfc1c0825513b5284636d858093df27bc508483589f220d250ac9e71371284e1c5838f0ea9284601e81ee941f0ac40b482ac941b158c2c946af871a1aba505c3550b451abe357857e9413070c1424a0788fa11623e4c7c9083528161ad82ac82bb057406d4a038aae0cac296859494030f542a449ff8eda13d24fec2f5051d0e761ea839c93f7190c43049f9867e0dfa19cc55b06721784252859693ef0c2c14549f5927a1fca4f9c18906ce0b5c10f876293e30bdc181872906461cba2acc03f01f903363d886910ac6156425384510846217c0a880cc93df07ac03e81ee93db158c42a49eb890e255a4f4c30b0f39279e2b2850f0af5) (ReplayFast.packedGroup 6 0x29541b6440f8e02103c385476f8ed61ca2207c92906521ce42078779016a0a4a213c4fb039a107c40a8a6904ee030406784270be20e7c4a784f30ede24c2518c56f14a61c6a207c70b12520ca439c871f0d1e13ec44b86470e96017441c840f09c524a600787248a3b24a428e4a2d839a20d21b8c24703020dc2512c0af0ead28363bf889893bf090452d49cd8cca1b52241c113090500263b687670652073440a89a714d21d1413b81570a5a033c2f885f5001216ba3bcc2f5061e0c2c39487410e2a15bc36a84650ef1269e3b387b1146100262f28247001125ee00980b2927f27342f048dd8ad21fa2007c00f0e8504de15f825701a60ac2007c73f001e28fc39e82bf026e034c21a873300722192211c50108452196280825703e116c63ac86390e9e193c330897a80d7158c12086f50a2e16c452d86e5065a0cac332837300d6062a403c473078e1b9444c47e984e228b23e4c5510ec113a605c87c8897f0db432e865f0f621d2c3f6827e88470fe41dc43c78cca190c1e3400f801e1cfa1e3c1b7075b237413989de836f24cc493836d127e0dca007c00f0e5d00762368a42801f003c274801d0e520c8c0db80b70e02205c3d5873c836f1ca40db873d11aa102425f84230e810076274801d012602e405b870b078e1c7a00ec4e9001e1c2c1d68741003a0a3c17987150b571bd436f87e500b713ec4a1401d8e161c7c00e85ab0e01007638588170e7a046c02d816f0332007438a8a5912e5016e20480df01f20304211805a875b003c40b870b09d2102453783ac8d7f1dfc4f6469181da1ce2274c739001e03de40b80ed885e1cf2007c72f001e1ce407b87290ade0c8c27480ed016e1c04485865d0f6223542cb85d990ca1cf2274c7290e7212fc3a081b70e7a108c46a44bf8e520c8c39c84bf121619743d888d5036e1cf225fc7390aea176207bc00f0e720ae438f870b01ee024c05b83c78e02060c1e387410ac627b436c86e50f6219943218a030d7e0dcc1438281048e269a1e3c71f01261e5c38a82fb05c20b9c1a9880681ef003c39c82b90e3e1c2c06f80f70182035439e83c70e82108c2d5805a88471bac36d81311131016e380871f09461c2c50688290e2a1bd436c86e50d22190c30e879900b6154c274842281ef003c39c82b90e3e1c2c07b83c70e8212fc2d5c18313da1b9433286430d1e290225fc7010ac61c2c27d89490ed50f1e007873905721c2c1d6c7e70e02060c1d6865f0e96017427d83a70e3e286c34788d9050e138c04d80ab078e16aa1d6c57512e62a443f441b781aa03de21583a50852106420d8453075a12fc0b080f681eb1b6c4f6405b848206dc3cc81e3050e09cc512400f8e5e016c07682b90e161c7c00780f50e51003e15c871f0e16016c076809314d6003c3804a6b812620a438a81b7050e1d3c33086d506360aca02dc72f057210bc385873d0e3e0354535872900b61c04057800f88ce003c1594a7d848e16ea007c18306360d4c1a8836d00ce197432f80690f62181c3a5812905020a1c00785510fda1a5450184a50b75016e385842f0e7a035402d82b294d71c7c07ac42f0e7a15bc19180f48ed720a438a405b885e1cf406a843b0e660ae438f831b00b61ca42b780f581ea1bc43b540f584e21994321865501ea0db23b5c56f0ed52926263836c80b70d4c1a880670fee016a33dc67b0ca5228e4518a64803f007c0f44a3f81aa04da51ec52b0c2228f2516c8a70eb127ce1b5836d048e062a4f2c56f04e21e824d8c3a5085925ee2b7827114ca240c0a3818b064601cc1b54483890604fa4b9c24106e525ae2b487a08e6f1cdc0fc493f848e236a493c173030216ea46ec7c303751afe196896a837728fc13f40f58eb21e0c1b581bb0d7d00fe030815f007e03d2467c5870e81139e2fe84e691471f343ac4855885e1ce23d5c90b0f5623523f4c7410b1f2a3c2c747d389fe25223cbc24111b91afe04e88548ba3249c49f405b833203da016c05b0dfa00b455085570abe1d0c2e887248c6f1ca42ffc5cf0e29176e420857a8ba30d2c06a88a28b9f20a43804573834a064c033454d81aa1caa016c02d0ae5152e516871489e312e42d0433d8c6e1c0212ec2fb0b0d00b602d86fd005a0afc40b8aa0826f0afc158403584ba07a2016c72f00b61bf454f8aa101aa25cc01687410e1609ec347805b0dfa152c2a6827f0e9e1b7c09b857c805b016c37e80d50e1600b439f84b305a6109c1ad887f074a0f6c43e402d8aea016c37e80d504f6153434784fb0fd21f7413f83890a1a0f1c31c86410c7e193c3b683410b8e1d6c54e80690bfe233c1ca873307f200d41d9839f0ba21c040c18467015e049419e87150482173c0ed87d3005a072c0a88a6a867b04a4034850d0a9615340fe8265009615142ed85290d7e13c428e81cb0a0e0cf44af82d70e51174602d86fd0e6601a42a6827f0e9e198431f85c70f2e1c5412085cf03b600b40e585d10566172c18d817906d11e5e13281990f2d17fe39c8a2b151a17fa4b9c4210e7d2296033887f1149246e43f889c8fd315343f4485582f227ca3fbc03500cd04de23287390263116c2368419010302dc380405b80b6155c3a18aa1096604c42a5854d026e1d04040873910e61d3c36f843f0e6614041fa84cf08b615fc28685170a92151e12f87148103151c2af872500b6)))) (q (q (ReplayFast.packedGroup 6 0x1c520c5c7f7076505260c581490296154415044a78f621d9c0a9814f0fda0a82222c4450b821a843f087c4888b0ffc2538411071a11123f0c4ab07221f82537c70b14c71bf430f871e80eb01d438a4017813e005a46ec02d11b91eb62ad87ac932f157c4cb48e1805a2382224ca55089123c627c88f0945315845144017871e005a007c02d001d1fa601687e88f5b0ccc3d6403f82d200fa35bc02d0d6d28b62b08a2c94ab158453f4979805a25e2211c037084520d62ae8834949f0bcc10a454d857a1532343c02d0d0d1a16016868494930c0c41343d787ae0e6a520c7150e3e0ae4398409d813a28f61398280947706041b949cb93e2270e15c828c932727dc2ff40758e0201d438f4929807224a2491c67913962262486c46f0a2a15e2471c52104b922ce45989648e4705d439148738916264a404c9c3112d1d1624788e28c030e342624505837a20243a786010cc21b7c195832d0a0a19e44f3846f13951bbe2b186ad8afa1ab436f4699837e16ca339c1751245141605485630afa290c372865f0c8619e4439890d1011038e0e683290ac61c4c261869912660db433c81750b8219cc35080e314761b643f9857d08de1f1428285950de21bbc326867f14d21d1427a80c709fa0e8a51dc767134e293c53440e388c215f436c876701c629a234cc5630cba197c3b387b1134e1b6c53485950afa031c062852b08de118434c4a0d8cba27ce499836d029a27ca4fbc17d0c0d235e3bb87a2802f011c0e28023002e235a4f0c31b055923c61c6865100ba23c416b498d8ff20f0c4bdc48b0b0924a60ce80b501fd244601c850107ea25741ce823491f3140401c81ee91e3186c10284e291771bd428b876287b70f6c07c80ff01a61fda45bc4310e79219e2b7872910a30bdc2c3c5890b0e11ec3fc47038a021c0a09bc7330072140409b81f280eb0c2c03a47ab8e0213ae27587148f0b15ec3b1c6df0fca186a39dc4610af91cb627d86ce8e271c4c39f4723830a1782390c2750e511c4e21e83650b22000437e40a784420894053470d8ac6197432f87b10db616542bc85290e191b5e15b82ac8d9718843854663856e1cc2310c2b7051908b611684ee8beb158c32e865f0f62290c2ca846f0a56071c2fa460788e62832300c5630c721d3c3d886610dbe16541b689330cf21fcc44c81750bc20f2428284610ccd17d63a58a430502118448845ad85fa294a2b6c5050ced12862b684a10b2d000600087428b331804086456b824e026c08644c992da1322275c0b513ed132653189b6898f1e5428b8a2087d30f141f444c58b5a20f2206c6650c860dcc1d68a7c8727145c4cf40ad872602b4208424f929e1fd20a2c8b70fdd01162b1826f065228f402286390db220f43ab87f31132004c04e84610d01011613787a0801f0ca43b387b109d61b2a000c73f00021cba004ca3b0f290006000800900de0114000800f028a1c7c20480df0e4a0ca43a0873d0d7e292c37886430c9a131441e4145801e01140a28721081a1c5a0a2c001001e0114392832904de1d04098856304de18e436c8620808b0114000800900df0b144ce40458e3e00044948329028a1cf42518a6f03061eac48588510cba197c3b387b10c0e1d2c4b2806f0b320324065856b0ada08bc3ab80ab0b5e16cc2f086010cee04342358045024d051649483290002037c12787011216197432f87670e962594060841f0eae024c04d80ab083216bc23f85f10852051406744c592ca1d5c043897a854b17842dd89e10375000600782a50e461cb4000873b081b158c1948a490afa131426488f910bd0a96000800f0e5e1c943a084650652292444c40758b7a1c04152871e80031ce43978929081a0ca400480df0c3e0c3c17b830d0e021ca438a81830ade09d43d5890b0cba198c3b3864f0f62117438d82d90fde23c408281f503ee033c2f885f50cce16bc2f2804907ca00041228074881b1c7c076892906521d8c20f84c70e2a1c4c20684c90ef1131e380826f0652037c41487290dae18e432e875705060dac1b6896d013a16bc0c484c70bc208843d646d78ade09bc19487670c9e1ec44b282d911e2165c046844f0dad1c4e19487850c7219743ab896d013a1c4a3c2c32901be1d9c3d88965038620f4320874f0f0a19841b5836d12da219c122823d098e0274200859708220e444c6486786d625b4122823d1176033a141c0b105051d8e0c18a408e2718e432e875706d602c41228483847a1d8a207c2fd09050026004873e83ab1c4c40a400980121cba08bc2e1022e0b9a004c40f001e07540048a550e161c943a0873d0e3e0ca452586f10cca219c485870090cf0ca436a89e90e2900263858a55081e003c00441318ece1ec4150886710bd002639287410262107c06f88990db21b9430e84fb00111afe0c186be94ab103c0ea871f01722a3c20c41d5801e2a7c38587250e820ca40ea8a54953f1c2c0078725065209ec54f818306da197c3a5868f10792a7e2078a6f849e1c02524c6d90dca1ec43328a4910bd29ae1fe8401019d045e0b2811683ab075437284c51131296613b80ce8f5b15bc52287ad0b2d295619481d50de2217a529c58912fa2a62207c40f0e5d109e0e68a44881f1c2c39c842f081e24a4194873901be1cf4529865d0ece269c24f84a5084d294e194890a94831ce438f80af0ef3) (q (ReplayFast.packedGroup 6 0x16441b286fd000201ac24383f50e0a133c0b7849f097d02de191872900e6003c03a871f005a16441b286fd000201ac24387b30b0e1c1404982fb02de1f82039c06b001e01d438f802d0b220d9437e810b000101ae03a871f005a16441b286fd0002130c3a0856300d61c94194826f107a185431c874f0e961d9c3d886610dbe0524342859506da1fcc0c08173137611d4117892c80d701cc03586fd057e00e403a871f005a16441b280010e06205c1d3406b80ea1c7c3a0802d0b220d9437e800109861c2c05b87010b621ca4035876a816f01d438587410ac61c7c1e386e50de21fcc2be89bb079200b44f389a90e9e198449980b7134a1f1442f814d06d902de1238a3a80e701d4007859106ca1bf403987010e3e00b405b800080e708d43a0856300ea1c7c01680730e4a09bc41e86150c721d3c23184750ece1ec433086df0d0a259442f859506da279c117815703021f12039c2350e661d0403a871f0dfa0a5412e873d0ac600b427c83a1019a118c23a81bb13ce26a431c874f0f62198442f8a0306d60db403984a884bb0e944104235863608d437e8329113a1c920ddc4f9005a1b6437286df0eda190c3f284ed037615b450e40cd91321bbc30a86d907160e3c13988430d2a16bc28786770be2033211ac23500ea1c2c39987410ac61c7c016859106ca1bf400084c30fa61c5412e87010b6221aa12ec6fd00ea1c7c4e28371074a276c392423586461ca403a870b0e661d042b1871f001e10243e9871504ba173c27f832b065a0f1c23184750dca279c497823484bb13fc44c86ef0c2a1b941c782730c860f1c0598286846b26ec3e2802903021d920a4c02d0cbe191c37587ff06da1a1403982210291011639c84310e65003e03a871f005a16441b286fd000209740078741081e1c9402280390a020fd44ae870907121c540e1883d0c7e1d6c272850d046901162c880750e3e1bf4016873906ca000439983a509f20e3421884c50e7a070c38a8521008a18e43ab80af0e8a1c02022c0750e3e1d9c459400f84ba1ce403a871f005a16441b286fd0002158c2078725008a00e4280895d0712147400786390db220f426d87f28a3b13140e184458e2a0a0e12f81ec808b01d438f802d008a0ff439e840107fe09bc19485630e6604c43c286390a1e0a0c340440f84ba1ce403a871f005a16441b286fd0002103c01c8703147e0e9a207c6fd0e660e9441088b684bb01d438f870b04ba2714392425d8dfa01d438f802d0b220d9400087390e1606f427d84450e82103c31c863f0e9e193c2e3875b0cc224c446c84e30a1a0e241c8838d0e6615543c686fd01aa1c0428680750e3e1d042ea81fd04ba1ca4191856f04e20b6416b81070a0e14722eac7010e2a09040f181db03960acc18d836903021754493455580ea1c7c016859106ca1bf4000873907ea1cf41d383fd076600640f182410e2a155439482fb0b1621cc55345558ade1fa2207c759050e1ca404980af0e020674538840f0ff1111603a871f037a00b439c859106ca1bf400084c30ac6201c4a487010b621dba1edc241048e1cda05bc0b70f750dc62b1802d078e1ac437286f111b2279c4d4885f140614543a784a90cc20dc20a5c9e90e0101d60a5827b00ea1ce437e82b906ca1644392855b00021e044c843518aaa2052127c7f90b0908261e4893c829709ec03a86fd026f267439c40ad89f61ab203ac5570e3e272c09b872500ea1d04389858705ee1ca413a830d0e2a0c3c38088670dfa164420480ad0e16244439988f109f20e3432f86470dd60db41b5871b1406052c49385f314d61e84354861b0412138a056c2751056242203ac1370e4a1bf438f87130986272c1ed872900ea1f54056844480eb0f6c39481370e4a1bf438f87130986272c1278701088a1c2c03a892906a1111613a81cd102a1eb43b38a0c87b704dc38f89cb0dfa1c941ed87d5015a1c044ef876a815b158c30384730f4605cc0c086d90dca1b7c3b387b1134e19942e2881514d2165450181b704ee14ac2f980ad019d0f6e37e8613049f158c37e860708e61e8c0b981810db21b9436f87670f6219942e285950b2e280c3ff852b124e17cc056824f0e161d2447c835191761cca127c81514b229a2056c5e107fa093c05684a8826f1bf438f89cb05720d4439481371482205c37e82b90e7a270c2b787130e161b5432e87b10b2e127c45b8ab10e6504de37e871f026e29f439e41378e820d44394856f0dfa1c7c15c89cb07b6111409b88bb00e91116394856f0e820f6c37e82b90e261c2c22285970de2199436a87aa888b1c2c37e82b9098627cc32f87ab00ba016a1edc6fd0c0e1e8c51a81810db21b7c38587b10fca16542cb8a030a5612a427d839106a7145426e43518e3e1c4c1a888510e810d4637e89cb0e3e0ae430986fd139a0d441a980670e2629f439e80690ac60ae4261860708e61e8c51a81730db21b9436f870b0f6219942e285950b2e280c0db852b086219d4222873301260f6a53ec2b9102d27362b182b9103e1cf43f686130f4628d437289cd0e15272e191872906521c7c37e87250572272c309c6130e01272e191872906521c9437e89cb0e82158c3d186df0fca0c6c3f682b9103e1cf451a805b0e1528d615c89c3886204da3f6c71505e6270a0a7c4f709d902360a7808d14691f8638f870b0f2e) (ReplayFast.packedGroup 6 0x7aa046c739011a026645e8000811b1ce43a0808d0e3e00040168505015228e42b1809913ee1c04071836d06d61dac0ba81850e521b9c09840e3800202a4016865f0bea23a204cc001005a141438580a914721c5412f856306460cb4195872901c61c0404c82f900a6295a071c0a902fa1e8c23986e50cca190c2da83730c920a9204cc31b064608cc394408d8e72008c1fa87410dde107c04680e70e4a038c04c85cf0e5209d4385871504be008c280800113ee156c2b181b70cba197c38687670c9e1b6c0f0846108de247c4fa41b784ea00042b187ff06da24140c281310e921bc410f865505ad02662ad80010ac60e4c37a8a5b047a1c8c37286df0cca1714117846107fe1e9c4a7809905b5038e00087250ab6038a073c08d0046107c39c80010aae27dc38081b70e16140415b81d70e52039c38a827984be07aa073c56300021bd452d823d0dca1b7c33285c506da08bc391846107fe1e9c13c80e70b5e0b6e1ca86f883af1c2c15b8612836f00042ab89f70986158c4ef84fb0bfe1ca40db865f00ba1b6c0f08931121a22644f384610ea906de27d80010cf224cc1b58905036e1b644f386ec836f008c1d485c10d42155c2b1864f0eda1ec42f4885f0a5612ac1ed844f05b5023620f873906360c8c194832b0e521c9404686d70e1502362ab856300460ea400084fb146617fc0be87a3014611cc36c86e50eda19942e685b50cf20dcc0db81250cde02341d180e903ae13ca377c73d08660002376c5630002243449145f986560cb40c385f88dc326844c046ad84961052324c06d0251181e17e80bc8bf327b405085d50dca071c33286430b6a26b449a806d052d17564f680a1113d108e3e6897284bb0fd421186fa82171fcc4f3851504b9009e0fc89188047000401185d50e66042c01345d5800216c6399851d887e1ce2216c323085912fe21c8732885b273c46a442b885a1ebc22c437182fa0522117c5630ef60db41b58175030a08f42f285c10d3a03cc255877c82932724380413194061d22079c51b0a2619f2053c2b701760a42011c7330002008c013c4410e7d008e3a080010986008c3948323014e074c013873902921c7c09887250ab609d416788370e7a08bc07942cf8646158c32387670c92194436d865d0dda0b644f387f3113223b442f844f152504c6000874100461ca405381d302921c7c013873901be16441b2813082930c8c2b1802d041209c41c7814594ca24141b58185028904c615b8130828b1d24112821f028a1652098c28d13920c5c1568a0f06c2274400f40e187121392053c0230e52130c3a087330e16029c07040f393921974476870081c313fc00085630e3e1a3c21f80f3097e05243f440a780461ca419187410002277c38a87330056009c39c851d06da197c33086db0bf2226422d85b10832024c07480c1074a10aa013ca8b0001008e26187410ac61ccc00082cf00461c94194855b004e1c7c1b8826f0e7a04c431c865d107a1d5c1b6836b038e03840ba8185014e26b2013c0010e4a1d0401387150b9e1ce42aa899f0a1a097c52745cf8e4a0ca400089930e81009e000839302fa1c0417a88bb0f3a1ce2011c2cf0e821ccc356871f0046009a1c7c6f50386296c372823d071e199449040278dc20002011c0010e820b3c356871f0ce61c542ea81d309861ccc1d28607085603042e7867306560cb40be80a1004e02840be80230f511b860ab870109f21b843b5423385f208ca0abc15704691b860e180748ce70cac19686f503861b941c786650c860dcc4d986728d5b1d04399800101be0adc2f986ad0e72258c38a85170dea27bc36f878109ee1f944cd46ad800222ec4c9461385ea0a322f9c2b713c10b3e38582cf0e4a17cc4e2871e8be71c2c3a08001059e1c9419485f2859f00043858741059e277c38a86130e3e1a3c11a85ce8c271c2c3a08001059e17ce4ef87150e66181c39c855505e60db432f86db0fe62264286845b082a0f5c10d42cf8002037c1b2831b0be60b3c15645f3863617cc3854607887e00022f9c7410ac628cc2f8c7150bb30bcc17045d58e6616c6000856d88721cf22aac7150a3b05f40a54209841212fe0be80a111c908261388323005a158c32e865f0c9e1ec43a586db05b2217c3c187f30d56054c2278097041111de33286430cf2236c224c9b30f86025c45c440f81421ada1e4c17d01421de21e3c3a508490e3e37a82450dca16ec32189b2804f053432f85f706e603a40138748829b071c0a6437186521122141c5230a91055e0e3817d01420db432f814d8e961b6c14087f313ce26ec1398680804713e403a832b065a158c01180270e92236c52389b3029a055c3af425d948e0f1c12386e51376269211ac17d01421c3c1b6422f8f621d9c51841bb87ae105a0c0c0bd0831055e28a8148829b00b44d98695114d05262a987610c2a143c225847681e713fc1c585150dc1033628b893a80eb145c4e3406b8e2a14043844001800201d438f806b0dfa1a3c0e1870b016f1c5401c8501050501ce06085d8801f022c308400180ea1bf438f802d0b220d94000800f00d601cc0e1871504be02dc3c08415001d02de1eb839b07aa085a039c07500d61a3c385406b8dfa01d438f802d0b220d94000800f00d6121c05b807300721ecc382819501e6219205bc0b700ea1c7c039800f005a))) (q (ReplayFast.packedGroup 6 0x2a2c38f80a905ea197c3a58a4311ea116c3948355045d0bd60ab836d02de21dc46442d190fe06da167c04f117a055c38f8725059e25e439e80c108410b3e38f8a550e49059640a895911a1013e02781650e821c0417a872906161c54167843302ae15a43bd873f0e7a12cc36a865f0db615f422d88ab15150b3e0ab870105ea1ca42b4877b0e7e037c38582b7140a0b3c20f8970859f1c0439e84b305b622920b2c1650e8107863bf857a82cb1c0417a843302ae1ca42b4877b0e7e1c041b2873d03c212cc0b241e182ae15a43bd82ce809f1d04168870102ae22f434987290ad21b2c027835d06b621fc0c882db07f612c42cf81e10cbe1b6c2bd857d0a1a116c4a6854483c30dac0f083c285b706443ba847d06c10b4621988bd05b60b4429c41658f9e08dc1af819102ca0cb450383c285a30b441b2873d0966168411b835f02d210a216dc72905b60d5c21e843f0e021cf439f873305aa12cc0c8887c86c30f0c196c48d12290cae0be80a302490ca624583238a4a161216dc43d059f1cf4152c2d30e7d00be021802e8507161c39f42798a3e125c2c242658a3e25ea127c467024908d61f98265050508ce521865e845f168c2988701036e0644360421f87860f143e2420989f6016c0dc8a270d61078611d82410a8a075e2918714836f16942d184b71535055e0ab818580021d0a0bac0df01b5055e18d88ca809f16942d188af096e013a04cc2570131039e11d824101ce0212027c5310322019c1e1848d009e1b720a6c4570f9504d6237813482930c6c0a2c13105c104d628d858082630bd438040b18ace1cea04cc037010902362d980b103820a1a013c2c50a02009a039c1c312e9009e01c864480430ae440f400180420234547800080470a7c15081cf107500060108589004e1c94194808d081200842ba800100e61c7c01183c91511008e013872500e61c7c13783290002023401186e10e7d008e039871f004e1c94194800100460f243804073804e1c9401082f70e5209d42b7830f0e02156c194800111da19743b387b10e3620dc0398596804f008404684090aea009c3808a89117e026439f8001030e008404680270e0204c438f81c311461f9c3944131804e1c04010801b01190266010808d0aea10240138a890e02161c011c023011a00843d981350e09009e04680210aea04c42c78131004e026438f800102fa02844728729038608d418d82e08263009c04c871f000205f405088e50e52023401080df151e181c20c40998042023404c81238e2a0c3410e4099800205f408d8021011a0264310870b048206e41b9865f00ba2a3c310870b0b1a143420a838909f6138204cc73f00420234011800113e20bdc1b687290cba15bc21687b10e7a155c2cb849f0852035c08a8845151e1ab2013c00102360084046802301be0d9424387b307ea161c04987530e0a1bec26780990a1a058403184150712048c38f802707320a1a091c00101be036c010859106ca0a2417b8361055502f605e898a81cf00dc38540998ff2160c401408d8e72026439c80010042008c1fa84330e7a2ab426784af049d01ae1cf83b2804f1c7c34781c300d61c2a010c00100421cfc0c38741011a1c7c013871501ce0db435f820913d5039e0008741011a1c7c013871500421cfc19185f913d502363a0800100421cfc0c3808d01ce1c9419483930d7e042e0a5871481cf039c38a874100421cfc046810b0d7e052a085c0e7030a1c52073c7410002008439f81870ac6008c37a80cd0dca1c2c33282b70216039c1b7410b80021d04010873f0ac603342f9870a804300043a080210e3e009c38a802d0ac6042c09181570e0220a4394820904e20512091c10b00021d04010871f004e1c540168023011a1a3c11a870107ea122441487290f22228c31c816f0f6224e4268410b80021d04010871f004e1c54191832d06561ca4414870102fa0284085812306e6291c0a6865e82471c2c00080270e2a1c0412f80230a020fd4050817d005a158c06f859106ca1d24034806d02461b9437888990fe6116c28685430a52164c24f84d1035a019429941238c8616d414382810252048c0e3827308c61a542cc410b8e3e000434784770dca042a013c673071d00863a08023011a158c00081750e2a00843928329004e1c2c4e4870102fa267c1b6850d0cba0fd4280825f0f62150c29481d6804f1c942ad832902ea1c5404684c308121d0400080df06ca074c16689630e5209d41678814804305d438a802300421c2c15b8130804302340a48741011a05d438a8185036e1ca401184c30812158c1d4800111da197432f87b10db622644dd89e708ea19dc33a85571406008442f82470952110a010c741000223b432f86db113211d44f389bb077e188c33b86610c3219743d8864f0ac613ec5018021004d075e2ab8594836f02340ba8715030a1d04011800101be0d942ff855502360db432f86db11321fcc1fa845b0a1a293c13286fa830b0c6c19185d90e5105d63a08023011a000437a86d90f6205d439283290ab60e4c42f816f02fa127c38083f5149905d63a086f50dca1994046800102ea0dc41b641758e821bd43728665011a008c2b1800106461ca40ba870b056e2724380817d01ce0dca0bac241111a0dcc020816f02fa1c0405d848905ea050a098c50104f1039e11d80e38a02) (q (ReplayFast.packedGroup 6 0xf2438f40a7814e0d9406f812d05921c2c00d825f01c60342096c0a70e7a00bc00d870b009e1ce40a5811b06ca037c0688781074e0972068c4bf0e79029e392801b06ca037c053871f05920342088c0a10ead0346385801b04be038c555804f0e720cac25986d306c20f240b789af0e01029e3a0804f01be1ce439280e70e7e052c08d80a30e520bcc17387af029a10a2051c31d10ae1ddc485402f886e1cfa00dc01b0e7a1c54385802f01be25c438f84370e7e013c39c82d104d60fec3c084cf082a028c258824a81470b4420a839b03860f5405189e28037006c017870b014e013c068873881e71aac3c38782814f1c043a0804f01ce1cfc236817d0e2a0d94053871f0142290c10f865f06360dcc11d84410e6614040798517144210aa079c8a109360f4444840e7883e1ce455980f30749029e31082b7062e0d54156402f8e1600bc00d8701009e1ce405387db01a32a3c0ab40a7809e1ce439283650e7e0a0c1958753090e0cb43fc873d09621164053872905be09e42d340a78ac205f418e82750f7900be00d836501be1c5439287010e8205f428b80a70e3e0b24050826f07b6070c068838f0c72190431f873f0ece17ec0fd832b0d0e03a418d8325064e00640f8823b0a72084421c8047005d029e392801b0e2a1d0405387010a2e11b42c086e50cca242c0be87b7047a09144b685cb0d060c6c37186a5088210dc39e85a5093e12e426583e90785029e073873f009e1ce41b280df014e1ccc1fa80f3074e097438183b108f2104c44881e5052103ce3c088ac814f1cfc1d480a681cf1cfc280839c81a302843ab874f0cc203cc210890a814f0e94440856c8037006c027870b0e721c5405384950686013c39c80d10e3e044439f8187038612540a787290eb218fc3a7875b0cc216143fc82d3045e0c6c43f812d01ce0da2096c96f0a0200dc1fc83a701c20ed2073c4950b0a1fe452984f1097214dc4228133025a28740738732845f1fe42d185a50a6214dc29a84b9074e019c50e84e50e660e24117414f809e1f9c39c4111809e1ce43a982d10ff2018c25882da81a30c3c31040a7814e013c39c849301a1029e00d870b0e2a1d04053871f0386145c0278739052a16440a78187022210ac31f874f0eb6198436f893506da15ec4ea8581048a08f432b85510ace11a40aa84e50cee0e243358441082e0e5c049800b10a510ae0e18517009e1ce43df82870dbe024c3f289a2829f1c543a080a70e3e070c28b814f062b1ca42b487f10eb1053e3a08715014e1c7c0e18517009e1ce4215873d06aa1cfc2d185290a62053c0c883150e6613e450e83a10d661aa2215c35505490e4e33b8567137106de34a8392822309c42b4857b101a1b643728245047a193c3328643028e1e0c2f080a5012e16ba053c04f014e1ce200dc1b70e2a1c9400d871f07b61c7c0278739023615d4544872506ca18e43b387e702221ca4423873c8037013c00d873887b7070c41e43938502025c2d941b7836e061c38a87250e820f6c38f802d04de03cc122823d13a61084150836d018a197c3a5839281e7061c49a865f0e961b6c41e875713aa070404b85b30b7e26e42b380f30eaa11a43db4421864e0c9412286310f0e0e4a1edc04f0e72061c3cd8729063a15a41b6865f0db61b221e5c517038628720dbc7250e7e1d0438a81b70e5209d418e832b0796157c15043cb8ad2191c3b386510db619743c941b7809e1c9439c870b06ca037c3cd82c9036d0e7625f83a5156506de3a081b70e290e4e41e81c1135906de02787390e7e1e6c38f832b04de00b428b81c30f2a18e431f87670eb60a8418d81b710c62874399438f8a021ccc28b81c30f2a1d7450e436186da1da4343432b8182031c210873c85eb071c2d942d389762762154c529132d013e027818484cb019c16a87468467206c1b6421f84660db210bc3f90d2d013e02788bc82af16242c287f9097211642d282df0369028e27b86ba809f028c027811b05ea2324132814f05a60d744c6847b06c1028e05188c8829f0d5438c40a385ea028c016871f0966013c08d840906ca0b4c3e78a9d06aa0fec21f84d70e66183c03d807708520aa40ab8217062e0a32051c2f509661d04027840905a61f3c54e83550a5201a41fd8729087e135c26787330c1e01ec03b80a307862004214839f0552218c385814f02af14d41ce895c829f152427b814f0d6a017410b89430e29028e2b48473014605f40ab83c107a622441d98501073e1c2c0a786b90d6a19942da86db06d205c4195857f047e041c287821e86e304a41e5857e86c312cc3b9432d85a612cc2d08237065a0b3c1af887702d226c2196c26509660b4c1e1847b08b20b7c2c442f581be0cb4464898d08f622b41d282f4865b2324196870b0e4a055c1b0872904ea22041cf816486c3037c1b2832d059a1c2c027872502fa055c3e7852911020e7c1b0871502ca09bc4b1871e86c307342af824106d227fc32e432d8e82013c0be815706c21ca42b4832c86c3102421f84330e661cf429c83f510ee140416a860f00f615241ce83ba865b235c1b6404f917a013c38042798a6e133a088c7e304f20f0c27884b908b214c42d2811106bd0bd625c842a809f013c247858504f20f0c25885a10a6214dc0c884d4859f057c1af404f809e1d02117c0370769013e45e804f059e) (ReplayFast.packedGroup 6 0xe4a2fac5170be900ae0dc805b104600aa2fcc1bf118917d60e181b68be700b442445ef87ea12aa2edc05d0db613743ec857e8a6b02ec29a45d987ee258204ec50107ea0eea046c09d0119118e2318584879f0ee41e783b6829701440a588108b9f116c259415f856a0bac49289f902be1fea2e6c197092e12d22e5c5010d19170e2808269112116fe327825c8b33041408387548b2f19fc154c2a90a89164e45485448b1f065c0d580668b1b12a4257439d87ea0ee214cc0c105320e7421445878eba0f2a2c1c3fb096915ee2b487888ac314dc2d044c58a021312140c46d0c290986176826106fe06ac0d44273805a0bd413987a101160a022acc38511361fea207c061081d155605c82c301f1150e2b4821e8a7312ac1f78956812b041404a81248a6b11dc20c4533835609b41c14523872e19ac33b450781720a4a282ca510e7113ce1f784aa89e306ac44443e98606243a1e8c3e907a113864ca88ea89b3122c21244d787ee06ac25a42b7856e0ab45078889041600dc0f444d58bde12ba269c3f50761134623c83c2899f0fbc24284ae810712c404184ae8987121c26144cd890e162a262c3f50a91130e23d83c2897f118c2c444b78fa212aa011c55f00450d462af8350850715a414141338ade04ca0a9c56f02a500ae27e802a894f156c2534443858e110a1f4c2bd07d10266030809888271404209415f82be26aa0dac55b03690b6e2ad82da85930aec16441af898606ba0d9c4c3036512662618498896b135c39f44b389aa1cfa258c4d30e7d12be267873e8957136439f41a7834e1cfa0d5c1ab0e7d06560ca873e832f065c39f44a9895e1cfa23ec47d0e7d11ee23d873e88f311e439f43f187e21cfa1fdc3fb0e7d0fde1fb873e87eb0fd439f449b899a1cfa24bc4b50e7d123e25b873e891b12c439f448b89661cfa1f7c3ef0e7d1216242873e8913123439f448789161cfa1f5c3eb0e7d11de244873e833b067439f41a183421cfa237c48f0e7d118e243873e8347068c39f446192fe237c4cb441384d2104a22bc74d0e510ebe17683ae879325fc31f85c70c721d9c0de845709f60f242624457837a13f4300444d908621e2221c573103a182a0f2c2710ad200b435580f30c2a1b643b3864f0f620792216c033123510ae280885c884309d44b54413858e2172207c0d30ab10fce28b857887d30fa40c9c1930ff505ce190817306d90fa61e8837f068e15ca1eac88907090f4615e88f687930e5411143c18636030434343b5860e0872111c1cd04de00b4151889702aa2044533822300e229b21d7c26104be064c41941179052045a1d5c01901d10e7624f859c87370f541ec8414871f0e0c1c0825b059500ae01588b486c308dc29940898ade02221a9c4650d550d0e190831f127e1aaa19ac2f50ced09861c3838104c206a2196c2f10b110cae3a786df10ad0ca61c08387064709b40d442fb858e097a173c27105b90b7e3a484490b750b6e2b787c685a711cc35742d182060b62164c38707020d2410542b18a1a29ea141c2d90f4a15ea09ac097147902c64ea8135016219da13cc4571059099601689e484bf0e1c1bf81a5035109762b782d90fde040c08286d0846706941c3422f80ba184447f81e6843f016c28b862c81eb292c07a86ea83f70ebc20d41e7880a100c4a88a1306a5022609980130fde0b642ca85090112000a0f2c13300260ccc38d87ef0b2a021c37441e3818e103a0e0c01b0e8506de3e485da836b15bc31a41b189fe23f20b3c2d504ca16940b382e2832300b427d898511b105d641c863f0eb6171c27f81bd145e203c1d584e282af1e1c3ca4153866e0b640a98596829f060c1b9414d80361bf20a5c07114cd04ce19a82d704561652096c3c10a4d046627f894281cf0c7449540e38372145c49b865f00ba1392068c2b50559029e0de81e280a31b0c297402f864e248200fc1b7038226ca00dc04f0e721c2c00d80a7003e198c3dc821d0e3e1c0417d80a10e5200bc39f88e70036007c0278739005e1cfc18d87db0b4a12e45478323078500be10e82fb0f720ca41e184b1115e06d4422401f8e8200bc06f804f00361c2c053801f0e3e03440be80a100a204b410f872908da0d54071873e805f1d0418d80df009e006c38580a7003e1c7c068817d0142014439e802f01c7169425b81750565014608d825f06ca039c39f81b108da087c18d85a5153a12e41e1805107e608d40f3808481a3006c38580a7003e1c7c027873901be1c04414872901a2046439f818701c604b208cc48902320b440d087750b3e12c444a83c2825b09c42b4836d0cba197c327874b0db60b5c16c87830d5615ec2838089089a029434041198b4a12dc06d82b281c7006c38580a70e0220a4394831b01a21cf400f871f009e1ce40718093005e168c29885a505a212240c888af096e013408c40e386420c7c00d81fd0b861d2403482d1005d034600d870b014e007c38f88290e5209c42b4804f01ce1cfc0c380d106da197432f864f0e961b6c16b82d90f061aac2bd85070112029431240d180361c2c05388290e520c8418f801f0e3e013c073873f030e07f454e80690e9224d42e1865f014a1d2c4d6401f8c420adc18582910e02024c0be82b1055a283c060831b003e006411980e8814f006c0538725009e1ce410e82fb0e520c743dc8701061a))))) (q (q (q (ReplayFast.packedGroup 6 0xdce21183730aa2259a387c02d0ab61c5a211c4230f3102ee05d87008e1b1fec3034709877e188a309c6130e0101f603e80f88e0b2a64380470380021cba37dc25b060e0e1a182c3050e01188623d86208017002c53346f9944a1c0223bc4770e011bce0508700832b0654380444d88e602bc22646f183061e5a0d1c1a30e011bbe3c887288dd7138417145f38b1e098a191c32305a50b9e0fc82e6803f007c2dd425f85ea097a193c7d106f9094615e83070be615cc1a3825106fd00261378008864b1d0418fc0a30e490b36166828c83b319943178369118208441068321063e178402481f70ccd03a623c8956800b05540a880e90d8e07640024157864e0c94137874902ae18c2194c33310110c8e0d481ab0651097e50a89fd0025056e175825e814f006405340cb8196056a12fc6eb0646097a376c3530f0e1e42375c3810326097a373c95f12151b861158050872716cc1c9401d8142007236ec50d0daf2984394400789f6001a369c07b074e0ee227ec4fd1061022e04585ea8da3060c23686f312150ed624283c2873b0ed438a426384c61c520fec1fd073901660fe80588b27164c38a46cb930e1c52130c2610e291b264718714875f0ebc38a4117822e1c52361c8eb0e290e3e1c78714825b07f409641d183a21c52013c0270e29183630687148d83216438a46bf90661c5235dc8c70e290df61be87148d6722a438a46af909e1c52350c7090e2911c62388714809b013438a425384a61c52128c2510e29149e0fe852686230c4438a425b84b61c5202bc1fd00ad086e10d87148433086438a405380a61c52292c5250e29085610a8714862f07f418b431983fa0c62290c5210e290bce1798714860b0c1438a42f985f21c52185c30b0e290bfe17f8714804b009448b469793321c5234ac9630e291a4e52787148007071c001421384261c52102c24300a108062b48275039a2054323864b0ca21b6c2e382d70afe081410081da8d1b1f44161824d928a1c52003c1cd132e06f435c86430c9a187441c80070445017e02f824c81cb03940ef430d861a1c52341c9890e291a06444837e8c4312a425845618962020c310440b881610041ff83350c51147e323874b1449130e26185850a3e0f0c24684af0a3e0f0c246856082a709c40a94675912a1c52339c48b0b4d19be398871483ab11b40ea449187ea18d2152c48b05490bb6248858484c7098c17683828cc712dc22984b48cbb0ccc2ce4659850219563ac81e508be174225bc3f5096d0fce2b183f2850309bc14045cf8b9e15fa2e8c74f0dbe18e4327876704de158c19986ab0e9a1c6c23485d08b37166c3ac4645848219941b98179136a0dac32188191106195a31ec3f5095d18d605884b48c5b09d419987ee8c4b284c27145f391f61c522f6c3fd145117764f387c48b7f098c38a459590fe1692285c49110b513861768714894f11b44c141d59216197432f87670db60752025c04b0bba19f2225c46d0895129643f82ac8897060c3db4235846a1c52183c3070e2910b60508976880f05e40c485e0845b08c411643e98ade166416c433b88821bf20bbc0350e4903160bb833b0189056e19382a0818b031425384a502b50ec605c82c50c79004e2b285670ced001e003801303bd09de13b890086c315cc3fb887a85a70e041bf81970ff50afe0e685f2857711fc20a408f811e031c20342b7808e010c13a825c83d7209c38540998a5607dc28586550fdd00f61fc8098806b1c2c15f8035007a1ce454286fd1516222415d886282a7070c314403d807a1c2c15f80350dfa054c54287410e3e0aec18d888906960cfc03487430e52218c32c821d0e661c041838715014209c40e184f9050a005c2df863882a700f438f870b057e10b401a81eb150a0c6c444834b067e0adc0a981ab0c15054e38a82bb02a611b4380830509c1054e0348152856f0cfc1a5888900d20c6c22d81538e5209c43a18563005a1aac36c864f0f62054c16b81330b2a142439b41eb8e3e102401682bb0dfa145c15b8a190e5209c42b481eb0d521ac43f287a10c861b7c51b857f012e112c54185ec83d71c7c0e182bb09be13dc0f542b78dfa107c1d381fd0aea10dc21c87330a020fd426283b1025a092a01ec2bf0e1610b401a82bb03d20fa40f5891d056e034401e807f1332209c18087010e2a1ccc3a087430ac613dc169873906c215141cd852682c7058c22c442d8e160afc105870b0576283a15fc72f006a04ee09d86fc838317f43a6413b8002070201ac70b04aa1cbc0008743057e00d4399803910ca018448d40358e16110c20f83a7006a286c09d439d901604b209dc2550e5e00043a182bf02750616280839c8277246c13583fb00b100d638582550e5e00043a182bf085a00d448d4085857221d40c24059834e00cc04280ff00b204ec255439d80720e72221ca3f0e7902263ac80890f050f561a4887080b3016425543778fa203fa164c4f91199095612a82c9057e0f54105837710e1095612a84428c3311b42c043d5857e07a4221803307a9065623b895a8163069c0ca8066811b1b6c04680b0854b0a942d080830c3212c2189c1fd062518862d085a50c3321fc16a8237059d18560d383f709690ac615885848c2711bc2c4460b87f612aa12ac2550ae5181e3e883848c0306dc287874b00ba1b6c13f84e3131e) (q (ReplayFast.packedGroup 6 0x61c0008743003600b400e865f0c8e24d43c58679047e0014206801f0cae17943728641039a180c4de8341018604343634005803a197c3c589350bee061c0008743000a006a01dc0df06ca00ea176c48d0e85035e06b8497085102f6027873901be0bb423f827b0b120c4405e42ed87861494176440793fa26f424043538156026c3aa4343824a0d0c094435184e22a3c54b4343808e1662192c3ef14010c3650e84df09ca1ccc27b838909a50c2e13a83330dbe194c17f830107e618b438084750de50be62868517119d02263d8864f04e200b404442df857a0b0c16387250e3e220c38542d587ea1f44331429f863a0a7a152c7070e85088614f8221080d0a3617c8700809726ec4f389fd0095007e00f82de8437122c3a141d584d2121a0c0c0a114e9059e3c8874f0dbe19844f389b506860db20b2c1810e3d03ae17f825b0425039e39788130e4901e6075802705861cbc03c873901720594073830b076a10620b2c0790e7202e40ce802705861cbc075830b01cf01e4283873880f31a0c03c802705861c0c3a180e70e520bcc2a5816502ce12340d3c1a70b05059603c854b01ce1ca417987410a1a009c16187030e861cbc3ea80eb0e4a05940ea8529132e284435a41d58b520c6c0ea85fe81ef250439940e78e82009c16187030e861cbc3ea80eb01ce1c9203cc02705861c0c3a1872f0faa03ac392807905e60c3439480e70e8101e601382c30e061d0c03c80f682cb11cc2ff407985c21a4c10d807905a903de01382c30e061d0c39787d501d61c9439480e70d961d02073c0e70c8e1b6c18e82750ad20d4c07b4027804e0a343974027852202e439c80010e86059438580270e660e9421d82a482cb13ac380866f052202e439c80eb0d2a00043a187410e4a1ca413a831d0ad20c9407bc35102ca0ff41cf80f686170c2c179830d0e020c9439440f789b21cf2075c69701ee09ec52087410fda1ca453b80b50e0202e439c84730e061d0c35e82b9094a1b7c2e280b90e72024c15c881712a61cf41d380eb07fa10c420885d90e6503de53b80b90e720ae407b414382861c02240c9b7047e1f1218fc31f0e51056e161815a88f7116c1f944638a3e2912216c4a909690f4e2bf87fd084d0f1615a892509e20b4a1c6c42d0e3d0a3617f828c862b1c7c34785d50e020a8434f831485431c9438f868f05020a1638086550edd094e27f8732846b02bc2398a42845f120438041f985d60c8a0d8c9550ea9068623c83b4832314d4380414d85860bac1c0413d85ae0b640fc81070e11032e231875881931c0c3a181b10076032424583c307de12d425780b107b214c42a2860f0ce50326381874301921c9401a81d303620f0c1f7873d007601143a080cb0e66140c09e852914161b7429f413d8742064428685170a9208d4359887f01a60aca065c3a703620f0c1f7803b0e061d0c065853101621244279848f07a6062a065c7030e8603243928035037a06c41e183ef0e7a01143a08a0b0e52298446e850d0a2e0ff42a2873904a6121426a40c980761c0c3a183a701920c6c0658733030a1c2c09e8460819706c41e183ef0e7a00ec3818743005a01143a0807b03ae053435c8643019601942988592829b13e41d08a2d09da1c2c29485470a89032e05884f3090a122437c873881930e9c13781b107860fbc1e2873d007601143a0872f0e061d0c01688090e16061439983a109f201ec2a381d70a8a14a427685310d721ad4058864304fe193427c805d11fe1b6c137802d01960a8406482f50fea004c034822f00ce143c24785ce80f7070c2c3883c807706c439786fd009e1ce41da872f0dfa013c39c81b10076133c1e1403b8e5e1c0c3a1814d036200ec39986fd091615b201dc6fd037a1c0c3a183f50bde12bc245803b0da6068403d84f70e020e9c0508711076500ee0e9872f00761bf40278739074e092c1d941b18e061d0c397848d03620a1437e804f0e7211e431e428587ea1c0c3a1848d01be185424884af0b2a172c23c87250e160f2439c41b18e061d0c24680730e7211e42b0419d88f21062039c733081201cc0d88505015e1c040ce847d050906c631c873308621cf40d8832d887e1bf20d8c4a9085203540c0c7570e4901ce399838d008a1d043b3843f0dfa060423e84530e0202bc039832d0e861c0c0d8872908621cf421480c101aa1c6c392432d8e660e94152c4d9116d06c61d78327058e1c94385826f037a06c2039c51703860e640394181887e1bf40c087d1050b12c425488b683031c0c3a182a5116d0116142847b099a1aec38e8181008a1bf438f873903860cb439488f50c7e1d6c26182c985921cca261c4c30e86011437e81810e720a1423d84cd0e3a1c7c196872911ea18e41fa826507fa163439e432d850a11ec19684cc8c43140c2a44045850a11ec26681810fa212dc31080450e790606266828508f6060425b8a9483030a1423d84cd0e3a1f5c0c044d587de13542794285850a133626187030e850a1614284f70ff21334134854907de0f0a266cab70509121e3e8889288c718e4327862c881709a426242858ff20f0c2438713099a0c0c38f82f10e52285c38086fd0142118c39c84870d76070c13882850c7e1d6c38a8639078a130c3a1840b04c91c5628884de8e271f4427946f383ee0fa2211c3090de61d5a046c74b0119) (ReplayFast.packedGroup 6 0x11e40b184b1010606b2032c06503310646208872f032213ae269871e832313340c8873889a7001437e441189a6032438f87410822137e187858889b319d41e143c5854a0f14033429d82860a941e2829c89a7032438f80790e5e1c2c12081b90a2e02d44268a770e490d6611b835900cd130e16888050f3e0d5c03344b98cc21b7c0a7890b048a18c21abc35708dd103e207833f0e1912561ae8494894b0a7c54242ad84d60ab218cc027095d034e15e83d10e1a0c64069872a89230af4303437789ae0dda0ccc35d092106360cc818d00ce0a3415243f188ee0fc41fb8956893b0dcc1c1835d0d7d125e25e838286ef12f41b942338ff608ca03ec7d100fa0dda058c0b109550a3e05a828e88ab0b0c180819b07020e1c1a787fa883b0c0415283c50d7e019c0cf838280a70f540298142881b0a7c06843dd8d86063c0cf86bf0d010f660cf806687af0f7402a426784ce12f21e9c31b0be10f161ac810e86f7162416ac97d0e09043e146810f05c50a76026806684db015410c425984da0e12126c29f06e1082614f8384840302ec14940e5817611dc20e83d7028502c601384b50a8a114c1e48298812f0af404b870c80b3181c18c81a907f6016201dc21b0725009e1ec83c3004e1c0c031825904021c7a013c40d08a601143a0850d01621c941c9802706e61c7c135803b0e5102c623c8739081a114c058873d07260dcc013831b0e3e02bc43686b68163114c1c984790e72107c2298537053612d4058848e80c701143a080630e3e0fd4286845b111e115423c812d05aa1ce428285bf0dfa15ec21987290e7a0984270842d06f20b92031c0450e820f6401381fb00c60ef438580e50e4a0734126854b093a08240d1830112250936286845b08a6115409683610c1a158c1e9420188f201cc39c406383f6009c1de80e5156e018a072c3d9008a0b4c1e2812d093a0c02031c45b0a1a009c1de80e50e1607e418d804500c609341a687410ac60f4c392406383f2009c1de804500c5039618d837901ca009c1ec84c30785018e22d806281cb0b0c15a81fb004e0ef41fa850d008a0804385842d01ca1c9437e854b039a1dc4366805b0a5a090c35486b10ece187414e85f91075039628686ff0a961c9c0dc872d039a1aa435887670c3a039414e41fb88f2223a031c0630e4905ae1fa804505861f4401f84b502d6114c3fd849d112202e40fd837684b30dec1618259094a11e424b44a586f60b0c12c803f07b2011425242598d1a0f6412c84b886f70f6419684d10e71009e1ec83c3004e134c160870b056a1c9422a845309aa14dc286845b096a0dec1bc858f0536158c17283d387a61ca226ac0450e81134e269853707b20f0c3818453053618d2269c3d909a5009e1ec80450a4e009a169c2ff0789009e01383d905a60934269c3c308f21ce4266c6fd009e1cba169c23705361c0c17f82d2849b163c12644c388a60e4a260c1a306020e1a25cc0450972075225ec34f069a019a25dc7410e661c7c1f985fd079512e618084a589d212721dec50107ea0ef20b5c7d1096a114c0b58555093912663e8888907f612d422987d1053e22241a483fb096a205c1e4449787b20114346803f093a0966022812c807f1f4418082d3070e096401f87fa892b0a7c1b9449386020f1201fc16d092202d401f42018e720b0c24740638e821ca4100870a80c3018c03083630a65123e39e84330df90cb6196873282c705ac0b1447f866615bc31c863f0c9e1d6c16c8715020a041c31242b188fe0ac4405448d8e3e0c0c537448b858e066c1c3448988b6119c184858a890f086c21443f986b20d5c033826b07f20294350850d0ff2122438f81c3090d122617b86891445121e01b83f90e4a1c7c1ed863f0eb621a20a0c04d02810e6e1cd89568903086c212447d8a520e4a237c29b06e10c4e14d80668237046c189431782360c5a0d7c11b035d06ce08d81b28863046c24c41ad823606b218cc11b0631015608d8054822b046c08a414182821c0209fc13f0e010c461888700882311bc380440d88fa1c020c6c18d0e01063e0c78700809b0134380413982721c020cfc19f0e0106660cc87008337066c3804407892a1c0217ec2fd0e010bbe1778700861f0c3c380430986121c02180c3010e0102d605a870080a7014c38043d589261c02089c1130e0104be0978700821f043c380412b82561c021b1c59106c50f262c884c0872716843a143738b4a1d0a1b8c5a30e850d862d3874286bb123c3a1435b89761d0a1abc3570e850d661ac8742869f0d3c3a1434d869a1d0a1aac35b0e850d2e1ae8742868b12e43a14321897a1d0a168c3450e850a7e1a58742853714c43a142998b3e1d0a135c3550e85088e0de822284570a6c14c40998ae20262001c1c30005089602783c8840b0894102421784ea0a7a0b3c55d09f903ce15e8360817b0bfc41740a584d6085a04bc2bd07a900ee22d84790af602bc39c401b84561ba2002c00500360d94266401b80021d0c00280bd0036061c01d89730cbe1d2c2d686ee807700043a1801b000a02f438080a10de100163a0803b012e059c38080a108da03cc00240978076061c3a080010e86006c12089370f2e0dcc32f80a5012e146c28986db0725059e3b7803b030e1d04000874302ce006a086c47506e1007e19082d0803b279c4b68406800b))) (q (ReplayFast.packedGroup 6 0x1d0439c802102de0234232871f09d606f4376872901a60632068c7410e5e01fc0b78739003e023400e813b0e3d0236120851714b901fe03f803500fe1cbc39c801f011a1c7c3a080218276090423287350dfa1b94332836b06360084076408d80fe1cbc39c801f0e8206f423280d10482145c39a808d0dca197c317864506d608a410640d188761ccc0de84650b361ca413584d301a2060c069c0af033208d42a7863b0c82197c1c88395047e091c1a086e681a3043c03b86b3009a1a9a03fc07f0e5e1c2c39c801f0e821c94232813b0482145c39a881308961b94332836b06360514394407f803e1cbc38f87410e160076392897f0e9e198436f89b50039007e022801f0e81015e13c8140803f007c0698372803f015c00f80d3069e12f410581ab01ee03fc39e80d108661ce40d084b300fe07a2068c1d302ee031c168872904ea15a425e81ab06360b041ba80d10e3e191c0f18a550d6e194439c809305b211dc080813e81ff120426b83a481ef1bf400f80d3034e12f2069c21b003e015c069873d06ba0bb421c873301ee019c14d83bc81ef06ac1fb85c30955037617f81ea81a70d7402b801f01ba034c3e886fc81bb007c02b821b094a12f40d586fd058e287a069c20b070a0b1c37e40c98ace159429140b187ea02c204bc29b049901c624284f280cb1a140ed81df066201c202bc01f0e161d04064806501a61c9402b815f0e5215a4519405780ae1d0406480650a2e1c2c38f80970719034e38581850abe016c0e684fb0d521d9c15185511291034618d82d10e4220da032c0c90e82019402b801f0dfa0374392829f01a20a7c06940dd8dfa007c3e8870b03720a5407b871f0586155405c84fb01fe00644eb861701ba07340ee40dd8fa208ec1c2834f097a037410d81a681ef145c0a640c98e16019402b801f01ee0324392840d0e3e1a3c05082870c721db40a5850d0b7e059c1fa85450536163c0d084aa82cf1c2c3998503074a1504240852902ce1cf20a5c70b003e1c94206868f0e3e028404b8286819303dc3a0870b00ca007c0a5871f01921ca413a8185032214342df855f039a05f415183f50b2e192a0c8c185003e0324394856904ea1c2c2af81cd09f60a8c2ed8646830b030406384870e7905f639983a50872120439e414b8e1603dc14a80df0e82015c00f827b005a06f408882cb0c7218fc3b385c7029a143c2df82610e52247c0e48461039a13ec0a5414d84de1f7438540f7803e1bf43e880f70e4a0af40be820881ef04ec38f802d0e161a3c00f836512fe18e431f87670eda171c0e6880909f60afc408822d14ce0554038c07100bd025e31f875b11b1019602b801f0e161d0439c8065012e053428b873901ee1ca41688373043623220a6c0570e161d0439c8065012e037c00f82ff081a1c94064872904ea03dc28685bf065a0fd42a285290536265c2c786b90706193444340f78ad21ce423984330afe1cf436f821b0fca0ddc07b873881930bfc16882a50b1e127204bc473003e04ec37e87d1012e150c394409785a20532032c70b003e1c7c3478097030a019204bc51709f61132032c01f0dfa1f442df80650e4a0af41044065803e25fc31f875b035a0ea425b83f500ca009c2c98529000d01f6498822280af007c0d180c900fa11dc04b83010176050c0dd84ab07ee0fac02b409780fa11dc064801f03461c7c38587410bde094c2fa407d80fa007c39c8725012e1bf40c2c43f0e660ab44644097803e0a7c04b407d803e061439c807d0dfa2a2c15688c90e7101f618080b5058601f20c2c0c90e3e1c2c3a0826f0a2e1f72064c0c9003e068c1828477096212ac1ae86bf07e2125a064c01f01920c140d18725053e0e0c0bec4950d7d03260be801f01921ce43a081850e5209d42b4819105320ab610d8376853316c40be4191803e1cf418281a30bda0c6c24e418585a210720bec01f0276032437e83050e4a057615e83dc827701e437e40c98e3e007c18281a30e1616fc1c1803b8636202200fc03b0e5e007c042c1d3027500ee01d80c90e3e02e40d0841880771cbc39c804f0dfa1ce4042821b003e107c22180c90b7a057439981a70075057610d83a9078d021600f88b70e660e9c0c2408387ea0c642624077851a0f1201dc077043600ec1ac837280ef086c01d8373046e0b3c1af81691115007e38584d503221cbc15680850dfa05f400f80770482020c392805b0d521ac43b6866506d20c6c1b8852902b901de0c88085055a1c9403b834b06aa019c1fd82b30532133c26884ae85670d541a5806709b20bb41c9407781061cf437e84390e660dcc17683b500ed057639e81670e660fd415980db02ba0d7425a401f8e5e007c0dc82410a2e213200fc2950e5e02140c882ad0dfa13ac0b18729010615a418e82750e7a20dc41f86470c9608fc12386510cfe0b5c00f85c10d8a265c284852e833b09ac2f8416385e60b32042c4d50aea0ab4397819107be02e403c819d048202142088724810b02e40428a73062e29e40b1441180f2145c36642ad8e5e1ce402786fd09aa0f7c39c872f032201e412084fb00f206e423989d70c2e076c10f81cd0ad21c9439482b905590f7e064871e835b094c4668732833306f44ba418b873e062a0b1c26b05d101de2f783f502c206b417680770786092c0eb83de8107086c24384cf0786) (q (ReplayFast.packedGroup 6 0x11c02180410e521bdc08181050905010628083f906ae01b41b94013802600343978041061e017402782010e710176187827b14c50106397871f000a1bf4007871f0386004c00681d3003e05dc1ed863f0eb6010420380810b0a14343fc80e103f9010639781d302ee0f6c31c876700821a1c060863f0eb6070c39c82c90a02215439e805d053610a4036c34506421fe4052806680bb0dc41c9816d04ae15043fc83450d21010618e872905fa0dea009c00f001a074c00f872f0e8205dc28b80110026133437e8739030e02ec00a872902620a4a00ac31d0ad20782009c01f001e1cbc006874103a605dc00880b50026187c00a83b10272106200ac00f0e5e00340e98177003e004430f81310e520c7413a85690a2e1d3436c864f05ae1b7c3f28733002a07fc50e401583a605dc008861f02621ca418e82750ad2145c3a686d90c9e0b5c0fb81f50dbe1f94372866505061b8c1b7818902f216ec50e81c5040616cc08487c508d20f8c1c585e280271cbc3a081d302ee004405a87d50e72119400981310e5210ec39980390a0200542e4823b03e500563ea896880271d040e981770c3e004638f83db04de1d3c26386610dbe11a422f89e70991003e006801f001e1cbc00985210d06074c0bb871f03a22a443948011003a1ce2008c55f0306119c51280af0c7219043a787670682198410b824f02521bdc0e7810300da1d22007c7410e5e003c00f800d0a8e013c39c800503a61c7c0bb810b01461ca41e982f30d5e024c10980410da1003e3a0872f001a007c0e986fd027605dc38f826f005a017439c800f00ee143c28a84db04fe18e4320874f0ece0d0433086df12da26f433e8667136e181400a836d063a18c4394806d002211b42b5829680ef13dc03b86fd00fe1cca03bc13b0e3e00b40e9817704de021c234846d08be023413f874f0e961b7c4f38076810f04ec38f81d302ee09bc2c08087128d003e02e800f0dfa02dc399407f80721112008c01100970f54010c22f0785003e02585150a1e04ec38f802d03a605dc137802108da117c2bb8677001e01dc36c86e50c8609cc41e400f8a2a143c016826f0e9618043ab800f066901de33381d30cbe191c4db801506da18c418e806900ee1ca2010c04b0a2a143c09d871f03a605dc05986d90dca1b8c3b386650c8616d4352883d0eae071c03f8183029e242c1a9815707ce01b401040b38a2a143c0bb89bd016603341a98a42819b26f42dc869d0cbe1a8c4b689b7121618c41f38435095a129a059c6ab0c6d012e09d871f0dfa151c0db808d010e012a046c13b0e3e071c0e9817708da023436c86e50ece190c03f8756811b11b43a68636810f04ec38f81c703a605dc2c086d90dca1b8c3b386650c8616d4352896d0eae01fc0c1844b1216026c0ab82f507ce01b434d8435094e049c22784ac80ff04ec38f81d302ee02cc0438687063a18da02ec6fd0a8e10ec025c733007214040f6401586ce0882008c28d01020042006c70b002a037c006801f0e5e001402781870e3e1ce40258123043a0bdc394865b0e4a017454785850ff20d141b984590696045202ec4fb043a0bdc39481230372090454785850a1a1fe422387c10512023415840218f6a049a00ac00d0dfa1cbc00f805d0306008400a807f017229dc10e82f70e52196c392407f801a1bf4397801500ba007c0c180210e7201fc15c881701da007a046c1d90d6101fe39281b90482196c426872905ee0be202ec00d0042012e18782d509bd00863978015001a008400f871f00961ce400e81b90a1a1fe44c582bb01260e241cc8976809702bc37840218e3e003401085850b12143417e86d680430cf40064015802a003439c8521003b28ac5468584802b04ec397800d003e1c7c01681bd002a060c0cc80af0c72190431f874f0eda0d043ad8661049e10ec21786fd003a1ccc0c184090e7a1b2429080d50e52161408184fb09c60e2401083ed0862114c214402180420dc41b9852905360c840c584ec80430c6c1a583690b26091c29485e8803b08943924015801a004e188837a8023063414e400d8e161d0400a801f0e5e004400682410a2e112a006c005003e1c7c0c380df0026067439488570dca199433c81731206003427d801c801b17842eb88570dca16d4236850f0a2a1f140838127001a1b1a00ec18708da215c37285b5012a1994481867902e616ec34c884110ad004e0b1831e80230054397801f030e013c00e80cd048206e428b893701c61edc32f84690c4e01740098211023219ac0088396803b013c39c800502161c7a00ac70b0e821bf400a801d004202e453b401d802a1cbc010801f0276090428b801d01ce1ca200ec2410a2e112c2048725003a1b9433281490da9007628b81b9048227544e089fd0992197c313805d0422046427280110a4500563978021003e0074275801f0e3e06f400a872904e215a43c8859b0c721d3c234845f0c9e198436f8147136a240c2ee4015803e023403f84fb08da06f40db850f0a2a005436c86e50cca190c4da890b029e1e3c1d6823f0aa2154c2dd867702a205642284015837a06dc28a850f030611b44de89a90afa19043a787eb068219844da890b029e08fc3e281510d8e049c00a804a811b13ec2fa407f810209ac146818d05c6014c08983c2803b007438f40218e160344397807f003e) (ReplayFast.packedGroup 6 0x439780290e81002638f80070e8200140048176800f001400080290e5d00160028007002a0bfc2df801f0092007401e84fb0026012c1c1840d0e4a0a4c02382e10e51011e04981cd02fe11b406f804d132e14a41b08161035e19d41e180470fb501362b486b90d6a16d430e86db024a04342fc857f0a1e1662025c40d0e4a0c6c16884bd0e5201a42b48275102a191c32586510cfe0b5c16c89970a12040c3704047868a0dca009c007002a00142df82ff008e004c1c14047897a01342df82ff042500f6002800701ba005200ec0070276005638f801d002a0284024801f08da05fc0028007008e06f4143864106820494080803d053e012c00f8049037a0cac143403d803a007c0028007009200f400a404b8dd61ca2023c035007b02840bf846d0e4a059431c86410e9e0d0436f8437024a040401e872905a21baa01ec0a102fe11b4092802d0ad202542bd8107021a143c2dc8421087a17aa019c12b05c900560038005006600540e98007000a0c1400e80df05960a7c2df8383031e067c04b8066802b001c0028033000e0014182801d01be01243858177006a0054009838e802b16fc00a87290ad209bc182831b097a0de4026803d0e661474025804d0282050c080809305b222c40b24033860a16fc023401d80661bf4002801d0e4a1c7c003800500ca1ca416884e105c1019627d8005000e25fc31f85c70c721d9c0de802d06ca07240e6806480671bf4002800700661c2a02ec42b0e6501260248741000e007c09188ef027500ce163825b03d200cc25e83850ae60a6c11c404980921d04003839d000901263a080490e7223cc00f404980921c7c02e80df00de01b439c406f800a001c128872480db02bc27d883902ea18e431f87670b8e1d6c03e405d800e0014008870b0df61b040d284bc8027063c0cf801280a30c140ae404f860a096c2454049800a001c012c0250e81010e4708676804b0c141bd402385860c041474011858e1c2a003c0430022001c002801f0dfa1d0428b804900b61aa4358861d0046017439482d102be1c94461837080471d9c27d81b9081a1c942af81cd109a009406185f90476005439485b30045012600880070dfa0124385402384ea0cbc0114049800a007c22087330a022772023c37f070e067c25e4043800a004420680430ea2143438e87f90e4a114c23e8770808700140088a490e15004638f8011008613ec2fa87408087004438f8007000a007c02184fb03861bf40c0817f014218e4320863f0ece0d042e3875b004a2554367850d0a32011c392829f00921ca41788a87043a0404127873880931bf40c08641068202840bf83510686122439c40479012118415f823102aa0142021c00500530c241bd40118e16001c002801f002200a4020c71f038605dc3a086fd005e145c03d846d02fe0284320863f0e9e0d043ad86df025223bc272857f008e012420480c880731c7c0bb873300f61d02017c71f107a05da014c71f038609a40bb87410a2e20f43a786df08ae005616882ef06ae0e0c1b9816107b100460038005003e004419d873280231c7c37e8177002a087421184370c721cf43b3801100da10a41e08372802b23bc37e4011869a11ba003c01f000a001c0088015058611540ad87330e8211b439485170ad215fc36f87e50c3604da00ac00500220b0c181804106fe064c1c0401386260dc2008c007000a007c008801309f61c7c3998741002a145c0cd846d110900563a080150795004e0088007000a007c38f873308761ce410e82f10e5200bc138880908c2252c3ee8231066200a4288805080231c7c0038005003e1ccc385817704d2004400987410a2e0f2c23687e50dbe15fc2b484c30e51004e38f801f08761ce40e1850b0026013c50e401384de297a008c01109161d0417785170796070439440078026001c01c8005003e1c2c0ad872900ba1d04181804307a21c9202ec46d0a85010e0028013000e1c2c16187510e3a0c0c28687f90ee2114c294836100830d3c11984bc8073115400240078026001438f83a901be1c2c003802f8e4a007604b82bd053e15cc12c889b00cd001e0e1826f12fe001c40486390c7e1f743b385c70a220afc408815504090056358864311060b7c392829f0ab1004e20980048023066c16383090702099c2454005800a1cba007c04907c60f32006c20f023e0b72002c005003e0034007873306761ccc21d806f0e71003e0088013003e003c006801d0752060c0e986fd099a05dc3a085170c3211b4225801509721b9411e82450e521f9433285b5104a00bc18d85bb0cd600e4093810105d100e60238049040e0e5c272401d800a003401c8501058a07ba008c00d010a0014008873901720034162829080230044399843b003d00460068005058a004c00f803900221ce405c83b1131603ec3fc80a50365004600685010072007c00280130812004400e82570fbe0eec1f6853b0a7a0d842c2835b08610076162842a802300342808039000a0b140f882570c1e05a407e40058e3e001437e8013001e003400f801d03a61d040088176803b1c7c0218739043a046c0e181d302ee20f431f875b00821ccc50e850d0039010601c850100820e9c1db83cf07121394027c50d14560f0a021c1d302ee1c7c05784670386060c41e86410e9e10ec21783410cc21ccc39e824f0252)))) (q (q (ReplayFast.packedGroup 6 0x1c944bf86390c7e1d9c2e3875b00360ea427d81cd0446002c271401b802e0024006801d017a1c7c3e8872500e200142b1868f04a61ccc00784d112fe18e43d8864f0ece09bc0028563005a002425884ab093e0fec00d87290666032c0e4859d0a1204f2007c515001d006e0d48262801b003401c8009001a006c34b871f00461ca400b86fd037a0284143863f0eb6171c32083410c721db401683650b7e0fd4015845b08f2009c448854509ee14a427684ef09c60e7c0e58389076600bc053402b87ea06f401681d30bde13ec46c84e30a1a0e242a284170a5203c403584ec8037003400b8009000a1c940158729007a1c7c17f85bf00360184242802704d900ae006800900561c7c2df801b004e1a4a015c00909c2005c0e9827b005500360d0801703a60032017c17100be05ec324402389c20cfc011402b85960c8a011c6090be5007e4308105000500763a08307097d006e17f80390b7e17bc0d58213042a075c02a4017802e1c2a00cc607111212643054017800a1c0c26a8017003e05dc3998009009e1a3416383af0e5209d400f871f0a8e1f441c2831b000a095438780710ac613e41d280190e7a006c35486d911fe255c22d857f0a1e145400e88350d6a079c308401d84ea073c09e89510cf5006e1d084f904ea00142b180090c9e1db43d087ef106a13b420284030a12073c00d8003142602ac3144019803e1f4403882c70012151c1c283af04aa03a42a58539084a0024002816d09360d8c11b8592802f00242a38177006a1bf406e871f04de005c1fa80390a02102c04180a1004e152c2f784a902de1cf41d380c70772006442940178e661bf41d2843901b21cf2009c73911e61c2c00280010e7210ec39984130e5d003e23a838b09ce15fa006c39b12ae13cc1f781970ff61882004c00f005e1ce40098733001a007401180050ac6002438585030056087c392845b0ada10544ab80d70ff60c92004c03f001e004c399802309f2005c0028009005e1ce400e8517001a074c160817703d607e4394827506660c2c04c87e509ba0e241c583e90c9e105436c847a807f002401787390026003400e81a306020392017c0231516004e007800d003a00bc39c800900261c2c1fa802301be00142b185170aea087c22d85ef095e065c2c787fb007e0f24096854501b614a411b87710e4a0ad4155403f87ea12bc25486ac8073068c23b85ee805f00341fa801d0046037c002800f0ac6145c004802f08e6123c2bf85cd0db2155c10f87fb0f621c2c0bb808305820ef424f81f90a521974394402f801a0074004849303461c94017870b037200341fa800f0a2e1dc442685290476151401384aa805f0b0413484c08047003400e80090dfa1f44011802f0e7201c4274816b096d00be00680090586008c01f800f0e1600142b18473043d008e00482c3001a1f440118a810e71008e006801f0e6600240ea8301001e001428b84730ec60fca00fc4b700c6102a00ec7030009004e0068045081607ec09686ac801f1354006c005001e158c009846d043e001400780130dea1b942da86d90f62193c00686fd086e11b40bf80010e5e00240bb855b003a07ac17587290666025425082b70252027c2db808b0841007600688f280270014007800d0dfa000439780090602004c00e87390176241c39281b9000a158c28b805b0ee2213435486b10fca14b42958243018a1b7c2e08579138211a433e401d8026001400e800e8027002400280010e5e0c040f5400f801a1bf400280010e5e00243a08303087a0052006c00d0e82007c004800500021cbc385800d0e8209a428b82c3026e26fc02e400d801a0014000872f00120c0c00a815b07a21ca4392843b01be09ec24681cd000a0ccc13a856f0aae003c35487670c9e1db413b87a1054e0b6446883fd02060e8c33880ce801f037c13d848d06060be4396400d8012001400080230e5d0026007871f0012004c0e980050ac6145c000872f00b6087c00686b108b611b439486430302220c37e8725096e1f4416f840e80271c7c004800f000a158c0bb826f00261ce438585170aea070c01680010e5e012402086fd005e00e405086390c8218fc1de840b0eda1ec42fd875b0a52009c096830d049617bc1cf83a7013a05bc27a822b075501261348575058e012402c81d480930b1c38f800504d215d40e1846d00ea12ec27b885c8027145c057827d0f0e2822007c0130e821c7c00280010e5e1ce400a82f10e520d44007400d8386236400689fb0d61003604d80ab04e200142b781c311b21aa4358864f0c5e00342d988c103ea097419b85ba807b0ca4002400f8e3e1d0400280010e5e004c00a82f10e5209c42b78739008a00240bb8333001e1bf4050842302fe1adc31c86410c9e09941a0862d056e0b640fb8129020e11ac0478676801f00140bb833300021cbc38582690e3e09c4022800903860b1c215873309f211fc31580930156003c28c851107d2194c3f28668801f00142b78099143a1aa43f2864f05b20fa4090838b001d004e3a0871f00120014000872f008a004c01e8729085e1cf447980df0a9a011e0368724807b13ec05781c3000a21840a986390c7e0e441ca826508ba1d6c20081b08027011400280010e5e10ec399870b082623ca004c0130012007e2d58004803b158c232821e802b087439c4013800a) (q (ReplayFast.packedGroup 5 0x1c9400580050012004c00d80dd0e3e17fc39483330cb2079422f85d1011204d436c825e803b0074029802080371d040088009060a006c100871e8037002c0028009037a0a143924019860a063c0cf86bf035200cc10c401380261bf200bc09105cd004e009800900a1004e01486fd001204ec3a08013009e1c2a009c00b000a002415040118e720036005843d0012003437e8741000a00043978251001204ec38f800b0812004c023800500021cbc0048025001b0034479800a801b00440028001001a1cba008c4090026002a006c00900f21c7c347800b08ca00142b1842f0afa1cf4372864312fe1c9415e854d01aa1ca44308093015e066c07c400b801a002c39c400d80120014000872f001a1f4400b8011064e1c9403c871f0076098a008c009001a01e438f800500021cbc00b83270e4a09bc3e880110e161bec3a0856310de17fa00bc009001a01e439480170d1e1c7c00280010e5e1f4437786390c7e1d9c3ad80190e4a16fc24881ad068e0d2407980b08033005c004800d00f21c7c0028333112d005e004800d00f21c7c00280010e5e1f4400881770e161bec3a08017060a075200bc0af144a11cc31c857b0c9e143c28a8016801b0014000872f0032068c004800d0e4a006c19f82628037003439281770dfa006c394802b004e1c7c0548783004615ea015c00d0e4a1bf400280010e5e00640d18009060a116c21f87330b7e0fd41c184b300ae2222013c00500021cbc00482d2801b006400485ff0019007609f8113022d003637e800500021cbc00c81a3001200342a5832d07ea10b4464400d8e52007400280010e5e00242df832d001a1ae43268426803b1bf4385800500021cbc00c81a300120c1412d838705821c7c219873d003a152c03983f50859007600280010e5e0024182825b0429006e004800500021cbc00c83050c261d0200cc0090032009c2a5832d07ea1634247401980320014000872f0012138400d40198e52006426a8473003a1c7c05786ef0af61bf4011c6390c7e14342878515087e1d6c2198733000a000439781bd001216fc1fa84fb0a8a24c4132852907fe010a00ec72909aa11cc00c80050ade002c000872f00120bfc00e857f0db2008c39282b5017e0a2a011c767084e001200ec50d00120014000872f05fe006e2df82148033135423980190e3e02bc3c1857b0c72143c28a864f002e05da00cc00500021cbc004813b0e160bfc12d843f0e6611c40758215006e0f5a00bc271000a15bc004833308c618b4113813c801b0fd4154400b800a1c0c00581950019002e00687d1001216fc00582bd0031002e0068017001202f4347871f01be) (ReplayFast.packedGroup 4 0x4001c307001a0052000c70b00221c7c13780050e1e001c006800b0e82158c4f686d90dca193c3d8864302221bf4000873309f2005c3948333026618b40da82db05b214ac0828003001e1a2a000c0110e3e001c3a0800b000a27b4372864302221bf436c87b10c9e1b8c137846d0e1e158c3d3870b0002003400483a9002e1ca419981330c5a234c0da82d9094214ac08285e70bd6007c2e98633067216e4055811d023e00c412483e50bbd005e00287030012096c27082fa802710d439e4011800a1c0c006800905fe1c9400880150e81004600480050e060374003800b00221ca421387fd10ad0046004813b00162aa400287030012001c005846d0b7e158c00886d90af214343494011875200143818009001603740e685bf027610dc27d855b0ece1db406188d1074619b434985af0a1a06fc42585f8800f001438180070e82006c00980090042004434b80170e3e06f42cd87290022002400c850d0039005e010800900361a5c38f81bd09f6005c0db401d80121a5c0058005062a152c00c40178012006c34b871f001611a422f8021000a155c2b180130a1a143c00b80190e51005e33b84490c721ec432783bf0c4616e4006800b00120014138813304ca005c21b85ea80330cfc00c8305003a16fc172812f0431008601a801b8e82))) (q (ReplayFast.packedGroup 2 0x11b42b180ad0712005439e83a7094603d418d801706fa004200bc0050e060af4005816f09960f841d980ef055d005600480050e061a5c38f8035037a1534008c41b0e52024c430400f837a001c00585d50009000639280110e3e00143818007001a002c0048001037a0a043a083070029000600480050e06) (q (ReplayFast.packedGroup 1 0x1438180010d2e1c7c01a800b001e1bf40038733074a208400940078002002400287030d2e1c7c01a800f0dfa002c00389ed0dc61a943728643037a) (ReplayFast.packedGroup 0 0xd0e72002400287030002000c3a040018012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296096 : (runProg 6 (evenMask 217) (s2296096,get4 s2296096 0) p2296096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h64 h66 h73 h113 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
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
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have good : Claims4 f s2296096 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1080,(R u57 Z2074 57),Z3445⟩,⟨(R u71 Z368 71),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2362,Z3677⟩,⟨Z599,Z1538,(R u120 Z2692 120),(R (R Z3977 u60 60) u124 124)⟩,⟨Z772,(R Z1655 u128 128),(R (R (R Z3184 u30 30) u58 58) u64 64),Z772⟩⟩,⟨⟨Z155,(R u7 Z1135 7),(R u44 Z2174 44),Z3519⟩,⟨Z452,(R Z1364 u28 28),Z2385,Z3757⟩,⟨Z659,Z1556,(R u120 Z2794 120),Z4032⟩,⟨Z799,(R u51 Z1773 51),(R (R (R Z3258 u123 123) u125 125) u128 128),Z799⟩⟩,⟨⟨Z247,Z1193,(R u44 Z2241 44),Z3569⟩,⟨Z493,Z1431,(R Z2434 u103 103),Z3823⟩,⟨Z702,Z1581,(R (R u120 Z2907 120) u128 128),(R (R Z4165 u60 60) u124 124)⟩,⟨Z881,(R u101 Z1891 101),Z3328,Z881⟩⟩,⟨⟨(R u71 Z320 71),Z1222,Z2335,Z3616⟩,⟨Z547,(R (R (R Z1495 u85 85) u89 89) u125 125),(R u50 (R Z2564 u49 49) 50),Z3877⟩,⟨(R u71 Z740 71),Z1603,(R u57 Z3015 57),(R u71 Z740 71)⟩,⟨(R Z995 u28 28),Z2011,Z3384,(R Z995 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1089,Z2117,Z3454⟩,⟨(R u1 Z392 1),Z1326,Z2368,Z3703⟩,⟨Z618,Z1542,(R u37 Z2716 37),Z3990⟩,⟨Z778,Z1712,(R (R (R Z3207 u122 122) u125 125) u128 128),Z778⟩⟩,⟨⟨Z160,(R u7 Z1143 7),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3528⟩,⟨Z456,Z1373,Z2401,Z3775⟩,⟨(R Z678 u30 30),Z1560,Z2806,(R (R Z4062 u60 60) u124 124)⟩,⟨Z803,Z1818,(R (R Z3263 u123 123) u125 125),Z803⟩⟩,⟨⟨Z267,(R Z1204 u56 56),(R u37 Z2278 37),Z3575⟩,⟨Z509,(R Z1443 u124 124),(R u44 Z2448 44),Z3833⟩,⟨(R u7 Z710 7),Z1585,(R (R u120 Z2911 120) u128 128),(R u7 Z710 7)⟩,⟨Z922,(R u37 Z1913 37),Z3337,Z922⟩⟩,⟨⟨Z334,(R u120 Z1226 120),Z2343,Z3632⟩,⟨(R Z567 u28 28),(R (R (R Z1499 u85 85) u89 89) u125 125),(R u51 Z2600 51),Z3881⟩,⟨(R u71 Z748 71),(R (R Z1627 u28 28) u30 30),(R u57 Z3112 57),(R u71 Z748 71)⟩,⟨(R (R Z1017 u82 82) u83 83),(R (R Z2034 u39 39) u56 56),Z3390,(R (R Z1017 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1102 u30 30),(R Z2142 u58 58),Z3467⟩,⟨(R u1 Z405 1),(R (R (R Z1338 u82 82) u89 89) u122 122),Z2372,Z3716⟩,⟨Z629,Z1546,(R u50 Z2760 50),Z4005⟩,⟨Z788,(R u50 Z1729 50),Z3211,Z788⟩⟩,⟨⟨(R Z165 u3 3),(R u7 Z1149 7),(R u44 Z2225 44),Z3545⟩,⟨Z460,(R (R (R Z1391 u83 83) u89 89) u123 123),Z2411,Z3783⟩,⟨Z685,Z1565,(R u120 Z2841 120),Z4105⟩,⟨Z807,(R Z1865 u108 108),Z3320,Z807⟩⟩,⟨⟨Z289,Z1210,Z2299,Z3591⟩,⟨(R Z519 u3 3),Z1447,(R Z2483 u108 108),Z3854⟩,⟨(R u7 Z719 7),Z1590,(R u57 Z2925 57),(R u7 Z719 7)⟩,⟨(R (R Z938 u3 3) u17 17),(R u101 Z1933 101),Z3351,(R (R Z938 u3 3) u17 17)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1242 57),Z2347,Z3647⟩,⟨Z583,Z1530,(R u51 (R Z2617 u49 49) 51),Z3886⟩,⟨Z759,(R (R Z1631 u28 28) u64 64),(R u57 Z3123 57),Z759⟩,⟨(R Z1021 u83 83),Z2052,Z3424,(R Z1021 u83 83)⟩⟩⟩,⟨⟨⟨Z141,(R Z1126 u85 85),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3510⟩,⟨Z444,Z1358,Z2377,Z3752⟩,⟨(R (R Z651 u69 69) u73 73),Z1551,(R u50 Z2772 50),Z4019⟩,⟨Z795,Z1749,(R Z3235 u64 64),Z795⟩⟩,⟨⟨Z187,(R (R Z1177 u83 83) u85 85),(R u44 Z2232 44),Z3563⟩,⟨Z482,Z1423,Z2420,Z3792⟩,⟨Z694,Z1571,(R u120 Z2892 120),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u50 Z877 50),(R Z1869 u108 108),Z3324,(R u50 Z877 50)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u120 Z1217 120),(R (R Z2325 u105 105) u125 125),Z3612⟩,⟨(R (R Z540 u67 67) u73 73),(R Z1470 u30 30),(R (R Z2487 u108 108) u128 128),Z3873⟩,⟨(R u7 Z725 7),Z1595,(R u57 Z3011 57),(R u7 Z725 7)⟩,⟨Z982,(R u101 Z1939 101),Z3375,Z982⟩⟩,⟨⟨(R u71 Z363 71),(R u57 Z1254 57),Z2356,Z3666⟩,⟨(R Z595 u108 108),Z1534,(R u51 (R u50 Z2650 50) 51),Z3945⟩,⟨Z768,Z1638,(R (R Z3179 u58 58) u64 64),Z768⟩,⟨(R (R Z1046 u5 5) u17 17),(R u120 Z2056 120),Z3434,(R (R Z1046 u5 5) u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1082,(R u57 Z2076 57),Z3446⟩,⟨(R u71 Z369 71),(R (R Z1312 u28 28) u58 58),Z2365,Z3689⟩,⟨Z602,Z1539,(R (R (R Z2697 u114 114) u115 115) u124 124),Z3981⟩,⟨Z774,(R Z1656 u128 128),Z3204,Z774⟩⟩,⟨⟨Z156,(R u7 Z1137 7),Z2196,Z3524⟩,⟨Z453,(R Z1365 u28 28),Z2388,Z3759⟩,⟨(R Z673 u30 30),Z1557,(R u120 Z2795 120),Z4041⟩,⟨Z800,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z3259 u123 123) u125 125) u128 128),Z800⟩⟩,⟨⟨Z261,Z1194,(R (R u44 Z2244 44) u60 60),Z3570⟩,⟨Z496,Z1432,Z2435,Z3824⟩,⟨Z704,Z1582,(R u120 Z2908 120),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u50 Z882 50),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3331,(R u50 Z882 50)⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1223 120),Z2339,Z3617⟩,⟨(R u44 Z553 44),(R (R Z1496 u89 89) u125 125),(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3878⟩,⟨(R u71 Z742 71),Z1605,(R u57 Z3106 57),(R u71 Z742 71)⟩,⟨(R Z996 u28 28),Z2022,Z3385,(R Z996 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1097 u30 30),(R u44 Z2119 44),Z3455⟩,⟨(R u1 Z396 1),(R (R Z1335 u82 82) u89 89),Z2369,Z3706⟩,⟨(R Z621 u5 5),Z1543,(R Z2722 u49 49),(R (R Z3996 u60 60) u124 124)⟩,⟨Z780,(R u50 Z1724 50),(R (R Z3208 u125 125) u128 128),Z780⟩⟩,⟨⟨Z161,(R u7 Z1145 7),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3530⟩,⟨Z457,(R (R Z1388 u83 83) u89 89),(R Z2404 u39 39),Z3776⟩,⟨Z680,Z1562,(R u51 Z2817 51),Z4067⟩,⟨Z804,Z1822,Z3317,Z804⟩⟩,⟨⟨(R Z270 u5 5),(R Z1205 u56 56),(R u37 Z2281 37),Z3577⟩,⟨Z512,(R Z1444 u124 124),(R Z2459 u64 64),Z3835⟩,⟨(R u7 Z713 7),Z1586,(R u57 Z2919 57),(R u7 Z713 7)⟩,⟨(R u51 Z924 51),(R u37 Z1915 37),Z3338,(R u51 Z924 51)⟩⟩,⟨⟨(R u7 Z336 7),(R u120 Z1227 120),Z2344,Z3635⟩,⟨Z574,Z1527,(R u51 Z2601 51),Z3882⟩,⟨(R u71 Z749 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3116 57),(R u71 Z749 71)⟩,⟨(R (R Z1018 u82 82) u83 83),Z2048,Z3395,(R (R Z1018 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1123 u82 82) u85 85),Z2161,Z3469⟩,⟨Z440,(R (R (R Z1339 u82 82) u89 89) u122 122),Z2373,Z3727⟩,⟨Z635,Z1547,Z2762,Z4008⟩,⟨Z790,Z1730,(R Z3232 u64 64),Z790⟩⟩,⟨⟨Z184,(R u71 Z1163 71),(R u44 Z2227 44),Z3546⟩,⟨Z462,(R (R (R Z1393 u83 83) u89 89) u123 123),Z2414,Z3784⟩,⟨Z686,Z1566,(R (R (R Z2858 u103 103) u115 115) u117 117),(R (R Z4111 u60 60) u124 124)⟩,⟨Z808,(R Z1866 u108 108),Z3321,Z808⟩⟩,⟨⟨Z293,(R u120 Z1212 120),(R u101 Z2304 101),Z3593⟩,⟨Z525,Z1461,(R (R Z2484 u108 108) u128 128),Z3861⟩,⟨(R u7 Z720 7),Z1591,(R u57 Z2928 57),(R u7 Z720 7)⟩,⟨Z970,(R u101 Z1936 101),Z3352,Z970⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1245 57),Z2348,Z3651⟩,⟨Z584,Z1531,(R u51 (R Z2618 u49 49) 51),Z3940⟩,⟨Z761,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3124 57),Z761⟩,⟨(R Z1022 u82 82),(R u120 Z2053 120),Z3425,(R Z1022 u82 82)⟩⟩⟩,⟨⟨⟨Z152,(R (R Z1127 u82 82) u85 85),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3512⟩,⟨Z446,Z1361,Z2379,Z3753⟩,⟨Z652,Z1553,Z2773,Z4022⟩,⟨Z796,(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z3236 u64 64),Z796⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1182,(R u44 Z2234 44),Z3564⟩,⟨Z485,Z1425,Z2424,Z3809⟩,⟨Z696,Z1572,(R u120 Z2895 120),Z4138⟩,⟨Z878,(R Z1870 u108 108),Z3325,Z878⟩⟩,⟨⟨(R u7 Z304 7),Z1219,Z2329,Z3613⟩,⟨(R (R Z541 u67 67) u73 73),(R Z1471 u30 30),(R u50 Z2554 50),Z3874⟩,⟨Z728,Z1597,(R u57 Z3012 57),Z728⟩,⟨(R Z992 u28 28),(R u101 Z1940 101),Z3378,(R Z992 u28 28)⟩⟩,⟨⟨(R u71 Z365 71),Z1288,Z2358,Z3668⟩,⟨(R Z596 u108 108),Z1535,(R u51 (R u50 Z2651 50) 51),Z3948⟩,⟨Z769,Z1644,(R (R (R Z3180 u30 30) u58 58) u64 64),Z769⟩,⟨(R (R Z1049 u5 5) u17 17),(R u120 Z2057 120),Z3437,(R (R Z1049 u5 5) u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1083,(R u57 Z2080 57),Z3449⟩,⟨Z386,(R (R Z1313 u30 30) u58 58),Z2366,Z3699⟩,⟨Z605,Z1540,(R u37 Z2703 37),Z3984⟩,⟨Z775,(R Z1657 u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128),Z775⟩⟩,⟨⟨Z158,(R u7 Z1139 7),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3525⟩,⟨Z454,(R Z1366 u28 28),Z2392,Z3762⟩,⟨(R Z675 u30 30),Z1558,Z2799,(R (R Z4047 u60 60) u124 124)⟩,⟨Z801,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R Z3260 u123 123) u125 125) u128 128),Z801⟩⟩,⟨⟨Z262,Z1196,(R (R u44 Z2248 44) u60 60),Z3572⟩,⟨Z499,Z1434,(R u44 Z2436 44),Z3825⟩,⟨Z705,Z1583,(R (R u120 Z2909 120) u128 128),Z705⟩,⟨(R u50 Z883 50),Z1905,Z3333,(R u50 Z883 50)⟩⟩,⟨⟨(R u71 Z330 71),(R u120 Z1224 120),Z2341,Z3619⟩,⟨(R u44 Z555 44),(R (R Z1497 u85 85) u125 125),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3879⟩,⟨(R u71 Z745 71),Z1606,(R u57 Z3110 57),(R u71 Z745 71)⟩,⟨Z1013,Z2026,Z3386,Z1013⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1098 u30 30),(R u44 Z2130 44),Z3456⟩,⟨(R u1 Z398 1),(R (R (R Z1336 u82 82) u89 89) u122 122),Z2370,Z3710⟩,⟨(R Z625 u5 5),Z1544,Z2753,Z3999⟩,⟨Z785,(R u50 Z1726 50),(R (R Z3209 u122 122) u125 125),Z785⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1146 7),(R (R Z2222 u105 105) u123 123),Z3531⟩,⟨Z458,(R (R (R Z1389 u83 83) u89 89) u123 123),(R Z2408 u39 39),Z3778⟩,⟨Z681,Z1563,(R u51 Z2824 51),Z4070⟩,⟨Z805,Z1848,Z3318,Z805⟩⟩,⟨⟨Z287,(R Z1206 u56 56),(R u37 Z2285 37),Z3579⟩,⟨(R Z514 u3 3),(R Z1445 u124 124),Z2463,Z3837⟩,⟨(R u7 Z714 7),Z1588,(R u57 Z2922 57),(R u7 Z714 7)⟩,⟨(R u51 Z926 51),Z1931,Z3339,(R u51 Z926 51)⟩⟩,⟨⟨(R u7 Z337 7),(R u120 Z1228 120),Z2345,Z3644⟩,⟨Z575,Z1528,(R u51 (R Z2615 u49 49) 51),Z3883⟩,⟨(R u71 Z751 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3117 57),(R u71 Z751 71)⟩,⟨(R (R Z1019 u82 82) u83 83),(R u120 Z2049 120),Z3397,(R (R Z1019 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1124 u82 82) u85 85),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3503⟩,⟨Z441,Z1341,Z2374,Z3733⟩,⟨(R (R Z646 u69 69) u73 73),Z1549,(R u50 Z2770 50),(R (R Z4014 u60 60) u124 124)⟩,⟨Z791,(R u50 Z1732 50),(R Z3233 u64 64),Z791⟩⟩,⟨⟨Z185,(R u71 Z1165 71),(R u44 Z2228 44),Z3550⟩,⟨Z478,Z1421,Z2415,Z3786⟩,⟨Z690,Z1568,(R u120 Z2886 120),Z4112⟩,⟨Z810,Z1867,Z3322,Z810⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1213,(R u101 Z2311 101),Z3596⟩,⟨Z529,Z1467,(R Z2485 u128 128),Z3866⟩,⟨(R u7 Z722 7),Z1592,(R (R u57 (R Z2929 u49 49) 57) u58 58),(R u7 Z722 7)⟩,⟨Z971,(R u101 Z1937 101),Z3353,Z971⟩⟩,⟨⟨Z360,(R u57 Z1248 57),Z2349,Z3663⟩,⟨Z593,Z1532,(R u51 (R Z2620 u49 49) 51),Z3941⟩,⟨Z764,Z1633,Z3158,Z764⟩,⟨Z1025,(R u120 Z2054 120),Z3427,Z1025⟩⟩⟩,⟨⟨⟨Z153,(R Z1128 u82 82),(R (R Z2168 u105 105) u122 122),Z3515⟩,⟨Z450,(R Z1362 u28 28),Z2380,Z3754⟩,⟨Z653,Z1554,(R Z2777 u56 56),Z4027⟩,⟨Z797,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3237,Z797⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1184,(R u44 Z2236 44),Z3566⟩,⟨(R (R Z487 u66 66) u73 73),Z1426,Z2427,Z3810⟩,⟨Z700,Z1579,(R u120 Z2901 120),(R (R Z4144 u60 60) u124 124)⟩,⟨(R u50 Z879 50),(R u37 Z1885 37),Z3326,(R u50 Z879 50)⟩⟩,⟨⟨(R u7 Z305 7),Z1220,Z2330,Z3614⟩,⟨(R (R Z545 u67 67) u73 73),(R Z1472 u30 30),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3875⟩,⟨(R u71 Z736 71),Z1598,(R u57 (R u51 Z3013 51) 57),(R u71 Z736 71)⟩,⟨Z993,(R u101 Z1941 101),Z3380,Z993⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1309 u28 28) u30 30),Z2359,Z3670⟩,⟨(R Z597 u108 108),Z1536,(R u51 Z2657 51),(R (R Z3957 u60 60) u124 124)⟩,⟨Z770,Z1653,(R (R (R Z3181 u30 30) u58 58) u64 64),Z770⟩,⟨Z1076,(R u57 Z2067 57),Z3439,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1088,(R Z2086 u33 33),Z3452⟩,⟨(R u1 Z389 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2367,Z3701⟩,⟨Z609,Z1541,(R u37 Z2710 37),Z3987⟩,⟨Z777,(R Z1658 u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128),Z777⟩⟩,⟨⟨Z159,(R u7 Z1141 7),(R (R Z2218 u105 105) u108 108),Z3527⟩,⟨Z455,Z1367,Z2394,Z3763⟩,⟨(R Z676 u30 30),Z1559,(R (R Z2804 u114 114) u117 117),Z4048⟩,⟨Z802,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R Z3262 u123 123) u128 128),Z802⟩⟩,⟨⟨Z264,Z1199,Z2276,Z3574⟩,⟨Z503,Z1437,(R u44 Z2442 44),Z3830⟩,⟨(R u7 Z707 7),Z1584,(R (R u120 Z2910 120) u128 128),(R u7 Z707 7)⟩,⟨(R u50 Z884 50),(R u37 Z1911 37),Z3335,(R u50 Z884 50)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1225,Z2342,Z3620⟩,⟨(R u44 Z559 44),(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R u50 Z2567 50) u58 58),Z3880⟩,⟨(R u71 Z746 71),Z1614,(R u57 Z3111 57),(R u71 Z746 71)⟩,⟨Z1016,Z2029,Z3388,Z1016⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1101 u30 30),(R u44 Z2132 44),Z3458⟩,⟨(R u1 Z402 1),(R (R Z1337 u89 89) u122 122),Z2371,Z3713⟩,⟨Z628,Z1545,(R u50 Z2758 50),Z4002⟩,⟨Z787,(R u50 Z1728 50),(R (R Z3210 u122 122) u128 128),Z787⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1148 7),(R u44 Z2224 44),Z3534⟩,⟨Z459,(R (R Z1390 u89 89) u123 123),Z2409,Z3780⟩,⟨Z683,Z1564,(R (R Z2830 u39 39) u56 56),(R (R Z4076 u60 60) u124 124)⟩,⟨Z806,Z1860,Z3319,Z806⟩⟩,⟨⟨Z288,Z1209,(R u37 Z2291 37),Z3589⟩,⟨(R Z515 u3 3),(R Z1446 u124 124),(R (R Z2482 u108 108) u128 128),Z3841⟩,⟨(R u7 Z716 7),Z1589,(R u57 Z2924 57),(R u7 Z716 7)⟩,⟨(R u51 Z935 51),(R u101 Z1932 101),Z3341,(R u51 Z935 51)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1239 57),Z2346,Z3645⟩,⟨Z577,Z1529,(R u51 (R Z2616 u49 49) 51),Z3884⟩,⟨Z758,(R (R Z1630 u30 30) u64 64),(R u57 Z3118 57),Z758⟩,⟨(R (R Z1020 u82 82) u83 83),(R u120 Z2051 120),Z3412,(R (R Z1020 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1125 u82 82) u85 85),(R (R Z2165 u105 105) u108 108),Z3509⟩,⟨Z443,Z1355,Z2375,Z3746⟩,⟨(R (R Z647 u69 69) u73 73),Z1550,(R u50 Z2771 50),Z4017⟩,⟨Z794,(R Z1734 u33 33),(R Z3234 u64 64),Z794⟩⟩,⟨⟨Z186,(R u71 Z1175 71),(R u44 Z2230 44),Z3551⟩,⟨Z479,Z1422,Z2418,Z3789⟩,⟨Z693,Z1569,(R u120 Z2888 120),Z4133⟩,⟨Z875,(R Z1868 u108 108),Z3323,Z875⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u120 Z1215 120),(R u101 Z2317 101),Z3610⟩,⟨Z538,(R Z1469 u30 30),(R (R Z2486 u108 108) u128 128),Z3868⟩,⟨(R u7 Z723 7),Z1594,(R u57 (R u51 Z3010 51) 57),(R u7 Z723 7)⟩,⟨Z976,(R u101 Z1938 101),Z3373,Z976⟩⟩,⟨⟨(R u71 Z362 71),(R u57 Z1251 57),Z2351,Z3665⟩,⟨(R Z594 u108 108),Z1533,Z2647,Z3942⟩,⟨Z765,Z1634,Z3166,Z765⟩,⟨Z1032,Z2055,Z3433,Z1032⟩⟩⟩,⟨⟨⟨Z154,(R u7 Z1132 7),Z2170,Z3517⟩,⟨Z451,(R Z1363 u28 28),Z2382,Z3756⟩,⟨Z657,Z1555,(R u120 Z2793 120),(R (R Z4031 u60 60) u124 124)⟩,⟨Z798,Z1765,Z3257,Z798⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1187,(R u44 Z2238 44),Z3568⟩,⟨(R (R Z488 u66 66) u73 73),Z1428,(R Z2432 u103 103),Z3816⟩,⟨Z701,Z1580,(R (R u120 Z2906 120) u128 128),(R (R Z4150 u60 60) u124 124)⟩,⟨(R u50 Z880 50),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3327,(R u50 Z880 50)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u120 Z1221 120),Z2332,Z3615⟩,⟨Z546,Z1476,(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3876⟩,⟨(R u71 Z739 71),Z1600,(R u57 (R u51 Z3014 51) 57),(R u71 Z739 71)⟩,⟨(R Z994 u28 28),Z1957,Z3382,(R Z994 u28 28)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2361,Z3674⟩,⟨(R Z598 u108 108),Z1537,(R u50 Z2663 50),Z3958⟩,⟨Z771,(R Z1654 u128 128),(R (R Z3183 u30 30) u58 58),Z771⟩,⟨Z1077,(R u57 Z2070 57),Z3443,Z1077⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296096 ok2296096)
