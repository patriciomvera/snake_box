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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659824472116) (lf 155653) (lf 155653)) (lf 129205167038635) (lf 6241820693) (lf 3326211)) (node (node (lf 3422773267) (lf 14362992726) (lf 3422773267) (lf 3422773267)) (lf 3959840787) (lf 139103053717709) (lf 3522871)) (node (lf 119857371906203) (lf 9298023808193998979228) (lf 16040911015) (lf 3359091)) (node (lf 7084274890716363292816) (lf 98530627489893313900199942) (lf 9372026984762366017742) (lf 125354526933016))) (node (node (node (lf 1122439) (lf 125356540198966) (lf 1122439) (lf 1122439)) (lf 8707709976289488486540) (lf 122060220711062) (lf 3326223)) (node (node (lf 99516339658901) (lf 126458065109076) (lf 99516339658901) (lf 99516339658901)) (lf 11437512784544503480342) (lf 123710025195735) (lf 3227973)) (node (lf 8117414157133615939724) (lf 69823216672799) (lf 7449976939) (lf 3441023)) (node (lf 55528894275619) (lf 1794253) (lf 8523800679) (lf 117658213859356))) (node (node (node (lf 24740957888517) (lf 12885549120) (lf 24740957888517) (lf 24740957888517)) (lf 12819226791) (lf 6376087579) (lf 3490077)) (node (node (lf 84023517546408279781031942) (lf 16107995236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11585104751532957909034) (lf 123710025212065) (lf 3359063)) (node (lf 10671579287) (lf 140200551833759) (lf 68726792233005) (lf 13422878792)) (node (lf 1026915284316102818) (lf 15906480325) (lf 208915598884956) (lf 116559507521576))) (node (node (node (lf 1140957193) (lf 1966147) (lf 1140957193) (lf 1140957193)) (lf 132504104607919) (lf 68725987057693) (lf 3391789)) (node (lf 10268876937) (lf 139100906021045) (lf 1603340847750348836) (lf 3539301)) (node (lf 53330676293657) (lf 581699) (lf 130307497500845) (lf 17046683655)) (node (lf 10920688686960707141640) (lf 132506252353741) (lf 14093884496544902398014) (lf 116559775957036)))) (node (node (node (node (lf 1327238) (lf 16107601972) (lf 1327238) (lf 1327238)) (lf 1053937981860438178) (lf 14765695172) (lf 3482023)) (node (node (lf 15944596496403) (lf 15302516836) (lf 15944596496403) (lf 15944596496403)) (lf 169328347856916) (lf 8265136760400524181660) (lf 3522875)) (node (lf 10478164982626875818004) (lf 35738356244511) (lf 1892553) (lf 3449251)) (node (lf 10699336765825203077155) (lf 40136939708425) (lf 132507192107217) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 5839167561) (lf 3211543)) (node (node (lf 98966516727957) (lf 123159664394326) (lf 98966516727957) (lf 98966516727957)) (lf 1499317) (lf 140202833862815) (lf 3342663)) (node (lf 4228128799) (lf 106115691405487) (lf 1941739) (lf 10201653272)) (node (lf 55528894308389) (lf 1925339) (lf 7986798647) (lf 16107405340))) (node (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 14832853147) (lf 3359011)) (node (node (lf 963857191877664902) (lf 138553901154406) (lf 963857191877664902) (lf 963857191877664902)) (lf 105015911211163) (lf 123709957996704) (lf 3244383)) (node (lf 14966579351) (lf 35738356162593) (lf 139104396091627) (lf 14362001415)) (node (lf 56627600613411) (lf 15906480269) (lf 16980476092) (lf 126455112319016))) (node (node (node (lf 3288604689) (lf 13893173320) (lf 3288604689) (lf 3288604689)) (lf 132504104607917) (lf 105180088500219139439820828) (lf 3178801)) (node (lf 32437539397651) (lf 106115557138589) (lf 1941733) (lf 3457383)) (node (lf 106113677910173) (lf 55531042054213) (lf 1957999) (lf 94568200896536)) (node (lf 1333091880732491784) (lf 123709085524113) (lf 17114710238) (lf 126455380754476)))) (node (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 11068262641749675245580) (lf 120960574849172) (lf 3178765)) (node (node (lf 29139004497941) (lf 1966287) (lf 29139004497941) (lf 29139004497941)) (lf 12685058197) (lf 69825498701915) (lf 3408193)) (node (lf 86322065875085) (lf 69823350956087) (lf 1876169) (lf 3391869)) (node (lf 11476983971) (lf 13490512069) (lf 1085498367919390896) (lf 100066027552796))) (node (node (node (lf 40133852274697) (lf 117660227125306) (lf 40133852274697) (lf 40133852274697)) (lf 7449468971) (lf 5839069209) (lf 3424537)) (node (node (lf 30238247673875) (lf 138552827412566) (lf 30238247673875) (lf 30238247673875)) (lf 1581237) (lf 9371954918371161129118) (lf 3260747)) (node (lf 6375596059) (lf 140200686117039) (lf 1925291) (lf 11543085063)) (node (lf 55528894275589) (lf 7315497029) (lf 8389615707) (lf 98967321215016))) (node (node (node (lf 9961593105864873607174) (lf 138551351017536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055115281) (lf 68725987057755) (lf 3408169)) (node (node (lf 1677910025) (lf 139654889193596) (lf 1677910025) (lf 1677910025)) (lf 855787295844155546) (lf 1876131) (lf 3408225)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 139104127639725) (lf 15301640199)) (node (lf 88859811120685952352403462) (lf 909391) (lf 139104060407996) (lf 98967589650476))) (node (node (node (lf 10805715081) (lf 125357748158536) (lf 10805715081) (lf 10805715081)) (lf 3691421747) (lf 121510733455517) (lf 3424565)) (node (lf 50031738740763) (lf 139101174472861) (lf 1892455) (lf 3342701)) (node (lf 88521223381137) (lf 97926090784102505085681668) (lf 13503584176538449985582) (lf 105563317338136)) (node (lf 58827831877675) (lf 5839167571) (lf 140203706269886) (lf 100067638165556)))) (node (node (node (node (lf 73735) (lf 13893025846) (lf 73735) (lf 73735)) (lf 130303739125925) (lf 52232641372183) (lf 3211535)) (node (node (lf 29139004465157) (lf 17047347326) (lf 29139004465157) (lf 29139004465157)) (lf 11437260579116744491030) (lf 52232909938719) (lf 3522881)) (node (lf 121506840682637) (lf 34638576148511) (lf 16174882985) (lf 3539325)) (node (lf 24741763391523) (lf 936859236700815496) (lf 1007699) (lf 109961632350236))) (node (node (node (lf 110511187435657) (lf 16107651130) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 6510157849) (lf 3277083)) (node (node (lf 47832447000599) (lf 16107962464) (lf 47832447000599) (lf 47832447000599)) (lf 1581209) (lf 53332690051105) (lf 3244369)) (node (lf 10805829787) (lf 140200551866551) (lf 68726792478765) (lf 12214919222)) (node (lf 125905692565667) (lf 14832771277) (lf 8523833403) (lf 11274838056))) (node (node (node (lf 1695903) (lf 14362001475) (lf 1695903) (lf 1695903)) (lf 11215908654132681342992) (lf 68725987057749) (lf 3195179)) (node (lf 88520954929301) (lf 106115557187741) (lf 128658297356450) (lf 3375461)) (node (lf 53328528777241) (lf 12953575585) (lf 139104396091565) (lf 1966087)) (node (lf 26940786663461) (lf 1958095) (lf 69826975096895) (lf 11543273516))) (node (node (node (lf 1543675923) (lf 139651399532616) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 123709890928797) (lf 3359031)) (node (lf 102815008792731) (lf 139100905906333) (lf 13208400242012120989734) (lf 3285391)) (node (lf 123705863938193) (lf 1026937276964864197) (lf 140203907735727) (lf 13892780056)) (node (lf 102816082665643) (lf 102157552558725185994768402) (lf 3227907) (lf 109963242962996))))) (node (node (node (node (node (lf 286725) (lf 123157382692916) (lf 286725) (lf 286725)) (lf 102816082649251) (lf 5704818709) (lf 3350935)) (node (node (lf 5570256915) (lf 15033172047) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 121510330736797) (lf 3359035)) (node (lf 119859250970779) (lf 1564735) (lf 16040911047) (lf 3391859)) (node (lf 2617548835) (lf 127008023060679) (lf 8855513644349823500462) (lf 126454038577176))) (node (node (node (lf 1237127) (lf 126456051843126) (lf 1237127) (lf 1237127)) (lf 8707709974640019669132) (lf 14899929238) (lf 3457297)) (node (node (lf 117108525703317) (lf 16107864148) (lf 117108525703317) (lf 117108525703317)) (lf 12819292311) (lf 140202833862875) (lf 3162439)) (node (lf 8117414157133615890572) (lf 96114251527134608856825886) (lf 7315742763) (lf 3473791)) (node (lf 29140078370853) (lf 1925325) (lf 8523800663) (lf 123155772080156))) (node (node (node (lf 9887797112474236461060) (lf 13893107776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452263) (lf 6107586587) (lf 3522845)) (node (node (lf 118209782161559) (lf 138553766936676) (lf 118209782161559) (lf 118209782161559)) (lf 11585104751532957909018) (lf 123709958095056) (lf 3359067)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 13429720636300764741676) (lf 1695879)) (node (lf 1026919682362613922) (lf 13758931085) (lf 1711436586065690716) (lf 117659019165736))) (node (node (node (lf 3288473613) (lf 16912449603) (lf 3288473613) (lf 3288473613)) (lf 97318390276241) (lf 68725718556749) (lf 3440941)) (node (lf 720660063086346376) (lf 103916399599773) (lf 195719848296484) (lf 3359079)) (node (lf 53330676293649) (lf 680003) (lf 139104127393965) (lf 17046757502)) (node (lf 1333091880732508196) (lf 123709085556881) (lf 14093884496544365527102) (lf 117659287601196)))) (node (node (node (node (lf 872488965) (lf 138550545711156) (lf 872488965) (lf 872488965)) (lf 1053944579064422562) (lf 120960574849172) (lf 3514795)) (node (node (lf 29138736029715) (lf 15435874383) (lf 29138736029715) (lf 29138736029715)) (lf 1387137825643986964) (lf 9298167940976811278492) (lf 3277119)) (node (lf 10478164982626875817996) (lf 69823350956091) (lf 1892521) (lf 3187075)) (node (lf 11208532131) (lf 5436416071) (lf 16175194321) (lf 92369446043676))) (node (node (node (lf 22541666164741) (lf 105565599039546) (lf 22541666164741) (lf 22541666164741)) (lf 3288719399) (lf 5839167513) (lf 3227927)) (node (node (lf 116558702772373) (lf 125358687682646) (lf 116558702772373) (lf 116558702772373)) (lf 1581239) (lf 140202699612375) (lf 3162443)) (node (lf 6375612447) (lf 106115691405471) (lf 15906726059) (lf 10469212167)) (node (lf 55528088969221) (lf 128657491869900) (lf 7986667575) (lf 138548935098396))) (node (node (node (lf 112710479126669) (lf 125357211287616) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 14967070875) (lf 3178789)) (node (node (lf 1253401) (lf 139653412798566) (lf 1253401) (lf 1253401)) (lf 855787295844155546) (lf 123709823778976) (lf 3277151)) (node (lf 14966841503) (lf 1441187619047604256) (lf 132507057873069) (lf 14362402902)) (node (lf 30239724216359) (lf 663631) (lf 16980345020) (lf 16107503656))) (node (node (node (lf 82209907429036952849055752) (lf 116561655005256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833297) (lf 123709890978005) (lf 3309873)) (node (lf 50029725442067) (lf 139101174472885) (lf 1876165) (lf 3539303)) (node (lf 123705863954589) (lf 55530236715013) (lf 69826438324327) (lf 98966247473176)) (node (lf 1400875) (lf 132505178546321) (lf 17114710206) (lf 16107536428)))) (node (node (node (node (lf 1409392645) (lf 12214362166) (lf 1409392645) (lf 1409392645)) (lf 11068532859376786292772) (lf 1761367) (lf 3195149)) (node (node (lf 46731190542357) (lf 16912449615) (lf 46731190542357) (lf 46731190542357)) (lf 12148056213) (lf 69825498701911) (lf 3440961)) (node (lf 103914386186389) (lf 69823350956079) (lf 1876137) (lf 3416479)) (node (lf 1368227) (lf 110514274869385) (lf 1007735) (lf 102265050841116))) (node (node (node (lf 40134926016521) (lf 123157785346106) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 6510256201) (lf 3490073)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 1482921) (lf 1843297) (lf 3293515)) (node (lf 4228112407) (lf 140200686117023) (lf 1941613) (lf 12080021511)) (node (lf 88255274378863047984037892) (lf 5167947789) (lf 8389615675) (lf 100066832859176))) (node (node (node (lf 1302673) (lf 139650862661696) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 53332555816989) (lf 3424553)) (node (lf 2214797333) (lf 103366643761306) (lf 1925351) (lf 3490145)) (node (lf 35736342749209) (lf 175926222913568) (lf 139104396091621) (lf 15301927012)) (node (lf 127005875298467) (lf 1712335) (lf 2089087) (lf 100067101294636))) (node (node (node (lf 11879587985) (lf 126457259802696) (lf 11879587985) (lf 11879587985)) (lf 3959857203) (lf 139103053766813) (lf 3473717)) (node (lf 10404224882845128286226) (lf 103915996946589) (lf 1612353545167495238) (lf 3162479)) (node (lf 106113677893785) (lf 117111747322053) (lf 140203907735787) (lf 10201096216)) (node (lf 10994736874783114616866) (lf 6107603027) (lf 3162371) (lf 102266661453876)))) (node (node (node (node (lf 188423) (lf 116560447045686) (lf 188423) (lf 188423)) (lf 6936768500368374268044) (lf 103367511432038389123694614) (lf 3244303)) (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (lf 11437512784544503578662) (lf 69825364418591) (lf 3547567)) (node (lf 121506572181645) (lf 69823216705591) (lf 1646761) (lf 3359103)) (node (lf 29139809902627) (lf 876635) (lf 1007667) (lf 10469629980))) (node (node (node (lf 900812294115631238) (lf 138550948364346) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745452199) (lf 6376104027) (lf 3326235)) (node (node (lf 47832446984211) (lf 138553498501216) (lf 47832446984211) (lf 47832446984211)) (lf 1384601) (lf 6510338081) (lf 3195219)) (node (lf 10805829783) (lf 140200551866543) (lf 68726792429645) (lf 12483354682)) (node (lf 125906229436579) (lf 15906513101) (lf 2072701) (lf 109962437656616))) (node (node (node (lf 1695919) (lf 15033172035) (lf 1695919) (lf 1695919)) (lf 97318524526761) (lf 53332555767837) (lf 3244331)) (node (lf 10268893333) (lf 139101174472891) (lf 1876069) (lf 3391845)) (node (lf 35736342732817) (lf 12953559201) (lf 132507057627309) (lf 1966215)) (node (lf 22542605918217) (lf 53331750395921) (lf 69826438225983) (lf 109962706092076))) (node (node (node (lf 1812111379) (lf 14227767375) (lf 1812111379) (lf 1812111379)) (lf 3691405347) (lf 139103322218701) (lf 3408183)) (node (lf 120407194837147) (lf 7084401006900703232156) (lf 1958119) (lf 3309935)) (node (lf 123708011454621) (lf 125358017413317) (lf 140203773485287) (lf 116558433779736)) (node (lf 129204361732267) (lf 1744981) (lf 3252619) (lf 12080242740))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125356405981236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 51132995510293) (lf 3416479)) (node (node (lf 82814444134824463330082835) (lf 15034081376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387137825643986964) (lf 139103053717661) (lf 3391803)) (node (lf 1286173) (lf 35738356244535) (lf 1892581) (lf 3539315)) (node (lf 2885984291) (lf 1035941177416278150) (lf 9372022478413690945710) (lf 16107372568))) (node (node (node (lf 1368199) (lf 16107618358) (lf 1368199) (lf 1368199)) (lf 8707709976289488437388) (lf 14430027926) (lf 3358995)) (node (node (lf 117110136316053) (lf 138552693194836) (lf 117110136316053) (lf 117110136316053)) (lf 104465886920854) (lf 140202833862871) (lf 3211591)) (node (lf 2214846491) (lf 96114251522628260181950494) (lf 7449960491) (lf 3539327)) (node (lf 55528357437477) (lf 1794255) (lf 8523800631) (lf 125354795368476))) (node (node (node (lf 9887797121270329483268) (lf 116561118134336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 104576584825608357357961242) (lf 3440927)) (node (node (lf 118209782210711) (lf 139653278580836) (lf 118209782210711) (lf 118209782210711)) (lf 11585104749883086422042) (lf 123709958095008) (lf 3277149)) (node (lf 14966579355) (lf 9371806279240076607646) (lf 13429788191944845393964) (lf 14227767303)) (node (lf 1368103) (lf 15906611405) (lf 208915598770268) (lf 123156577386536))) (node (node (node (lf 2214731785) (lf 17046683715) (lf 2214731785) (lf 2214731785)) (lf 132503030833321) (lf 68725718556701) (lf 3457325)) (node (lf 1269787) (lf 139100906021037) (lf 1603340847750348836) (lf 3408231)) (node (lf 87046200935750735069642768) (lf 1613893) (lf 8855504637150434525356) (lf 85772107743256)) (node (lf 1333088032240467976) (lf 132505178579089) (lf 14093884494345342271550) (lf 123156845821996)))) (node (node (node (node (lf 1409359877) (lf 139650057355316) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 14765695124) (lf 3547567)) (node (node (lf 29139004465171) (lf 15436734566) (lf 29139004465171) (lf 29139004465171)) (lf 1387137825643986964) (lf 9298154428528259072156) (lf 3350935)) (node (lf 10478164982626875768844) (lf 35738356211759) (lf 1974501) (lf 3219847)) (node (lf 11476967587) (lf 4899528713) (lf 16175194289) (lf 94568469331996))) (node (node (node (lf 40134925950981) (lf 109963645616186) (lf 40134925950981) (lf 40134925950981)) (lf 4228259887) (lf 6510272585) (lf 3277079)) (node (node (lf 116560313385109) (lf 126458199326806) (lf 116560313385109) (lf 116560313385109)) (lf 1499305) (lf 140202699579551) (lf 3195211)) (node (lf 2080595991) (lf 140200686117051) (lf 1958123) (lf 11274616839)) (node (lf 29140078338053) (lf 1679437) (lf 8523849851) (lf 139648446742556))) (node (node (node (lf 112711552966797) (lf 126456722931776) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 122060556427418) (lf 3309863)) (node (node (lf 1677910037) (lf 16913399932) (lf 1677910037) (lf 1677910037)) (lf 104466222637226) (lf 1892581) (lf 3318163)) (node (lf 1318945) (lf 175926223028272) (lf 139104127639781) (lf 15033171975)) (node (lf 56628003282983) (lf 647239) (lf 139104060407996) (lf 138549740404776))) (node (node (node (lf 10805715085) (lf 117661166649416) (lf 10805715085) (lf 10805715085)) (lf 132504104607913) (lf 139103322218715) (lf 3375413)) (node (lf 50031738724379) (lf 106115557073053) (lf 15906676933) (lf 3178861)) (node (lf 123705863954585) (lf 55531042086981) (lf 69826438291503) (lf 100065759117336)) (node (lf 32438747504683) (lf 132506252353681) (lf 17114579134) (lf 138550008840236)))) (node (node (node (node (lf 4630618117) (lf 109963377180726) (lf 4630618117) (lf 4630618117)) (lf 11068532859376786243596) (lf 52232641470487) (lf 3244301)) (node (node (lf 29138736029701) (lf 16913129596) (lf 29138736029701) (lf 29138736029701)) (lf 103366241058964) (lf 69825498701855) (lf 3473729)) (node (lf 121506572230805) (lf 69823350956063) (lf 1974473) (lf 3441021)) (node (lf 1400995) (lf 14027399367) (lf 974931) (lf 105563585773596))) (node (node (node (lf 40134926082057) (lf 125356808634426) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 6510256153) (lf 3522841)) (node (node (lf 30238650343447) (lf 125359358771296) (lf 30238650343447) (lf 30238650343447)) (lf 1482905) (lf 6510338141) (lf 3342667)) (node (lf 6375596055) (lf 105015911309487) (lf 68726792478821) (lf 12080701492)) (node (lf 95119098552483) (lf 7315628109) (lf 8523833451) (lf 102265856147496))) (node (node (node (lf 1433745) (lf 13422362691) (lf 1433745) (lf 1433745)) (lf 35737416572945) (lf 68725718605909) (lf 3457321)) (node (lf 2214797321) (lf 104466155389082) (lf 1892515) (lf 3514795)) (node (lf 53330676293663) (lf 12953575613) (lf 132507057823917) (lf 15435874311)) (node (lf 8486285992611741450374) (lf 1695943) (lf 69827243663455) (lf 102266124582956))) (node (node (node (lf 14027071633) (lf 16107765832) (lf 14027071633) (lf 14027071633)) (lf 3557187619) (lf 123709890928845) (lf 3506485)) (node (lf 10404368998033204142098) (lf 139100905971885) (lf 1612353545167495206) (lf 3211631)) (node (lf 123705863938201) (lf 125908377215173) (lf 132507192090799) (lf 109961363914776)) (node (lf 10994736881380318601250) (lf 5704933395) (lf 3187075) (lf 105565196386356)))) (node (node (node (node (lf 319495) (lf 117659958689846) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 122609976533143) (lf 3260687)) (node (node (lf 46732801122309) (lf 123159530176596) (lf 46732801122309) (lf 46732801122309)) (lf 11437512784544503578646) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 6936696433977169445004) (lf 69823216705583) (lf 1080990369708572840) (lf 3383707)) (node (lf 55528088969251) (lf 12175328519692063703106) (lf 679987) (lf 13892812828))) (node (node (node (lf 1155085) (lf 139650460008506) (lf 1155085) (lf 1155085)) (lf 12819226795) (lf 6241869907) (lf 3391773)) (node (node (lf 47832447049751) (lf 139653010145376) (lf 47832447049751) (lf 47832447049751)) (lf 864791196094234776) (lf 12986944728738600452128) (lf 3227987)) (node (lf 12819112095) (lf 140200551866527) (lf 68726792429613) (lf 12886007872)) (node (lf 125906229469349) (lf 14027432077) (lf 1711436586065690716) (lf 11274936360))) (node (node (node (lf 927837191354318982) (lf 15301640259) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783085) (lf 68725987057741) (lf 3260715)) (node (lf 10805780631) (lf 103916399665325) (lf 195720318328900) (lf 3424613)) (node (lf 53330676293661) (lf 869299194305052832) (lf 139104127590605) (lf 16912449543)) (node (lf 26940786663433) (lf 12396576851988690042896) (lf 14093884496544902529118) (lf 11543371820))) (node (node (node (lf 3422724115) (lf 14228774996) (lf 3422724115) (lf 3422724115)) (lf 3691405331) (lf 123709890863261) (lf 3424567)) (node (lf 120409073885339) (lf 9298023808194401697948) (lf 1892551) (lf 3342703)) (node (lf 123705863905425) (lf 1630279) (lf 140203773485231) (lf 117657945423896)) (node (lf 102815948431523) (lf 46734814781461) (lf 3285391) (lf 13893009460))))) (node (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 129205167022243) (lf 12544200348022960848916) (lf 3449251)) (node (node (lf 1220629) (lf 15301640271) (lf 1220629) (lf 1220629)) (lf 169328347856932) (lf 139103053652125) (lf 3440955)) (node (lf 18143888236565) (lf 35738356244527) (lf 1974503) (lf 3252619)) (node (lf 2886000675) (lf 1646665) (lf 16175194349) (lf 138548666662936))) (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 122060220711062) (lf 3178773)) (node (node (lf 117110136348821) (lf 139652204838996) (lf 117110136348821) (lf 117110136348821)) (lf 12953510069) (lf 123710025162911) (lf 3227975)) (node (lf 2214846487) (lf 106115691405495) (lf 16040960235) (lf 10200743943)) (node (lf 29139809902597) (lf 1925327) (lf 7986798679) (lf 126454307012636))) (node (node (node (lf 9887797121271134789636) (lf 117660629778496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8781505959783715651750) (lf 14967087323) (lf 3178785)) (node (node (lf 819742003801809030) (lf 16108011622) (lf 819742003801809030) (lf 819742003801809030)) (lf 105016045559963) (lf 1013431976714698912) (lf 3211615)) (node (lf 12819095703) (lf 1581121) (lf 132507057873125) (lf 14228185172)) (node (lf 30239321546787) (lf 14832738445) (lf 16980476124) (lf 125355600674856))) (node (node (node (lf 3288473609) (lf 13422420040) (lf 3288473609) (lf 3288473609)) (lf 106114751766673) (lf 68725718491165) (lf 3522861)) (node (lf 32437673631771) (lf 139100906021021) (lf 1603340847750348836) (lf 3424615)) (node (lf 88521357631641) (lf 55530505183301) (lf 9298226494919463764140) (lf 92369177608216)) (node (lf 1333091880732508168) (lf 132506252353737) (lf 140203773386943) (lf 125355869110316)))) (node (node (node (node (lf 2483101701) (lf 102266795671606) (lf 2483101701) (lf 2483101701)) (lf 26941055082509) (lf 14295793812) (lf 3227913)) (node (node (lf 46732801122323) (lf 1966159) (lf 46732801122323) (lf 46732801122323)) (lf 169328347742228) (lf 1826911) (lf 3375425)) (node (lf 121506840682651) (lf 35738356211743) (lf 16175112361) (lf 3375485)) (node (lf 1351843) (lf 4899512329) (lf 16175177937) (lf 98966515908636))) (node (node (node (lf 22541666230281) (lf 116560715481146) (lf 22541666230281) (lf 22541666230281)) (lf 7449485359) (lf 6510272537) (lf 3408153)) (node (node (lf 1237015) (lf 16107880534) (lf 1237015) (lf 1237015)) (lf 1499289) (lf 8265145767599913156766) (lf 3244363)) (node (lf 4228112411) (lf 140200686117047) (lf 16040943787) (lf 11275395112)) (node (lf 55528894341157) (lf 5436448781) (lf 8389615723) (lf 94569274638376))) (node (node (node (lf 112161729937549) (lf 16107700288) (lf 112161729937549) (lf 112161729937549)) (lf 35737416605737) (lf 1810525) (lf 3375401)) (node (node (lf 2214797335) (lf 17047617662) (lf 2214797335) (lf 2214797335)) (lf 104466222637210) (lf 1925349) (lf 3342687)) (node (lf 18144022470681) (lf 175926223028256) (lf 130307900350637) (lf 15033491552)) (node (lf 56628540153895) (lf 778319) (lf 139104060407996) (lf 139649252048936))) (node (node (node (lf 14026940557) (lf 123158724870216) (lf 14026940557) (lf 14026940557)) (lf 132504104607889) (lf 139103053766869) (lf 3391797)) (node (lf 32437673615379) (lf 139101174472877) (lf 15906676933) (lf 3309933)) (node (lf 123708011454623) (lf 55531042021381) (lf 13503516619794991923246) (lf 102264782405656)) (node (lf 32438613270563) (lf 8265082710607389065360) (lf 140203706269886) (lf 139649520484396)))) (node (node (node (node (lf 2483200005) (lf 12214460470) (lf 2483200005) (lf 2483200005)) (lf 97318390292621) (lf 47834326425623) (lf 3162383)) (node (node (lf 46732801155093) (lf 17046683727) (lf 46732801155093) (lf 46732801155093)) (lf 1499191) (lf 69825364451415) (lf 3506497)) (node (lf 103914654638229) (lf 34638576148527) (lf 1974441) (lf 3473789)) (node (lf 1351717) (lf 14027399365) (lf 974899) (lf 10469531676))) (node (node (node (lf 79791760533807327459983364) (lf 126456320278586) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 5704851481) (lf 3195163)) (node (node (lf 47830836387863) (lf 126458870415456) (lf 47830836387863) (lf 47830836387863)) (lf 1581225) (lf 53332690051153) (lf 3211601)) (node (lf 86441664369572614550798358) (lf 105015911309471) (lf 59930565189677) (lf 12214255623)) (node (lf 99517413499043) (lf 14027432133) (lf 8523833435) (lf 105564391079976))) (node (node (node (lf 1695889) (lf 14227767363) (lf 1695889) (lf 1695889)) (lf 11215841098488869093392) (lf 68725718605853) (lf 3522857)) (node (lf 10330320810210796666888) (lf 106115557187757) (lf 1925283) (lf 3539297)) (node (lf 35736342732825) (lf 12953575601) (lf 139104396091597) (lf 15436144742)) (node (lf 1384489) (lf 1827023) (lf 69827243663423) (lf 105564659515436))) (node (node (node (lf 7674638256168252833928) (lf 138551887888456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 139103322218709) (lf 3522869)) (node (lf 10404369013426501148690) (lf 139100905971869) (lf 1612353544697462822) (lf 3260783)) (node (lf 106113677893777) (lf 125908377247941) (lf 140203907735783) (lf 10201194520)) (node (lf 96218878664867) (lf 5839151123) (lf 3195139) (lf 12080144436)))) (node (node (node (node (lf 581639) (lf 123157516910646) (lf 581639) (lf 581639)) (lf 8707655931444491223180) (lf 14899929286) (lf 3293455)) (node (node (lf 83418980732527781374738436) (lf 125358553464916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11437512780695877238806) (lf 105785658228184424664121374) (lf 3195205)) (node (lf 8117414157133615939732) (lf 69823216705567) (lf 1925227) (lf 3408255)) (node (lf 29140078338083) (lf 1695949) (lf 1666398940255895602) (lf 116558702215196))) (node (node (node (lf 24740957921293) (lf 109964048269376) (lf 24740957921293) (lf 24740957921293)) (lf 16040452267) (lf 6241869851) (lf 3440925)) (node (node (lf 84023517438318590189256710) (lf 126459138850916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1531963) (lf 123710025212113) (lf 3490133)) (node (lf 14966595743) (lf 140200551833775) (lf 59930162339885) (lf 13422362631)) (node (lf 125906229502117) (lf 14832738501) (lf 208915598884972) (lf 13892911144))) (node (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 53332555702301) (lf 3309867)) (node (lf 10805780629) (lf 103916399665309) (lf 195720318328868) (lf 3457381)) (node (lf 35736342700049) (lf 565315) (lf 139104127590573) (lf 16912539772)) (node (lf 26940786647049) (lf 123709085556937) (lf 14093884496544902529086) (lf 13892943916))) (node (node (node (lf 1812127763) (lf 14362001487) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 139103322218653) (lf 3473719)) (node (lf 102265185861787) (lf 9298023808194401632412) (lf 16040911047) (lf 3482023)) (node (lf 123708011454609) (lf 56630687899719) (lf 140203773452463) (lf 123155503644696)) (node (lf 129204227498147) (lf 6241820741) (lf 3293443) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8c19a4a81865a0b3253fc49b092e253253ec37d0849191e02886170e16191a1a2c05500a60d1253dc57b0bd5292604d8a4894f30f5c1e984c894ef16b422785c08c4f16b42e043238646189c028461d8df2187253ac1a90fcd29ce1388a0294e316b41388a4894df156c2c84a6d8ae629ae2a5859094d30b8c533c20105992996145865503c50ff61fe84e294c71d5c00446718b5a19c2530c8c7099a230252fc447083d29760d781a30f8d296e19682d9059e0d7407c826094b309c44914a5790da2956252841e94a70cfc1a0805c891b0e8c24643e787ce12942644a51899e212a527c53d11812936011800894971c542e04a498ce20a22523c0af08452796266884c8ce319c44f285c0948b02bc521c48f084529062978208947f06d40fe821a947b16b42f045f38e1617cc00246a18e0e1a82307c7070c1d28ee46585a9105128e645985ab105128de480864e946b16cc519c4610b811ad635a839c94630a24498c93101ad28be50b8a2d91fa0d3a515c2dd052928264ff8a0909bd28a6138829e944f11bc2264a258b36170c511c63509bd28861828279069623f450b4a1f84e20a1a50ec0b5016217ea50dc1a9130d28661b484dc92ff123c213465592fe195250bc0b90b560a72165c0f9059528561bf84f69313099c12e805c8e1318d426e46df8b7a18d64c486de8c631c24318460d8c1a18d230cc61900a1284e1bf84f29423013411146098c121952507c8f903d1194e3848652837f06fc14a4a0d84f20c140e78a0312a6079a1a8c35111f323e432946af8d5e0e72505c157069d282636d86508d8b030c21246b185de17322fec6c5073a17f43584a0783960c5c14d46d5839e13da319c6d50c6528161398922940716a40e7829a9403006c00e829e93ff073c0f149fd839e07924fdc161128616fa360c097051d1a2e38e86c0864b014419286278c3a1be4345409f800a027c2f9870b0c4d27e6250841e93ef128c2f449f586220d324f9c6790e1d27c626a8008883b10741cc426184de098402e49ef8aae0eaa4f6c3ed099127ae3cc86ab8706107a2fac5f50d560e724f4c2cf089617c24f3c5ad0b7d0a36139828d122a16fa4f2c7090e2917960a2844b0961178e2f285930bc5278e2dc82c093c3165c2cd85e093bf166c4eec4e313b723cc14349d98b4a0c6c14e49d783fa0b324eac59b0b810cd619a805d01f20cdc167433583f20cd24e9c383084d2746356839c935b029c4d64335866a0b32320c5330b8d182e3058640939f0cec19e805c939b12942f649cb83fa0b4a4e4c0a31359271e10182cc86570ca419549c589261782493c9270599096e12d805c8423084414749c3890a270617385ca8dbb0cec16646078c0e1b74271421191c618fa0fac211042a148c0fa49bf88fe172a4dec47f0e230bdc2e546058c0a1c444b885c093770f7c26549b9890a26de17885ca936b155c2a484a3075526ce49f870e93630cc4199805c935f0b9c16749ad890a10324d5c4d7075526a621287c2934f14543e549a589c6268e36f8609134319cc147499f85de172a4cec2f5133706dc14a463d8e2618f24ccc969051d17462ac85d091d7171c26788ea932f0f041df85c6932b154c2e349938aee17aa4c8c5590b8d24d6147866f926a19ba4c7c383084924d63028934931b16b429e85be931716cc2e049898dfe1c5a4c3c2710515261619785ea93070a2c4c0c8f309c50cae195805c847308e409e805c8e7b1cf447d497f8c1219ca321c60d0c85199637f86648db71c4c36d497d8e6a23ea4bdc461021925e62ac85c892ef129421149758c5218de38686368cc31c4c33049738eb600224b8c44f081925be39a800892db157c2e4496b86960a144b4c8df0d211966386865892cf1ca447d49658e8e21f402e496387ce132a4b0c73d0011257e38486dc92bb1cec004465d8c721be432e495b8f0e1dc43b5895985d6172a4abc4a50bd1255618288fe92a719e43274951828a04024a7c3bf06f52536028839d0c32252e38686ac929311e42064947890a172a4a2c5530b91250e48483528da71b5436949358d220d4a38dc9350e351b9e38486e6928311dc20646818c1a1a0249fc71d0e3524f60ca80089277050406349398e4219f6384867c926f133443849358e3a1a3a33bc60d0ced24ce2c484c6926319bc389862e925f14cc2df492d88ca1702380c7010b3d24ae053829492530b7c14a492783fa0022492c04904491886354860380a2180c310492383460a1a490c1af050d247e15b87ba923b0ad43fc491b84e624660d48286922f05841a7491591c61c5235fc60b0d7d244e139828892230894110818d0415243e235847507552436484834e92171704484c691120f1c4c388490587da131a481c5a9034a073c26f84f50db2240638e86e291ff16a412781cf06960a6c47ec68f0cf31c7433c48fb89a2002247cc7090d2517ee00280510bee1c3430c45f9800a17ec2fc48f7850e23d626f88f38ce623c637f86de91df09cc14348ed84e20a2234cc60d0d3123ae236847b075523a602980550685239e002839d0bf21c1c35748e588ee171a246c3a90919238e303867091c316cc2df4601800a180c30048df8e2619ba46ec05104ae185c385866885930b8c164822091b705e40b5805c91b315e42f548d7839e13d246ac473090e0eaa469c3750811) (q (ReplayFast.packedGroup 6 0x2bb417786a3034610d421585cb0b8e2bc42e385330cca094433c827915ea16a40e7829f136e06260f78188936f18244db802b03c926de05889b695e30bc429987a90f5a154c2f587a50d9615a448146a38fde10ac3f189cd086a1f92142c27915e21a8c2e582ef15ee1f840d182850cf62bee5018af99142141c4514af784f22adc3368679142e280c21a8af484a3094401f821495eb171c4ec84cb0b1e22bc55288ce93b322e428388b6936f2764265858f10c2223c35646cb8f52141c3d346a384f216942dc86a3133e1f840d182850cf61c7c50b8a030ade178444d88a1015e123c4c7886b0872131444e428591be0a144db80910f3d1a8e2dc85a504f2267c55b866d0cf21a0c49f8a030bc2177c57585a50e0e072c2b780b504f2280c50b85b913c60b0c0f8849d0d461104365843507dd2bce3ef89ef0fd52bc61418aed852e0af255ccaed12b21ffc55c8aef886e1fe2576c845157210dc41f4ae7886a21120edc77112b2267c3b481db06060c6c3c485c70bd61e142b485330aee154c3c189030f01076e3b5899f0ed209e449181db0cd92ab65738aac95d71fa428387ea95d32b1c34888df12452b9e14b834715cb0a0c15e4ab7812e0a2232ec0f50cba07ca556caad10762adc3f6830504f22b1c347867914062b844644ae3886a2292560c43715812ade55b88a495c3135437c4ac380a21bec24e4ab7860a09e43c3829715861e1c55b88d1086a2b7e45d84c5094a2b7621588b0956f19f439083050b4a16e455b85e11176123c2624adb886a22ea56cc43710ed290e52185e0956f10d43c34aad956e2ab417c85ca95af10d445c4ad588560fba569c5251597001432f81f2955b2adc14b8aac956f2b2c55b497581ea25d401d4ad18ffe2b3e21a8802959b0e1426a86a695970d1c14b871105792b1e127834c956f0a5c0494aad956e2b1c3c38aad0ed52b1e563883b155a1fca563cac70f1e2ab43d54ac9886a1e8a563c30504f2282c34786791587280c21b8ac2958b10d44374ac3868e0af45568ac19192142443b4ab78ffe2294556c2f50b95256e18185ec81272ab4049895b086e2ae455b4abf90a20ac44054abd834a137a55cc51515712aee0d28a089573213c1588808956f20fc15887f881272ab4049876d134f10dc40a87d58a2a2092049c0930f1a1e4c3b2878b049e09e41828437069a1e643478679140614243d3409381261d9c318c437134e1eea049c0930faa1da413c8305141610dc34787db0cf2280c28487e88127093c049876f04f20c141a6868f03b719e450180d195621e0a049c24f02ae10dc1a986930ca6024c41685110a1220d441b81a513fd024e127815706a61a4c32986310d221b6c3478679086e0c143818ab301261424464409384f2024c068829901ae076c28885c70a1222fc55ac53309bd034606885090a2207a40d288be956721cc28388749563141c3c24aad905e1ffc556881a955f06940f44aad8fc21f043cf877b04f21ba41588845060a055c47f84d511412aae2d2829a955311840ae8108943b1ef43dc85fa93b3216c441874d0bf527461f684ca924b0b8c492495584e21c2c144875f91be19ea3a3c33905a90fae01c83eb00ed1d0e13a82770bf10cde07c833705a11c7619c82cc84bb0b5c12e826705970cac165805c8e271124169470d8f1606a43d2470b84e20a72383c2710535192e0fe86e8836717cc2fc864b0d5e14ec0d947058442152c1d5428d8b660a32381c27912a91bfe3a780088df31d7c00446f78e520022379c73900111ba63a380088d9b1d2c00446c38ea6002235ec76300111aee39780088d671d0400446a7804e00221c2c3d507091a363a1800881830f341b080c08c771a3431d439d8d9a0e72028c6cd00a1001636680048d471be437b43f98e0e0fe2315c7070c551a7e38386a68c371c3430d469b8e1a27422fbc70d0bed1a16386869e8c271c3430946178e16185a333c70b0de5195e38586a28c931a6c32b46458d36199a30fc7130c3d1896389868480d71bfc03546238dfe1ba2222c71d0889062638e8188810b1c74042459f8e0a167a30fc7030b3d1116361844487f31af41fc461b8d760fe21cec6b3073906263248188826f191409b40858c4a0212035c62300d5014630f80508c2f185c02845ff8c360142002c5ff00091ab600d8a1c8ae30f44356456f84f227620e8c01d03a10fe61b183f8893f0f442b843dd87960f7224ec3d10add0fbe1e7849c87030f3c24f437186be0dc201bc019006d030600f8380817f006c060403b803602fa010c021007507561e983ee8193008c06440c78046031a012c02503a9160e1ec858289630f5c258458187b21602257c3d7095d16161ec8584948308fc52045e587ae179249dc02312752a9e1f4805c954b1294262461d8c3a0142524c46514912a8e13b8275034e17e2550c0b9053d252e24e839d12961b1a54fc0b9106117de2fb8004953b14cc10e4a9b815e109254cc1ff04391a2634d8688952f09cc2d982c3050e19b4341c71d0d0508e60398238952b128c2f6425f84d6097c02e4a938cda1c0638e87008ac3063c004454f8ac2153c1d546ad873a15bc356870d0de92a46247841e951f111c2f64a8d878a0f1c1104a8b922a0a3a371c71d0dc613ca544c5730bd52a1e3b381a90f012a161dc83c50b212a0e0d488c0866b) (ReplayFast.packedGroup 6 0x16dc4a64be388de10325f0c55917bf0bd42e446e38dc61b625eec53317b706a426f4bd98a1a20e25ebc507106d2f560d4898112312f4e0ae809b06a62f464b48288923309c448c4bcf88de172a5e6c3c50b952f2e048828e979310e44194aa1839e2a825e3c2450b052f1604b89549787026c1474bc186ca10225dfc55107552ef61488940977711dc2e54bb98a5a17aa4a7c94f08192ede4cb837a976b240427b4a0f941e0d4a5d9c699122d2ec640785b3104d2ebe1878bad82aa0d3a121c9090b7d090612082430bd51a962ca83f107ea13dc2fb86a501812eae11d8baa974f169404d8ba6975706441044ba98a0e14541c24ba7862225525d2c27106220a725d1c109021a04bc5d0c0450c26186234fc0c10d3e1aba310c4f509e6073431080c0973f04ec0634b9d814610325cdc1cf140613e45ccc6230cfd2e5e1bd8408972b11d41f084ca954f131426584a9154d2e4e23584a3098914de2cd85de893314dc55e40b78d5e12642ff40b3816e02cc2fd4a6f84f609f42fb43e584d60f945374b9186ea103a4a1c9430b8915f62be85ea971f09a4176835c971b2e2c29e871791e21c5c2df4b8b8a7a2af25c4c2c300fe18ee16082c30a4603d431d86b4829f039c0a7810895e30c6c13c8af11272285a5c3c04f02452d664418b58970b093c4fd4b83899a2e062688a6296df2d5c5b74b7b86122dec1a74b7f90422df626886f296f704941614b79845e15c20e8c1d103c9281e13c8a0696ef15cc2f44b758e561e5c4a64b73849e2dc60b0835296df2db44a68153062a0d3a5b6c24d06260d325b5c6590c312da61b781ab09c52d9e12a894c96cb066c2fb428185020b02335c27914050966335825896c7150c1ce86ee96c317f445a4b5f9636135c4b04b5d8e7a212a5adc75910c225325acc74d10b625325abc25502be0d4a5aac7a905e61faa2fec4d10dfd11a62fe8468825b04b41614b538fba1cc43ec894c96a3057c2ff4b4f805606ac0f44b4d82a60d3a5a5c36d0a890a0614085f8912b22541d54b49913e13344504b4790fa0eaa4f7cb4313dd2d162ac856316812d0e2a9855d168322441d549ef918222244f74b2f8ab22cba59fc7eb0aa61f9a59ec7430d5d2cee0ce84de967309d413b81a70bf22c0259bc15d069d2cd614083f50c3d003e0f1800f03cd2cce1858ac696630bd417b878c965f157c4604b2d82a60c241a74a43849a0c1c1a64129825204ac2f044dd87a20f3c2ee41db86c61c0206ac5b9092a076a049c0d50f9a137452185cb165a0a0c17a82f701252cb61a382bc964f1efc1d54a438f6a1f0426e87b30ece1edc4ac8a430f9e10ac3e18aa5164d290e2dc831b0b4a1f0413c87670f62025c14489550cda02bc05c893f14861f0a26ec7b509ba0aa43d84b27886a1f1226ec7c10ece025c489867311e21f2c28a87bb0a1a1f1c1b4864109b92c8621b87ba963f06c427140d581aa22943c38ad995b22b8e28a88cc932309cc55b41db863e178206ac1db01aa206c154899105562112556c67311e22b8a4c8c82f0ffe09cc3bd88a3132a227c4c881a9136b25a4143499190fa26443f0824f158e0d4c181830b02c2229c44e85c7136a17b2505c30b1415269e18185690bd517462e886508cdf02440ab866e81ab076c55689a701aa2c845938b1f034629d428687ea963f2c7c155880e963f09cc55b867311e22c7c596851515c62302596c43716530aac40a4b2790561f5c4278a05034614542868673107e2ca442541f1842a084c02181f10bea1842590c09716422c9c415884b109e09cc0d48515051620fc595c673165323c44814b27862e2c8e1558824964314342af86b1109d2c6e42183aa81ab025c5908b2314ea1b0433988f101aa093c3f587e70a2a240c3ed40d5812e2c8c53a86c10ce6182458d80d503d12c9641c851510592c8e286851110721fac43a8913049e068c01a8b1896432c7c59085c6962b244c1858b149643025c29985591072230448981a911e92c7e2868511163b10dc43a4a75834629d258dc66f106a06a449a4b198caa07a258bc437085621b2337c66f12252c564b4834e96270be42e74af795ee1092588c4f3161b188c3394b09834624d2580c313062a17fa4d3c1db155a269c3f987f1161a20245808b08961f2bd43284b018a2a14343fc8805006a2c044c887d09603093c0d28a0f1601269e55682a9134d2c3615587f496170aa43f94b0988562002583c5b9061626da582c7fd07552c0e293858296030d4c1a6816106060c2c40189cd10192bfe0b081570f452bf640c83aa95ef0314258841e95eb1b6c2714af18b7226da576c8ab034a1f8a56fc435103d2ab63b78adf15592b8e32084de95bf1e144ca8781150e23bc55fc67311e214544818774955b27143b644e989d2171a4e2c2a90ed526de2d189c48d4706dc37b41db955a076c452878710762afc35188d1136e2b7a55cc5a90da926de57187868d47025c3518ada933f06a4481c36909c51a8e18d85b90b4a09e4262848f0bc21c94340867714060a2c46481a90a0a230a2e8c8df1409076e0ed882f0ede10d441988390b8e163c2654319886e20b218bc2ef0ba10a163af828a83b72ab40ed8ab9050a0c0c18d85c70a660c5c42288a7133e1f842f585691146154c2bb889f1206228218bc31b0b960c5c18c8303050609e455b866d0ce6))) (q (q (ReplayFast.packedGroup 6 0x3296171864b0599328e2d68c3b13ce1704650c53b08a225325fec8df120e0a3c1438bfd18d5191e0d3819b0bf105963238164993f319452a4c9d886222c264dc8b1085221da64ac8b1192710c443b4a6f8b4a073c27b86eb0dce1a0439089a193c2280a061c5150a0e0e14061880b056a0aa430841e7839e16a401a8a6f03cd030e28688c30a0e232428b87cd0a2a0e1443b8c93015e06a464b882701861e1c21b88a5083e3254151858b134223c42718365081212fc22385eb15ed26864d08087081a12fc64cc4391175325628b87cd0a0e232428688c30a2a21dc64980af192e209c15582af1929325e0d482710b52073c14f867b0cfe1b6c3048623180f301c2714c958a2e1f3428682830a0e14541c2887719260af415188c30f0e10dc452841f006a06a41418c951342182447881e917b6138c124853306ca164420784090a5a111c44a84830151325620f80870122103c20687ab077e111c23c889517722bda5d2c5a51749324e28a86ac992316a40e78a1b191f2c3427b46ad991e10920f3c1cf0b5200d4340864914060a844fe81e704f606ac12a824d0d59323e283838498d3156c2a588949753145c15e46a588de171a246c05509191a7e1b186a486c30d8434f448d804e12325cdc35f18d1257600e895c96eb16a446b40b3803602ca5adc5a9173502de1e780b694ff0f3c53f4aa794f22a9a34fc3cf0d3d17ce1af85f2968b223c5ad42d98f362dd2049c1d701250b2e16c82ca943b1cb450e427f804e2ea20c4c27f03112bce5798b438aa22d1259fc54d16852cbe5978b3e870b009c1c24c8d82c617fa645c19100490a161388097050a0a7a644ca17190f1a042cf46558caa0a1a642c64903c5320e006809e99030c144aa4c7f8aa2172263ec65513fd2d96144828701322d92516ca2d0e0d27ce2d9830513e531ee48a85c4963f0dac58f4c7991320eaa63bc42d115512362c1838507d213242618179091931d653384d88d3f124c248869e98e713ac2044c718046009c2124c6f85e231b624385cc97e7107c5f98af698d730ec5ec4c6986ce0dac4734c67867217aa632c4ff0bd1318e0a584ae929f253c2074c6189a2212a62fc1410e8d31762d083130ada177a62dc15d0ec9316617082ce98af14ec35a4c55886a10ac4544c5382c60d241608185045217ea0a0c141019127ce13c8a0313e61702628c95f09bd313e21b889c989b0ea4297810105a5312e04d80910ef531262d68a328f3b1e741d54c4788ee2e5a622ca03142e1e0a621c0090d9a1a9c011842698831f4c0d187b2987f0f641eb85e89533152c54c4c3d85e624aa61dc5af0a6a16fa604c457181117ce2f9869d06e130e623b89a5881a10240438365134930de2ac88e4845708bc11584f4986b02341444c338352139a618c4870aae173a617c57712ad30b60bb816900b930a62a485c893671b6c5c546699366177a12bc30d061e180c30b86691852114422e86b504ae30ae2d785390b7d30a630b86690b8217142d785b1129a150412b4c2794aa142c28d83848c6b18d44f34c2584e216942d680b9142e255433d867d0122241c39089e70b8228f42ef843b076a14842344c238622308651e8c1f8e36245a600c45108ba1a6a4aec1cb038e17ea18cc31912b929f623c817b0812132c1db837a90630a2460085c086330c6441c482d8c3e1b923dac47911a50c6628a83188e7719e4480829f09ee02bc53e43198f6a0c644168431106213c439d8385183b032c3084c1b973213da60cc447096125764ae88368113035c04485f8982f029c4a44c15952228f2537c30f061a1a0432481e503ce06ac0ce82550d5a1864537829e9827021c06b4c11964a1c642e04c0f839e0c442d285ad04e21c1c592867b0e321c9446f85bf0b82177c51e891912460ed42b5843b16c52f5e2b888e30d262db2592c2710d3219dc3408bd706991ed63da8b24981b06a447a8918906b06a4504470986d2116438485c48f6b1dbc41a82bb0f69302e2288c098b6217025ecc5c10b7e0ed422886ae97af0a6c0ec8286897316942d6827117ae0a6c0ec82870cda238c49f871509712f5e2d6867b0cfa241c39084b98b8212e451e48358ede0ad43f98bd717b220d25ebc319101e06a448c866d0ce6240430488f109c620e45eb8c078b52073c4fe838909ed300e1a68353175e0c345fdc16312992f2612a816306a52c2e2d684f70dca241c2e0431996160c6415687b4863320e428382af0ede14544168bc9063220bc28a882d0e760e14157876f006a0aac415850d106a06a45fd8c02980b021c4a44bfb884a02bc6028bfb126324c41474c05829a055c5ca879308f22e5a601c43110613006043897097ff0a3c1438bfd812a1d0a5fdc087012225243c9499f8c3217fc2fb874301160a2218cc2af0ede0ab43da899f106a144418c499f83521b0433988f1133e2c9238bc1a909ce277c38b4bf986260c544a64bf786ca1042551c28f15460a225fac677050d2fce1d08447172d2fc6043840c97df1c3c38c893f0d3219dc5ab8b6d17de069c0cd8bf10512165c3a185ff160204a41a74bf18116034c2fc8bec97df0a3c143809501a61d0c5f6cb01069d2fae4f383111219074e0e982a492bb13544ae4be98ac6173a5e8cbd1122d1846212841f0292031a021c6170c22010a5f2c5b517c92f9e1b5874297cb) (ReplayFast.packedGroup 6 0x25a447643bd83fa0ef2194c2e3080a0ca44eb440593560d5c14682e300de07f41a281b90442086c299855b032e06dc460840510110ca60eb89ab05c6001c03781fd068a06e4124823918de0ca41118533078a156c09188c1118e209405089c714110ca61248303032e06dc194896298df001c11c8249060626ac14682e303fa0d146378223032e06dc0568963023a03e412f4c6f84720f142ad83bb11461e1421a84cb117130f6457843110e92f36218883e977f28243b64a7d915610c44384a5b885220724d5c06f1355258e463882514fa2022150c8bf0352201a14cc2a10b2e0a62202c9630e2e23d448c828f080a206a508c71f0bbd24be2d1880086af0d140fe806f05c60d5c52d892e86af01bc508835711992e3e1e28120970f0c0c4eb4b7f862229f254ec679127e2e9454bca450bc129f64ff895314e5296e1ab8c68942307f41a282e3125d242e05c83ee84c7233c2d6890b0699096e0038a3f04c6096a4e3c7cb150620222a7cc0f104906e60dc854f0445258e2e287190cee0a1c1388a2510410ca60fe82e3059a0b4c0a18345000e01bc12f8328925f063c111470590f210e43c445858b5a26da2a3c43910e90f261388a16877b063c10d434580de0d121abc563177d0d1602689aa865308842ad8704862f06dc61e428d80de0a3413089aa85a32014443885d104222fc607884a822b102408a840e851b13440fe82e3129e0a34204811505a50a360fe82e306f60f040c78a1084df0b8c4eb426d96da328a130c37309061022103c09102ae24d20fdc34d12d224620b9cbcd0b91047e18d8aaa8233237c48389d50511043e237848115f9040e04c874280df0b8c07e89ca80970ca4168403d807a05cc0bd876d198e207a01ec03d171e012c01e8269021e1ce440c832b0092048416480fd0ab6152c57e404b821e012c08f803d024601244078317104e0ac43f88bb104d21ce440c8b8f01ca09cc1818143058601743438683047a238c38782870b7e065c54e404b807a043c18b8827101e2ec415887f104e6021c489804b04d20d74336868306060b0402688e30e2a083415c876d00de207c4b18815020610dc40d410392c6143453e406f902e204c2df8119076a148c22c845116c6206c28a84db172d012e47187150cda1a0c134812101ca0b140f5892f044100f6087873910321f4c01e826f00de047c072804b1052296c1ae880f06062e1c41382b705621ecc3f881a3152d012e01e810f00de048c025811f04de174c081882719720d7457e80fd0689040e2e9803d021e01bc091804b023e09bc3e982b706ba0d1415882b901fa1fc43b68afd1882040c38c840d0cee1b0440d40fb840e2bf2037c2b1170e209c3f8806f105203ec3e94103931a32d207dc7f1010e040c5bf406f970e209c3e98087007a09bc08787391032296c1ae880f17620c0c13989130cda19cc471868311e21c5416180e50242012c03781fb104206bc07d41fb83f62bf42df85330b22179c22641fb8a8e15cc2c840fb904e1f4c29e84de807b07ec4e3880f10321ce407d89b1105216e41ab8303007a021c0878273122619b434182c301ca048402783a307920ef42c88cbd0a0e161207dc7d3007a271c407835d0de6043c40c873904c203ec41382b10fe2330c1ae826d0f66021c0d2853d051903ee2e68cb90aae2bf402780fb0241271e01e87d3170e209c4e38b7e970f043c65785cc938f206439c8a5b1052021c0fd81038a7a06bc14788e30e2a279a01ec10f023e1ce440c803d065603e402e89c70de500f65c3810f02460f246378827101e043c0918b87074200f408f87d30206050c379835d049209b43d982b10fe2281462086730cca085429e8cc389a2208265ec2450b212e1e0878b86997315242e646fb888e17a22bac4331029146602886fa821f043c0fdc2b10fe1043e087881b0a2a205421b82b90ed9043e65e844f196e07ec28c8627021e1c64124826d04d2192462087b30a2a0ae440a876d006a07a228cc739103220a44d88a8883f709bc087c10f056e1ecc15c835d060632f465b8479103e16ec227873910320464387893f03f6296c41485ad136e2074102c27f0c2107ee38c86770e1e1a0c4078bb104e6281416082870fa607ac0cb854b0439046639c88191316189c65c880e821f32f439c8819185a05a4130817b021e04640bb844f19860814407827313161c6433b857507460a1c66481fb0a5614646204cc9832e086c3e981af19690816195820505a1331e28a8cc588722052661c17b103e05cc3b68cb7086a206a28cc5910a320752103c2cd040e1bca660c81d197f10c440a4cbd995a209a65dc4d70de532e652d8828996f120c2388afc996b133c4104cb381fa0b3a658c52b059932be2ab854915fa11cc2e54cad8b9230c4239854915f9329e4628311104124f63c0888710ba1d4446187c717de170205fc425083e008c2f2893d05a900ae28a88a2800300040158095017e035a652cca503520584065885710f61d142cd85b30b5e16c4143882f0cea238c30586930e2a2dc45ab824d049e1f84653894d195714ec654c45d0b89329e181812f194e11846258108994b06a4181885710f61d145fe869116e22d5c126824f0fc232a44718715187616fc2e0853b08c211443cf894d061232944174ca983520c0c065828f11de312c4178ca78f3e)) (q (ReplayFast.packedGroup 6 0x1f2243ec001055a21a628387ca8d1b10e43e243af8a1614243dd400190d21a3400085a50b4221f444483af0b4a0aac446c5071049222642581a9110a113c2cb86718ce20a1a442c597081a102404383651305220621c88b490fb16842d280010d1a2204434887d070e2214444888d0556209c23b881e911b16942d0888110fa0e1c444840906f60f04155882711ca207a444c8511092195623b8655081122162d280010b42220421c887c9103208c155884c90fb1424594883e90d300042d089e5055616842d2850510451a36000868d108a213c21b88438a2a20fa346c5a50b421a341d74819886e2b123fec86d0fbf10dc44d43cb8872207a1d7c2ab104502fe1d78874800300042d185a107960e1c05f87df115a0e14212802311f616841418597054222fc14388e3134a1c5453b47df8a0a141c2cb87df11c62a0c14347df817e000438a8627089e0b6446047bf850e26943bcc8e3089e292a35cc50711810f2e2d083ca8517141c022c4d512e500062d1862b008a1684000828b0d6f2e0445f428b8b42000435b859703522ab414546b7810e025c3bc400180021024346c5070b420de61d783ca800300041fd85090a0a265c1bc40018a0e00042ec85090a0a228c32ac997188d176626a86fe808b168c02285d90c5722c4309c0c31199176623b80bf8b4202fc1e5c3cb10e60f7628a88c68797141c2848874817f02fc28383af886e228a05fc437114101be2cb865503d1011600085a113b1000621c8435000200ac435400180de10d421c84b30b4616942d085d3017e113c0008045075211bc1ea40458d1a1f7c24288b111921efc43b400182c2165c0488bd10bb2000414483130346069c33a88e30c66182c3698693021a12f41a98b57075e0f2c0ef8ba30036035a000c59701222f442ec8315087205842d185a5051618d433a824f04aa18cc30586d3021a12f41d783dd0d721adc3158613000201123efc68d0f4e1e843cc87bf87062bda05fc5a1096610e40378161019602fc43984cd10e20b660d489a4817f168c2d085d311a610242068365010e2c5418c82d9017e141c45740bf931e0e0c30882a3017d0b6614185970542232445f828b0ce623c432084e480df015c21c81610966168c2d085d301961efc3ef844f08ba1144230806f11c61a4c38a83bd06a62d5c5b689170632093c18183150ffa30ec5a982d9036a206442c874910fe2dba40cc6a7017d1ff645f88ab10e20e0c05f406f8b2e0a1c14481a900dd1f7e2dd81d70b26165c2e0893d0e3206a45fa47bf886a10e42d08593099a222c42f8755114221cc5f78627089e234a3bcc40d114101be043840d00dd1c763f08b430b911a36413881b090a1e4231ac597136a0d4a1ecc5e5059d0f5e355887687ab22943d5848308e222521e9c48508de12043ce435789aa29344c743378a2e231a194c0b91789040e081828e852b191c3a1808f0511086610c829484df0b944b6405787a60f644488057066e2224137884306521de415d82b5055e1efc3fe881906ae06a44468591049230fc5bf88988653224428a8869065218d2137c89107aa0f5c15c87790a2a21a4218826e8c6b10c4440460f889e26922c0c1a3051d159e1828b36806f00dc30785fe875b093c4ff43a7814e24a21d2c1630c050e7e0e78298823f09e408f432987aa0f5c20f405b85b6172202cc9070b7d015e44880570a1a222202bc32900b614cc44883a7073e136c02b87df0ace0eb41548058864f064c01240598ffa2f6c37086990cee281418c805906060c9c563884280b30e9402c82cd05aa0b9c08043ad8a0e206444687df0b020eb4158824f1085160660687fc875b206455d87de80af0ca444883a5168631a41d6853300ad139e0d481e480af015c28a886880af139c31a88430b021ff41ea83d70d1a21f420f888106fe015c4428493055220641888a6e80af016402b83d307ae0ad42618a7908f20602346c2b5086e1de231ac58105621ff22c0c0e109cf30fc44c43bd86160d3a1d6c88d06af1354346432986521efa1a2c27106222aaa19bc4d10d190ca628b88908597055c510420b84e608260d788f680b7016c1d3820b032a0822105c2cb041502c613e80b1053d0b2e0fe868c84df107c440420b80b60e9c0ca820a84c7113c261425b83522f6c47988ee844306a44ed8bda843709c45e841b9869a24244c641b589aa00e2037c89f012e1e0201cc2e3000e07f41a289ab00720cdc03b8b8700dd062e4518ad70f0901de12f855b044101be171834503fa00e419b825b0e3a26ac1d683a306ae0a3403781b90b0201dc15482e3138e062c29982210492213c447875910c22304451880904c614d422a86af069a1a4446f8287051e02743a1418b8f962304467880901c318d45ed4077864e038201cc9ab07460a34171800700de07f41a281b9036a09745408a3f0442086c54685330ab60eec0cb81b70b020384181832b02ee01dc0918087015a00e441287cb1182202450d866d0ce619e44788a7309ce22841b4887281c307f41718345000e097410d81b7031626ac11083bb151a0a3412382cb185a01dc09180e1015906d64d582e3000e07f41a2826f077a08e419481b504b6088c07c8b8e8653001c13782e3068a07f44d58329077a08e412483030f6e1ecc3e5825f0ab603e4111811d036e021c3d8834d080b) (ReplayFast.packedGroup 6 0x236a53cc4d518e2002237cc28d0df11efe3df87c8949b15e402e4957870a107a246c48d00b9221643c851b0f9d1f7e44e847f0f3d1bee1a78bfd0d211afe2e485cb0b0e152437d8af28a8f21dc203c9790fb50f4e2398551164d01be2a388b880030f4c03782ad0002101c28d850b070a10dc51f86418b5221ca203c43507a701bc15683d30a1608a21d7c4730755053e320822080df032c141806f057a0d1c1e98957045210dc0a788848453206c2d488a080df0f4c155806f108a10dc41f8509029f14545bf406f87a600042ca85930b2e01bc3e08097156e19b433a88e30d061afc3498715029e1f1c21b83af0f76293428a84350f8a129452a8027072a130c264844f029a101c1b682290b821f32114ca4d094a1cb43dc87bd0b26165c4e685e906060ce419f89cf0632160c02f847f05820b0c28f878b069608a407380ed1299053e2888b2080df0f4c00080cb12ae01bc3ef814f14f20e145948a5510312ca621b8b2894f316ec28a818b14f2295401384a5139a17a424689ce829f165c451889f0a2a06a41c28287029e238c0b08ca50d260d3a3efc50d0a2202fa0a7c8a1113a169c52a889a80df255c1e980010fbe01bc0a78515070a10ac21b8b8f0ff9053e2cb8ab70ce623c433a860b012e0a0c53c88cd1182271c11084e30a660db42e3844f086a22e425289cd08fe17a41818339067e1ea418c858302ae25ac084814f0a3e095412680ed168901be1e98597114a21ec3a2802b113e21ac0d4803504420a1c03785330cea19cc12a824f049a171c2e4860b11e21f8422782f905ca2c7c271879f06320ec40488157021a053c5d047df8a220e141e9800117461f7c21b8439170e22723efcaab0b4e1f7a5d1c511070a0f4c000886b16522e3e21a886f170f12944e682a30841255e1e985070a1202fa3dfc5a90f650f4e1e987bf12ae00040658b7f0a2a0e14442841f0c22129414b84390b1d2dfe463884f0b522c8a5b7c2a308492d4e45f85a910412b16212802311f528862408b1a92af255c15589ab936a26aa4abc8470b4e2132442c83f10e60aac2d488148f7f0f4c00080cb0a0e142442788750556265c30884ff0872255c45c458f90921416155881e87a70d1c06582830b1e14141e98001158a221428a83850f7e1eec526868d883e129434647bf8a2a0e1428283d300021efc20f84a50ef2220443847798b26165c0d487788f7f164c2cb8a2103521efa594c8730b4e21b2442c2830b26165c46089c70ef30a1c3bc8884958b14141e982830b26165c28388c10f96271c14388e30e2a170422782d88a0b000428685110a0a0e1443a8a79083e129421c88b8956b10c44554aad8d1a1eea555c873086222b2444c889084a0a8c2f54a8d8152103a541c46f10f929e646385a7115d29363e485a70f85288645585a7117d0f4e1a380cb05060f4c2c7c2ad0b1d26d62d48a209357208c2d588ac932f20942d588ae8b1f2ea428584ed904a16a446343d3936a13b400082830b2e29e44d58a79068e032c15e867311c623c43498a830a2a141c44483850bd60c0c151834f069a10940a68157132e163c2a4855907a62934265824f0f892a0e45c88c1138e2ad44724a798a1a22e4529c47711ca13be2778408936b23340618507136a22c24d5c289050e02444d54a4d8fc6169c3f444ed8b2e29341448287010e024427689aa949b00040b080cb050619d433988e30c1623c43498353069e0c0c11685eb149a22243e5824f16ae294a444c5150b0e171c242888894a70a0c44787591182271c3f584df09c6251c29983b10f52171c048844f174600540864a4d8a1a14442a34a3f903e208c52a8a218b4e20724dac5a7119126ae4c189470e19265e2e388e5090a2bfa4a3c2f9128d260e52e8a750f5d13b620884cf07a510462e384ed0821214e0da86f28ec70c64382c1b50d7518d621c87ba800300042cb86350fde260c3e781a312461c1433988d10ec6182447888290556214c1278b8b03d2231401a851110f11c160008705117a18d43f78597124619cc4788997114e00044d5499791ca11dc2998abd118a265446748d58a2a235231ac0010c6a260e15688290b52142c4654635800218d415588290ec700042d4893d119518d600088530f9e165c4cb88d10c6a1eb404881571306232c2d388b30ec6145413f8879006a2a6c51847638002233a31ac00110a618d43b189b4940b145443c476388f2102427588c50352221231ac0010ec622f43b083190c6a231428888d5887221e202bc05711a906d602b81b48073015c01c407780ae01da487c057121d0a3602b828c93cb015c616498980ae262212ec05704b90eae02b83aa8473015c11c49cf80ae294a4d8c057139d23ae02b89b084bf015c12f48db80ae23aa19ac05706690cae02b832a80bb015c02e486580ae236a3b0c057036a002231ac1610002225c43287610b26165c0d488ef17fa18d433688e30d22093412a86830e2a2dec2df85c1187632824cbc0010f9e165c38288bd132e2314110853311ca26d645389ab886e263e4c78878932f00042af851111ca23ca382c00101961c144c7c515119d260e000893c92c7015c0da86f8927b135435e4929887221da479c8a7086e21e244ccbf709c9224629d8468911302a44a7487d976e1022000c5a50b4200044468822800300042d0887d066e)))) (q (q (ReplayFast.packedGroup 6 0x17545484d27862209c457485bb0866151c43a4957891e13c44ab4d25918225e43f34d2385ce2514690cd1b0fd5100e446831108060c6413c85b90bc21c943408a03164a347e15a8cc89a3b0bdc17c87d088072234173840315d70ad45758808995b06d44b74aeb9862172c2e484730a922c12201c31114760b9c6568403036a25e44b9440393061f9c2018aea995b0b9c4a28cad1a3706d44b94cad862228ec3f5488d855e206c3c882af195a223466ec2b50fe1223641384590b5a205c40987370b821c6434c888d16da337214ac5ad08b2170438c869916da19dc2ff829500f932b615a87f1195a0c643df87d305f2343e4bc882499bb0c6466e8d0e995b0b9c4128cad0b9534662dc85e1111a1c92548c3fd0c3d278604d8405880a0d3a4e9c93f0cf20e0c4e980af13c1100e539867b11be1b6c50d840309c5278614e8a9113c12ea62378ba89a2f073c50a4cd188de120466843a5813623b20aac1550749243648686269a2b006c00e82988de70a343794d13849e06e2382c7050f5d344649187d6982316b422c8c108adb09c418885ad164a167a007c9010cf20c440e78a0313420e7c5ba827b04fa04d42b6803b0c5218b400785f69a1f214c3e94d0d839615c24d0c679127e2682685c3110616203a007c61d04aa003a684c1bb0d7530066008618813f09d413b809e9a0f16cc66b4d058a2e22ba681ca4b05ca158c2a885cb08de0eaa680c7a319ff119401f87190c4d335e1398cd699fb166c47b4cfb916216b445887c311562e343f14cf99186221c3a8885d0c8a1e9267bc2e50fa133861a7868f0d2224fc46f89e1050d288621987f88cc319dc2078087051d196e269840d08de2882322cc4903eb1c6401fc6990cee30d2009c65b11be198412781a31476248c1898b0104ea00fc0fa40038346093c66781630c321964001871918563382001c0030cee1914009828e99e3068c4cc8ac699db23246768cf099eb1fcc5838800911b0c2c4464cf3914a33bc678c719189133be33b869910f61d1442b8c3499db19dc34c875510be222c61a4ceb8fd200e601c8a62999333244034c35997a040e0818277186932f65b68cbd069e330c1a94ce988c20462673c90d189133960d4828e99c712145894ce1931a2fea009c01303e92fee6298b6d0b5a189c2df845d08a22fec5b14c83849e068c49181e9051e09d413b80191905337e12a85fe99bb16b422c85c10e321a640d18ccf02c601f2446c2730d3219dc344888d069d12ee25d834e99b7133c1d546a789a21a9a572cae5077933661a7834d00d2092c0b24171802e027a0b3c16702e125fe2cc897e8bab175427a4a118ad6187c5084cd7952623ba66ac2f912f1322e2a483ae9477093c51d423b8476322a4bfc97f0bc1334e1a6834f04aa05925fdcbfb199d33462678b1a884f0e14213406580ca05920c8ccd1054a06441664cd1854a0b3411d8024999f093c1a94ccd869a0d3c127815d0f19332e2ef85e30b5a124c4584cc989aa25ba5b5cb6b03e5331e03c809e998709545804cbd82a2056c2ff41038c8e040a634cc69106532363f28c69836a1bfa629c31517592fde37487e08207040c14347938f422c1c3c94b89899a260a5a9c8b1160e20ea374c1b50dd122364778913069a069c4464b0995ea1c7a572c96911dd28ee1a6868f0d2224fc46f89e11245288e0da86cc8e372cdc38d8b06932f093c58447bf83461efa497c2e3063101f62d684590b821c6433b870f127e0a1c147807d04ea02742fb85f90c322c0424a8a3c911b023c51d47bf91de25a459946878b7209cc18582c30d0e1a0c31288e30d1e1c7c1438b6d069e03543238c8c825b04b45c44641800224bc406459798e223ea2c9c4d3075513b651185be845313241ca8384800308a415c80010b260aac27645938572165a145c8d10b4622c2114c593000208a414582bb09db1db42d487828517142c114417182e20172114c59315ca22344cb828b0c820e143df84ed0a1a2d4c0d48bf706ca0da4114842501b6103a320c641102930b62278461081a028c3ca4a4b85ca17221e9c78b07a61eba4d5c7790fc9265e2c985090a2a13b2446c9ab0a0e265a2c9c2ad0b251de62a883aa8b2722342c98779055e30b4444c27f14a91de60008c6918a5165e2838c2c8b2722346348889197a0abc00085930b2e1d9c3bf87870f022a1c143877911c6292c3bd4cb988661dea444ccb900020a0c1578cbd0f022a1c5fb87850a2a0e143ba83690ef60abc4444cbd855e00044b34cb98002314e1578c52949711645254c538efa169c3c14bf78b2e277251dc15518a522365fb888d127b28ec2d085a51045223649e85a5111928e651c85a50b46207265ac7890b4a1db2657c50b0a360e12650c52116f131e6483862698df057458a4c6d89aa25825fbc001055e2fdc634c507055e30b261fc5a3115d30b6000878497ef1e242d0878297eb158c6364bef8a9a171a5e2c46d13292ede0a9899e87770be443285650776131a1bbc4cf06ed2dfe2388b7e975312041d540fd81fa0eaa5d1c33905492e861b983aa971f11bc63c4b8786ee10224ddc4751375157623d855c96ff120c1d5437786ee0eaa594c4810abb15742e34a8d851a002246dc4cd0709045e25284771282172c262811701511ed61ba87b515191396299867311e22f0427245538aa6) (q (ReplayFast.packedGroup 6 0x1a3c08784d3100d0086051840d08e2120c582851f0ff61ccc2278c7106222b1c3e8834f16da055437e8a8d063216b418889f30b821274334400380260abc001802106220abc0098003004209c41eb83fb0196014c34786910cf2237c68a8ba5068a24640e38a7319f20e6c1ea84cd19d9014e59b82350f55008639b8813102e209c32287908007004c1eb83fb055e032c082802106220c2c18a83131a16204c41386f30fa6000c348869311be194c6414003902e204c39b87d30006333c47181630e2a328c6158bfa804300841eb80a3020a004c1fd82af0196027c13880530d1e1a4433c88df1a2a2e941a281c707360f56138828711da069c663439b90c616b40ed405384e2041456382350eba224c458805309260c645a985b91666290c1de834d18a61c940e381d902c619dc3408689051e18740288ba505820b0c03c86390cbe0e4e07a839b03e508d61a684b9069d014e37c8052813f209c40e85ad0b0a181438f402187ae028c082801307f60abc065840d18e2113c010831106160c541898d0b104e16b42e087190d3219dc5468003902e204c39b87d31882248c001809f051d00861eb80a3081a113c082801307f60abc010823507260c642dc80e30cda1c3c48c898b07aa133c461439398e22a3211ac27100a61a3c34880e311be16b449187ec80a72b1c1a6834f09721fb2010c44f0e6e205c4138cb70b5a189c28f870f0e3224fc34c8a3d0bbe2db41a7848f104a055420f86fd093a13c428a838480270abc00987b307ae00843e18053056a1ec2029c4930f660c4439687b90f7a27243c5815d166e28b434786910d2e19e449f88df0da62e944db85e3017602f42da85b7046a287c4768183002e17e450e86af08be0f6c25e402193920ad43c580210f61004e02983d7055e004c15a88010fe2124c18889c907261a3c4d08cc88027014c1eb80130806272418c8311164a1c94583879302ba28b445781cf092b141c4564403939209c418880cb0962100c0ae8b37145a2c943478691003a072c0e786d70e4a19e446f8ba511da246403c8087081a113c23784810ae21254249803b10b22d9431445718bc2178c25e85b50b6e0f4468c80bd0ae2217c266885c82870b340a182d2896309c41888ae90f1a33343f1815d0d1e124c4d08ce117121fa2009c05307ae0abc25889c90f2220742498d0b02ba1b2c34888df0616205c40987370206004c4f546cb999e27aa258c81d092628ec3e9888d06321c6c63c4053856a0f5c4e482af00a61fc418883930d1e043c6644393966e1e3a087c679134229141cf40e386222a72029c2af07ae043c4e48b7d0d960086188815d069e1a3c348867911be2e9447680af010e1094211840d081e111c2588053027e038c1c980208d9727243654b7d862229cc33d867911be1a3c6668b7d0ab2292c2868319166e1c344774b7d8f521d64430888f1869043e5be88210352269465d810e8ae312742b886fd07b6180a68cc5931159343e33c893f053a291451e4ce782ba339a146c28d12dd31e64e4879097a70ad43fa4b498cda286a1ebc3d7108a10cc41f8515109d291e1be841e9443170425dc70f0e3224fc34c84bb147921a643487c892af1a3c1a743d787ae1f2c4ab87c08b33166421285e1015e1c94340870a92af145432ec4330f750f5e1eb8a4712ae19741888b370d22237c347867914e624645a44957862205744f086ab02ba0c444f08a210a0e0ad44038493100214544ab4a218622288459b868f13422be2510cbd30d562f4c15a851514412f4e188815d04e22f4c67081d91459291e1eb82af148e206a0a1c1430201291e157881710261cdc52388270c8a3372523ccdd02ba026c58a8997063227ae3e9888d85ca343a1ebc88d07ae1e7c5238c11091e124c3d08c790f4e10cc4f54c79862217543d4850d0f49291e1eb888d148e304615a878e948f0c44138879f15d21e343cd87970e56346418c8c110f56100e17289790f510f5e446831108060f5c4528a47147a19744528311164a1c6457dc4b50c4d291e1888725164a197615a87fe87af100c4468afb09260f5c32e8963856a2002355c2b5101119761eb865d056a123c40384330d561fe232ec48f17ee116432e8c790cf519761888a47073d0f5e2498c111162304424a8491091e1974464843307ad1976188827115d21fb4539867d0e42258c18c85b90cba177a608c31118212bee446840315f60c445fb8459147a31e438f4bf7856a202a599c5b9023e24e42f04afb8d0e0c441388ae90fda224c3ae88631a32258c18c468786222c943928a3c8807223418884030d0e0c642dc8afb0e4a1784583889b114600ac283895711412bee13c83110d022bea343c4030d0e2232575c5cb02e617242398549168d1a1e15a87ff04e20c445748bf6880722342018687063209e41888aeb0cf21a3c59982b51a3a1f4468fc97910112bae5018d1e95230ad4403468788060b9c57544038806124c24a8491079e223418880cb04e22a4418c85b9164a1c942ef865d1a2a15bc2cf836307ea25d4343465d8b720c441388ae90cf619e446f86250d1e244c50f82c305822db4047819b0a4a1972548c31104e22ba424982e7152222bc4bc87e295230b9c188827115d2123c6918d251a4e175435587e912f2231a2eac1a904e2073c539867b0cfe237c36d86231436) (ReplayFast.packedGroup 6 0x1a4c25c8b570a870ab43e244b991c61c5431384650f4611544f383b506160c64189831516b230ac646445b9172116c25c87c4897716b43478691127e241c08c85df13ce1154231856b16c606c410d44b9812e12e447682ad103d12e62d6866d11c624fc34987150bbe0d3c1a689e70c4e08bc0af8153076a148422a8b5888b7116c3a7874d10b6220c04b8cf1052a1f944c886c111da0c640cb81a9103e22d4258c5550669116e3d18aff077b11944864335866a09ac49242958b5a19b4471893f0d261c542ef834f16da2d5c4f3862702a618641da852108aa1a6a06ac07f086a01f6001877f0f0e0354188831506261db415684590c4e1c6434c87270ee61ddc3b38bc900f9086e46f81190512115459e407d80fa069c14a407f800601fc3bd889d02c2228c10d83190b720c2c13983bd0d1e1a44341893f11be278c2ef82310a4a143442b8745113e244c47781a10362022c0d78aca843722740b0845b0f3e024425882e50fc2265c3e082ad10360c4410d44b188b61e7c0488161128a25e444f87e1035e265c14787c111c60ab4349881b0622245a22dc2e715d5033606688ec86eb093c0d18999069503d61f983f501e901fe001807f117203f63bf84370a2a21ba03fc435000601fc188876d06160c6407e82e505ce0dd43b440fd86221db4185831906061c9c3b98777059e03942588a6701fa1d94625815d08b6042431f863d11c61a4461a84b881fb2fd407e44b186221db43b484b106eb1d94625815d132e12e203fc07f00060dd417c82e50eca1dbc6258c6e86eb01fc00189790f0901fe001876906ea1d9425d82e70ede1efc3b387270ee61ddc156807f0ed912ee001876909621d941bacc4b06ea33c43b684b9855a1d9a258c785093b30c42e58c8b0b91117e490853d18f5000e001845f056a203222fc2af00060aec41487cf119e141c28a850d11960e1443c88c5192e2464057866d084a240468b88b2882f260450f441580662572201c6990cee0d4c0818cde880314f45f541298b5a0c4433c893f08021c2c20a8a3c811f16b41388a4906222844200866d0d1e1c3c50f88ed0252279c3138017011e11540d981830b3e1a041a2440184e21c021edc4010c4d04a6188834f19b2049c0948939174908d62ab823487af30a445c43d58b5a09c41cdc66d0e1e20c21c9c2af0ae9035622c80d486eb05744f040d58976189a001c2bb00050276210889a80ff16e404e893f136e16e413883110cf21a0c49f8ba5058603542f0807f088225d204ec66d0d1e23b45d7808f013905c61e883cf0bc50276336868f11da287c1a6809d033e094c12585fa8007000c0b88374846b15241d5417182e20fec00188490f8a0abc40f83110e9a216c4418235117616b46078687164a1c6439289e70c4e177c29083b508761abc2348bd7020508d600188490f8a0abc40f89d906221d3442d888314e622e433d867911be1a3c56387e519aa30d43d1417180060abc0b88375113a22ec2d688490f8a207c188885b11062c9460782710e321c9457489e70c4e177c29083b508aa17d4376854316f207ea0b8c003113a21241578171116a08d41bac2b5100508d63e2881f062209c457487e513b2073c2ea88b916661564525883282e3000c2fe40138c92003a001c2af07ae000c40887b7002621440b882b50fea09c411a840d089e133442581a90ce105c6001817117a50a364ea8a0282e3000c3db82af102221340e7801310a20f5c138828d108e05c411a840f06ca0e4c1ba423590a2028c11a84610f290dd64258851081a103c2278375107e0dfc585428d90a20abc4088271185a08d4207814906ca212c0d489dc846b021c5384149881a103c1ba8385083e10940a48c1882e3161449c8a728027000c5e9800318da000c1578811002608d413888470f6e21340e7828d010e25846308a1b192219b433c8171082e0a7a146c0030f6e0abc408884d039e0f5c009823504e2211c2078365051a212c1c9c1a909c61b6433c890102e20a7c20b86d4851b334420642358f6e20446368847109a073c539884f0cfe188c50a884282e3240438085d711ad004e1eb80030f6e0abc40882b50fea004c181831b105605c4043896109aa13440ca884d10960b5464885e5148d05c6206846f09022d7a009c0030f6e0abc15a87f51022004c043896109aa1344426884b021e2d22009c0030f6e0abc1eb82b50fea2044206846f09022c6c009882b0b72058c336891914a1058e33c893f152e1c2a009c2af056a1fd440881630cda09c449180130fae25e44274163855e2044087865b1099004e1728d1080070abc00187b30622004c3e6816319ce1e2a0b1c2af00061ecc18880130f9a0f5c1fd80cb020a058c3e185850e4a19dc34082b50e5a1ee43d88271050e2e941a288ed030602ec0b8416381461f342d682af0f66103422782b50f62038c010c70f0b81000e009800300420abc66e831117ee339c6084053902a10b440e40218006004c1578cdd062200845fb80530d1e24fc2c2896280a7004c00182af07ae3374188802117ee16b40828ac700a60c64521834d18a6095415a82790622200439987fb19ea124c30c8725166618dc32c86810d12071c2b782c1058602ec1c9409f856a1f42029c2b5051a1f42010c2af07ae004c0018cdd0622028c206848308e20ad4582880b0042))) (q (q (ReplayFast.packedGroup 6 0x47c33d867f0c4a1b6c30f8b350c460b0450c84e316d20d8c36a88d70462148c0ce801f159516661578cdc88ab0f3c25c80810aa602041e7876b17c21da43ba878106d211543b683ff0a0e1e0a2b6c2e1096317242e581730a9211b41d543ff849e069458789fe879f12e404081a7079e136c2668785055e2094463831104e229cc33d88df11da248c04d8b2f0fd61ea41edc47f16250f3e43a8785055e0a0c41288c1138e0d161b48416826b24643368679068a072c18881fb0bc2177c12a813515850ef6236879c852b066c3b241a78d561e12067c7d1019e292a0cdc47f1381049e3e88a4b05ca033e2b185510b9611b4582408f818622c2040c19b0a2a066c04080c3193502060cd8081011e1454590408f8102049c0cd8515019e1ecc283831109721ef43dc872d09661f241c2808f07e21f0c20f848f0b31033e15787668103066c28a81270336069c040843710ce215439f80cf126d03ce3878719127e1a6451e8b5716da126c2ff4081886e219c42a873f10e60204067c1a90d8219cc14a88f101e60ffc27140818e82215439f8867019e205467f8799012e21c4040829519e2264436087db0632065c25841a7824e069c0cd416382c619b210dc3cf0435069e0d3827f0a0e14341de877510ce215443982af181e20521dec4b9050616b41a383bd055e0b440d48369171a2c2426e84bb089e15b42478687147a204c1ed456d8842037426244bb8b5a12562e086070e290f6e1888d0b0e6e1f4c67f85b6877b2a1c3c0836909c61b844af86770e2a0f6c14741a7834e1dd443682af07e215b440a41a7834e10a443f881d10b2303c24a41a7855e12ea093c19b024e1ec428a85ad056a1d9c3dd82a90f660c441de85070a1a0e143e3865b034e1f0c2da8319083e109424780af147a24e42b741a787e2322413c81a6824f066c283819b0a2a049a03bc30306160c641718cb300ed18de3fc816588622002093c12702ca2c5c1c28c1c8bbb1a04057839e88c733ac3d34165824e0aa457740778e6a29a41718b0507c211f402684c30996129c43281f900ed049e0cd85070336118c22a8165100e1fdc39987fb0fe2049c2edc5150ff1049e20c85ad097212cc1a78b6d0852004c4968697024e334a0b2c19b0a2a115423185ad097212cc15a87830e4e1dcc3bb876d0bb6104c20c834d069e2db412a8013125a1a5c0b28127947a049c3928681073d004e38780130e31176e3ba84bb88521df2095c12b02c9118e188845519ba1db222ac2a9055e1daa222c15316a1066e022819a84371a1c40b419b919a066c3e541a78b6a0c620cdc759111e218446386a31012303c41282af0f0a025c040829519e22adc3608275034e12ec1a78b6d16ae2eda040c5ad097212cc189831501e6118c22a808104aa2c045fc86030ad61b3c0cd80970b5a1112040c0f308aa0c5418985ad0102086c0af8b010c061b3c2ed819b834e066c3238743133e0fd454945db812e16b425c84b3088b0a3c336893f15aa177210dc0f308aa0c5404b85ad097212cc1a989350d1e1a440d3893f11be177455b874308561b241f7408181e6118c2b585db010103ce04b85ad0b82046438c86910cee2d5c55b8b390d81020618a83130616025c67f85ad0436057c5fc861908aa0fcc31b85c10e1e1c64222867701e6020455b421b86a624d434881a704351a8e4638861111e1d6415a82a90f0a2094067c3110b5a12e425986a316da0d3c5ab81530c061b3c06786cb0e1e279c2e08463129a14842ef87230da7188c5ba46cb8cf22684485839e819f11542e0870f0cf2033c1cf46a38b5a1a3c3488679127e2684483839f0bbe170405c80b50ad6118c22a894a8d2f2db41a7812b19a51066188868f0d2619e448089a10ca60e7c36a8419001d0ef60ab83bc8d2b24244964689856a1e12334c47b0b8d196e4c6853d0e2a257c50c46598a7629fa0dec1bd1a1118fe3b782dd0ed118f60af86188c531a3c33c8683025a15ba0ffc1950439015e08d847300ae2d0c0ff82228973174c1a384b88c2b34843d4460585521db22fdc3190beb06d437b4575995a1e3a25cc4b90aea178a2f2c5171171178e21b886f0baf145445c45d58fca335445c45b790a61e422dac7050f15010e3d789790f95002e00580428aeb10d425c4571849e2aba25cc00309721e122aac4930ef912e63bf8433096f14543ba449d85ee12720c8c4d50f050356351876880ff08cc27a407d8ac62c6a035c00300d62124573877080d7000c03f807d0ef6227445280d50622206c451806b096a065c188881b06160c6418188a503ae33cc65281a30f3e227c3f082e30aaa133419a8023032101ae3bd889d114a0354188881b00d612d615687c080d722942d6887b10ae1d146798ca5008e19b4471893f0d261c544f3862717f6148425a85dc808f16b40b08bff051e1854580809516ae0954017868f0d221a544fd893f120e189c5ec845d1856148402385dd096e01aa22dc8e30e2a328a06ac5ad10f6215c3a2891718421a3c3488491127e237c48385df13ce189c29083b50d6a1abc5ff80d5033e06b422d860081ab03543578b63034206c40d9845b8e86022c5e840d58352068c5b1407d80fe01f406a88bb1172116c188830b103e0c6425c8543032e1d3c3a6885b110606a40d188b50fca155419a8d0089730c4440f86c111c6) (ReplayFast.packedGroup 6 0x15562fa876889d32ac4274877f000200a43bd85d30aaa11bc3c285150eea0e142168af70ef9155600080290aaa1dea274c00100521dec23b84e9000200a43bd84770aa9120e284887c83231dac2c284cd0e4e1dcc3bb81910efe19143b281d7000200a43bd8a870b3e120c23885928b3f26943c045858e4e1dcc3bb81910efe19143b2800100521dec2c2859f0eea234c241847119b5167e00080290ef606442c2877f070e0e142168ac50ef9161639387730eee1dfc32287650b5a075c0008781150e2e343b48585134a113c5104585861617ea0c8c967000200a43bd81910aab075c3c08a87134906fe2d68001007e1b8438c859f09be2c7c6048c3b0a762cf20c8c5ad0eee1dcc393844f08f217040fa8764801f0a0c32d800e8033321c501400f856a1dec15a80190efe003c3c382a90eda0c4415987670ba632d43bb87730e4e1e140c8850708321e0a0c8c49d166e1d9200cc2b5001e1e1c23b8bbd0b95003e15482b50eda0acc3b381910efe1a7c3c086a3099a1dfc2e98783039e003c3b481bf0c7e00640a48554801f0c443bb87730e4e2b1c3478693127e194c2c2800e8d470aa415a876d0622029c67387648d3f1dfc3b683111a26339c3b4869f0ec909b6392871f0d32241c5e48baf04d91a7e18b86f683230ad44b382b503221e1428a894e83230ad4159876705521db418887811a261da42e98cb50eee1dcc39386f705260a443c285150d3e10640c8469f86220d3c4fa814d04922e5454c837b121e102234bc2bb0f811a1e216877c8c770ed431d401d803e007427b465b8052169432d812b0ed5196e01485a5056a181231ec531032a136229bc5a50cf224fc29b8a168c63169456f4093829a024a30fc9d718e9181e21b879882570abc3f84069869e0d34034812a8beb17d43b245458002341a00cc5a50a89002e00c800a8b6f0ca461240e38002038a1ddc47f077516d62d289d28b2b16544bf45a78002335a2d1ca3f1279166638e88a48a8f0004592454586362cca005c061001504a62d181288a5700044aa405785f2015a25cc5ab1a2d0f4e1e283d2865316ac19444a180023202142c001050911f617c8bf488ab169c50a444980021c2a20ec0010e0d101e050896e87870f0c1bd43f585c233da1f9c15b06a5019600c8064879f156452540298052145c01483cf0a3621d21e7c43700520aec3c243758a52136214ac2bb05290db62998a18852b0acc3b54219923a1dd20b1c31102c623b20f7c73510ca129c250805d160a0fb423e84ca82a7054c31e41a784e22ada067c8ad085221ca040c42b115d00a625c80810052154c067404385ea25b2014c0290c6200a425c80810ece0abc3d987c7019e09fc28a87bb06d20ad43d8841714ba260c04f8319034e1e2c17c8042834f16e401482af0f6609c45d3809b015e244c336870107e226a2067c0290f95027e1728a4b079e15442e5846d164d00a604f8511013e02040d385150b7600a406783190b720c2c1398991118219b433981a90d06076c47889e30eb2223c110852319ae2da427183f307ea0db435a839d0c021bbc0f78544819f12e40408029034e025c141809f0a2a066c46089c70f521b040ab867311e22f6c2998a4b132e1faa014c0810972027c0d380cb0a2a0fec0678319061616e425c8509070e202446082190fd60bd41548759118e209413c81cf140619ec33f86db0c3e18243118b6907e21a7c36a88af033a2cec1be842509c60794299841f06ca00a42e684bf0839086625c88c7043226f43d4421982ae1c0c07ac2a91049033e0cd80f50b9617240b9846d052a033c0af8143015608620d3c09f0a22027c28a80810972027c284837506320c2c0d38273118206a44778785118e19b41578679140620921bac19b06ea230420387a90352026c147867311e21fac5ee8a4a880f1ea40d1809b051e19cc30481a3049e1e1446382af13fe20921bac19b01ea172c2e4817308da1de40af4295841a057e2b2852b028503d61708808813f12e40408295013e154c43a409f852a0204224809f10ea151c18c84550f3203d43ed82f9080d03d643881a90d8219b434185b9061609cc16082c30e7e219c04b837503da054c0af861d0c7203d466b44558102112404f829510e206a4360866d0d06151c18c85b9061609cc16082c30ce623c439f8867012e16ec0ab80e708aa25ac12682550c061bc40d4825b09c6148c5a54547852a12e4040809f10ea16ec0cd879902ae11542a382e50fb5115604f8449012e265a224c09f0972020422a84370ff215b418c830b0ada0c642da8449080e15b418c8599055220522ccc1570e0616622dac2f705ea1e643ed8157049e0d2c34786790552205413c8a030b33141c4394455852a21d2224c9bf0f310f3e23d8be886c70c0c6858c59059a172c2e48173089214ac57e4295886e027e25c8081079e027c2a98295055e141c1b1881510e221cc18883db94e61d7c48c436385060d8c45f82a1068a208a1b1c363062209c4539867b11be246450f88ed1246260c04d8b2f07b61e921b1c82103520da427186e10cee0a3c477809b0632066c3c84295897202041e7809f0aa61dd425c808107f61e04543836913020a3c4778c4b052a0c6204fc3cf08aa143404085071522166448e809f056a201204fc1cf06220da41ff809f0ab2292c18c85b904f2)) (q (ReplayFast.packedGroup 6 0x1dc5598077001e075c0b180cb068e106422b861108d20af413d84390f46029c4a7427b8b5a055c1e583110b4a2fac673834f0a7614d43a6885b110609ea234c27f08d20226044880888d316b40ab882510c2223c3ac83110b4a2fac1a7853b0a6a09ee34786910d2624fc68789070ca6177c13d827d18122de435a8b4f0c01119e283843c88af10f42838aaa887b10c4457441980ee0aa466443358ab60cd21d1c431001d022660b87a880ef003c2d68163019613c42d0838500ee184404488550e7e2054436831101720e7c33d86790cfa241c34787210b7e30ec0fbcb5716da196451e4089801e075c0f781f7011210c44008cfb0f420c5c36641f7886221620f7c43110fd02262188089033a06ac0ab85a1103a1d2418881e7039e2fac1a787190a7614d43478c090cf21abc14d827d0bf102260ab803501120316218881c81130c444fe88f9069d01de03b82a90ff101de007816300ee06740d5819709e20e142d68b8d0ba600d420c8425083e2fcc63880af018a0aa439987f70ff61f44404825f01121e3c23c840912de0dec09283a303ee07ba044c5ad0196041404482d18e320b442e0408982ae1a6430680891979106600782a902c901de27883850ba601dc5f98415873621bc217886c87e7124c610439b88720dae21888a880ef13c41c285a10b5a2e3415487f90fa2202401a8165084a107c057848f06d61e3c23c8077081228f41b28b0886d7032c0828157037e0b462278227815210320dfc5ad092a189c1b28719081e1834609416382c6000401488a5037e0004014821b8f82074628b88a2837f000401488a3001e06fc28388a0800b06a433884bb0c4e09d413b836b0e32001434c86490c9a2db40e841bf800200a4435889f03c2174c1a3806b0352228c01a85ad10ae21ec3a284b309e20e140708535043e113c21887fd037e086411341bf8352215c43d874519de06fc10d80650e4a02bc2ca422788d210ec1138bff05a219cc4788b1e844f21ec3a280010ba60d1c0358367029a111426584c5044e0fb4253896486cf283c6618ce085a300045ff87431525087e0d485ad0ce212ec313827504ee0dac38787190bee17e449f869918ba2d5c0a98bec843700d40d48157012206fc2ce8a308433167447b86710a6a10f423441e186ce14ec38b41918a7a2e120b1c1630a2e058c159880882c7174c0958163001e04ac01487ff0e8a21ec42b886b114a227c3e0827f0552206c18885071142079c2188725182a226a0b1c5a102b6141c403415b8552141c49e412b824e169407a8808824f00a4451412587860dec1e0821e820f09541f941038b5a000401f87190e4a279c2e08c090bbe0ed429086af0206238c3498ac716c501961898315007e115c233871918762d9c604894d0066056c50740138b72169a007c1910576004c5c1800f03221614009897d0002174c1a3800309e201941578511070a04ac28687cb0002209443a88af0622027e0e78a7306fe306a032c01300ca1434466406988ea133c44a4065801e06442c2801312fa019415787b301c6058c3e14065801e0644009897d055e1434000821b10c2153a022c75910c2223c2d680688027064404f801305761f1a009c09f001e06442c280130002174c1a38003008a230c0328127117d019600781910b0a004c04f80010ba60d1c001804511860abc4108271194e12cc53988c10cf6237c3128219063216e416182c1186e29cc33f86090cf6237c0e78271110e1f9c53a824f11fe07b414781e1024a041c032421989622394172854914ea27bc147808717c5027e0c882bb001e06442c28013008a027c43480010ba60d1c00182190a0e232423b82d8843306a461c88cc83eb093c12a8b6a825300b420a412788ee120a04fc045001e06442c280130002174c1a38003055e049c3e587cd0f6611dc04f88e50b96155c2ac8549164e0bec0518be2813f11dc04f898311ca139450f4127868e00042e98003035204a40d483db024d04d63af8a7282530c44093cc39104d01160c882bb001e064402281270d7222fa093c7c7068e13c415782d0808b003c0c885850026049c0228507055e1f244118755111604d2022c045118d049e00781910b0a004c2d682af024e1ecc13880e30f8604a41cd41278322000415781a90436049c607835f082d049e0d481910b0a00042e9834700060abc4d287371026000410d85ad089e11e42e081f50f2101a622784790b8207d43d44013900a0aec2e9834700d2000c009880b19920d1c2e9806900060abc3d887f1039e202413f812b1002049c3f9811f0cfe188c25c85da824f049c472824f0a662aea095c94101b7036c21240698b4a04aa009c2bb19921ec415787f10622169439987fb0fee1064404834d04aa2db413f84b30a2a086400984b906fe1b945378907092e126c03486271876119c4a640138ff61fdc39988010026109431380db12e116160c885850bea18fe00080290bf7143445145f5800200a4157881b113e1a5c188800100522464336867914e62be209ac5ad0622000448c85470cda1c643928679187604d4224459f8dd21e7a2c2c00f0cb61ffa0c8c00f032113a615683d5995e18420b1c12907a9038e2d6816301c6113c0104191832213a43b341638b5a0004206808702c513a628b878483231dac1a381d703221e1c15e896709d1) (ReplayFast.packedGroup 6 0x195415e8bf3087713f41c240698ba60d1c21d800100d600a40cd889f0f821e7c01a815700d202fc1e787e0887711143e883f51a3d0d8e18882a905c20d8a0a0c43b028211043ed82e512f221d2220c441087210c43f188a905ca2eea220c5d3066b1904014833482830c44660820d0ba610ec32080290606032c22087bb0ff221ac1278a750282081c3cc4445888a058424b44418876174c32080290862110224bc7b1100a00d40344141890a0b9c4d785cf059a05046588bab054911163d88805100600d4034819b02ae1e3a220c20d11361f0c4008aed049e081c4e187a088770c441548cc0876b279c31383b508763282145c45104f509de5638ae9147633c4348827504ee125c04a89070c02279c13dc5410a721ad20e1c30b0b5a19ec33c867d0c4a241c3478721058630ec4f38627141628f42208890837309e418585ad17d60d3c29d862882c726340d781b90e32092c0e186991699038e32d846681870c4c18a898d035e1c640e186990cee0d4c5ff844480d3069413d4005801e058c071816301862294002800f192a236c4fc80690b4d030e2e98029119a030c145416382c60014306800e8747176413980010b5a1a3c0ed83a28c1b165c20a436b86d621ba2fac68f0d2224fc46f89070bbe10142b58bd882c70014289816287df0fbc30d86c68bb3055c0488b14874709cc18580010b5a1a3c3488683127e237c48382c3147a244c4f3898b02621104045863a82c7058c1d18005099a143400783850f9621d402285a7087916de20c87ba8b4f27e42678b868b3b10c43f14163800a144c0b145958a1a1f2a0b1c3a3000a003c0b1850d099a1f2c43a88c7104a0c4421888af011212ee087849382ae255a0b1c1630009116e000806a8747001431f83a302c714340b144578d3219dc5ab8b01080b2ffc323808b15450e8e28682d086cf28e41a4c02910d60cd6218889a85a3228c10fc0290b4a20920b1c2a91011040e3ff86410051038e64c887680ef0244295406582ae02442024005800a21dc1d1862a800b01dc0b1845701c600144108065055a1f1a032c00f000a21c4440807702c6115c002888710ba1d44638806502061e9423c800912921024043837b19e21f9c0da831911822c540a68b9480cb003c443885d0ea231c42d6828301960c2c18c806514ea1d843d2803f05a1019635c831310e200d4443885d0ea231c41c28425083e124c057848f049e0d241b387e717fe1d8433a87a50c66024406b400588ae31c400780cb000a2b343084031862a0c4c4cf400582c601dc032816300ee115c01880050b5a000410f85e1091e107c53c8384843f06bc2d6800f0e4a1c7c34c8677120e0d3c418815704e61a5c18c4031800a003c18580310631070e4c682530e3217fc33b8bfe80631a7c3268031055a1ef2018c065035e1a5c2fa809102ae01940d78313062a13c41c285a7084a02bc0e186910c5e0d4c06b803111b9070e0d081b1035e1962032c9a5089e12ec31383650cc21c62002c5ad001e06a400280650386219c42a873f0d4621ba0e1c5d3000a01945f98385001e10e42ec4065801e06a42338595001e06a423385ad0002019426e879b161211e45e04065801e06a430681e10966119c1fd821f04320cd2002c1a918e216b400780010ba60c2c18a8313063216745f9838509e2001443388550e7e21bc5fe86450d22011c5ab845a800b001421c8882800b06a430680350606038c0e184390e9a019400241c38872070a2cec30b0632003c2ce81a90b5a00045c6860d0b6e13743ee87250ec219dc5e5879a8c1b0d7c30784ba8b6f00d40f081a9043e055c048828f0cea23d4319853501ae006c2a7421f8b5a2e340d486150a0e139439587a70c1e087a22bc45700ee003c30685b7073621b440a886f0622126a2dbc4b30d92219c42a886d102a0c442db46c9886234143e146ab8b5a1d2445486a397fa1a4448b460d88ae183434fc2ad0f7518361d1860c8d2f0ab439787af0ec21c3232dc1a1036206bc0ab8091069e1a4432cc8df120e0a244f38c3b181209dc0d9464d855a1ee2306c2ad0f8517d62fa8507055a1f222fac2ad0f95169e156872c893700041f94457801e115c53e4493941e07a4222865111be2ffa22bc0770b5a003c00081a908ae126c43388550e7e21b44378bfd092619143488c2116ae2db462985a6866b004c18c41c38b5a2e340eb82830e9e1f943d188b914d20b8c0da8cb30756070c19a45db86260c540d4800110fe21643a485a788b6011a22bc0770352003c0b184570b3a119c2ca459d81c214d429d873f10aa219c0d4800f0a9e165627287988a9f081c01f82550e3230245fc445782c601dc22b854e8b0b01144d2454f801e10c400781a90a9e119e0ab809113320d3a22bc00f08ce06a422b84310a9f1e84272c4791349115e0d48aab086221fc42c874900ca087a03bc00f0196115c03b880b05521844570838488af01dc43b8c9d001d102e1e1840a84f7093c507407780ee201413d800f01960aa4308827f118109ee4388ab5001d01de007807704f6115c065861104fe32bc3e5445780ee115a253c5d314721f143e187b30926308a22bc457001d126e1cd800e89072004217880288d30c44673445788ae1eec28b887488af10641598164883310c43e143cb9012145c3d8427b80ee0aa415687b080ef))))) (q (q (q (ReplayFast.packedGroup 6 0x40a023c0050a36011a189c42f103903ce00085ad0e1e24fc26e87190cee1f14454874d10b6115c0794047800a1444023427790360c442d2891718421a3c24785b5021e2282023c005008e2b8a0dcc401001d011e0dc8005008a011c1ab8045001e116c0dc83fb04ee12443de872d0f721f1c189891701c6058c1d1878b125e1eba189c7b90e5a1ef4007816106160c5418980c306321ebc171878b1892024417f87190362068434c86770c86267c5b8806312f5124600781610b5a0004248875110ba221c67c88bf0ada17d448b456d910e21743a8800f0616115c18c871905c6189c3f3844f17e2265a248c00f02c216b4000819103522b9418c82ff0b9a15b424845cd8fba0b8c3cd456d86260c542d6819103520bfc2b6854505c61cc45fe84570d221c645ab8ca28a8b06a4395845708cf269438c8a7685ff31240488a8a84ef16b400787c510b6220c45a82ff035203845c684670a761f943d1821905c6151418c4047801e09dc023854f885e1f0a023c00f04ee0584000854f0ea2217444388ab19f21914034849b06320b8c4c187e7008e16664b48cce8a9f003c0b085ad032206a45728319085e153a2b6c79705c61f622a9c6911791153e43f88590e921f8c32282e30f4109de2d6800f0f8a22a43a6885b110622d40d482ff04ee119c3f287a305c60c64139891b074619c433688e316ae2db459686830e2a0b0c4f38c3b087e14ec5ac42ff8352220c42d874d001e0c2c061845706321f9438c82e313ce30ec17f87a28373003c02281b91176184c200c42f116106e600281b902550d4620088008373116c00285090ba601141fd82a906a224f40dc4491922e3084348890715f51006217800e86a3003c002804508b6032c308829107061034227802102c212443e387b30622100467383508923174c2488ca7117e208448b8497821e1a3a248c5ad0a9e17046858bb30e3100862d687c5103e22dc188810f004106e600784a7092e05841f9854f0632342c0348c2119ce21fc42c881d092206e22a7c2df05ba13f21f9c5d3194e0fcc45544fd8b5a06443e984690f19125e00788a910b6220c45a881f01720c4468987e505ba0c6413c81c30add116e02285d3068e116c0228005001e174c56882a90a1224f424b80291149125e2d6821f113e22743e0881b03220c443f08ce705e61e7a10fc631005101160028511000a146c0028045043e000401482830a2a271c4518c391181110628a888e808b001428d8441043e001428a8497119a1f2c02288d281e710140794497800a003c28a821f050623344308759111e1f2c46089c70b5a125c18c830b04e60e8c48d867116ae2db4596866d11c6180c34187150586279c61d843f18ad125e4308759111e125c23381630c29125e4308759111e115c06187190c2a279c61d82fe8883087c00080291146145400242ff8a76153a10fc0050256001410f8509001e0acc15489bd05c20bd428a8319118e1f2c41287a90fd6055c381421f8126061c002821f05222e4210fc00f000a145410f831905fe23345aa8a0b0d22241c313844f05221032140c37109c606740f9828086a31e2c17987ae85ff087c1a3820d182e0bfa10fc0050a2a0b7c3d482dd001e001428a81570fd6001428a88cd1182100407a4187825600120a0c1410f1e0b8c3e8414185be0b743c6412b8a2a2022049c0050a2a04aa037c03506a101a618584fc800b003c065800509d20502002c1410b2e0012029c44100510016029800f000a2ab403487b1000200a432a87c080d3087c15487c10f66169401440538282003c06585d3068e01a4029806f0126141c15e838517e5024e0378053001e0d1c049843702b71ffc000849680df01a40a0800f0196141c154843a80a70014034814104fe27e40378441005219540078053000a024c01a815b063216e444f87ff0e8a21ec0d4891b04e6096c009866d0ce61a0c30488f113c60b0c0f284e30a46020c22181871735110600085a11991056e01a85bb0336056c0008029113e1e7c0ab83510fc20b942cc415b886e1ffa049c7f910d60004014406f800a01a4283800f0ba6056c10f82a900522f84435856d1142206c3f080350632093c5064069801e01bc0a08005001e01a418c84410caa12cc58e809288830aa4168821f9282311c23b840905220f042e640698196174c1a3821f088201a443a421f83360b841548bbb0b9605cc2e4821f08da2d1c2a8815e828300140078141082a154c52981268b4f22bc45c8af101e905060028141001d13f660f8b06892f174c03587fe888b06a458c891a812716ec06587ff113e17640d487df01262b921b3c8091172271c0b08ae486c710c43d04351849e0d445574127987e049a1a4c46f1609050622285d3028219041a441418ba60aa41b34053800a003c1858311063205041b182b30b2e174c3208029092e0ab427e8053103d13f623b899510490d8e007800506160c640a0859706c510ee1c2861086c7003c002830b063205041b185d30c8210ec5298414887700a42e983470f821ffc035819b04de1e7c3f08157066b02444cb41418196050419a82ad0876184224bc2ad10350cd60a08311066a0ab440a433582820cd4222c65508290cd62e982b30669050606585d3068e05041b184450ff20004014844110d511160a0836300d2174c1a380cb0883) (q (ReplayFast.packedGroup 6 0xb044fe81eb032e143410e836d11550a6618c8a230fc6093c08a850d11550a0614c82810a2e145421487ba853310d413b828185661f2a13bc51700d222243e2426d939a129452a833d067617a401384ff091909862e485c708fe0bea120c1a30a85087e0658435086e0af428d8caf10da295443742198aae0eaa100c3e9099507764198305103d07662ab84870b8d06860d082a4838717ac2e58a8f037f05cc0dcc5c90a4e0eaa0d8c52f047e160a0d0c241064d066654a83ab0323155c3344189833207240c44149886e05220c3c187119d05260a48005131d061e00283fb0a2a23ca0a4c14902e310d42f141638a1a22d208cc1190d2105261818149060610ac4e683fb02b714543fe4149939a0202093c8250a2e1eca08acb8b034a3214370410f8bda17ac2548a4c82070d8c3cc40fb859e17b4079c44b12a1038e0c68a4081c310c435940c3855220a2044c5170f5101ae28b88ce80d3145c3e140638a2a25ca029c4dd0b5a224a023c4d7075501162fc8743033e0a1a018c1a5075900860548be28027075c1e5400f9752172a002c0050a36001428a87cb00a631c447d800f000a014c28a8013019618441c1837d008e209403588c68027014c002835700a6165c0078021000a004c02985150062011406582a9066a31c4031848504c2173c0048529036a1592031c06309b206540548be30285018e1d485310285014e0028515001e008445c842f115d011e02283031a1618f4166403180420d1c01882a900a6056a018c0050a2a0b42010c013008a001428a8bbb05a20aa402988a28027049c002804706ae003c0108005008e01a40448045006209842cb80130f7a1cb43dc87c50f621f1c031891702c60e8c3b187ae80c71ee439687bd001e0c0c18580c306321ebc5338cb3164d004e002826118e20fec2d68045001e018c00989170d1e1a44341893f11be1b6c48381710c4e113c20684090012021c1b280e10ea2217440288bf080a00045ec856b0bbd0386313845108ba05c42d68005070e003c0c88c3b19ca1ccc3fb88070fa21abc1ce8c5d036a1a8432f84e3063206ac1404013820a0fec2d6885b1106200c45a81a901c22e3429d87e5134a08642278471002612541d5831906ca080408a82d280c700141308c71008a0c0c1858319196600fe1d584d7001100c6007802100d22bfc079803f0f7a1cb43dc87c50f621f1c3c580e31892118404882ff02321c640d081b10d2219dc321803116e2018c08640f3801e01a40658021008e174c04480a90291024e06580a8807f003c0348aff068e032c010804701120af42d680fb007e1e3c3d187970f361cac38685450df500fe0448045001e174c01f8ce706060c2c18c809306fa03ca07dc8b519f22012079c03f18921184387871912021a645b880f319da201a079c5a109ee07140ec81dd054a02bc0df403f8e9a216c4418803007e06a4233409387b2107a044c00f068e056c014800115a10086023800f01960aa430886a7004101ae5378ab9091e1bac2ee842280430014023800f019601a4154861107060114010806b0f8a1ecc234878a8043001402380690552003c06580890c220e0c02280a704c210342278471004205844868303062203ec685406b801e2bfc04987910f4e0c4403540938ba6024c45a8ca7117e208424b8b368127003c57f8093069e339c347881f021e22da049c00f06060c44685881f0c3e13f2044c00f000a011c03482a9043e1f0413b889c80d3001400780cb00d202243da8005011214540348102811301a40028187000200a40154069800a142400780050a2a011c034828305521f2c463882501120c4425d406b821e255a034c2830125011e0238069037222ea034c0050a22011c00780690a9e1f12034c069008e01ac00781c301e622d40fbc42f115503ce00781a903ee03cc24d887f10b21aaa079c1a901e6003a0fbc00f03ee10bc0d480f381e6183c31341f7835216b443f88590e9222a43228bfd0aa6176a0e1c483001d011e023812795c60012023c0050a220014023851500d2040e0c387cb1182271c2c24069800a14240028069055214440078103080222ea081c5d31472003c253810307e622d2081c5d31472003c0818311024e02e4217874d10b622dc1cf867b0cf219f4483868f0e4230ec0fb89e6824f0c440028387001e21fc42c8749115222b413681611842245c6658beb0d1e15ac29d890106c22ae2081c00f0626207a034c069099a01a427882a9008e21a40028515119a13c400780050a2a0a0c4578861104a230404483110172055c1a78beb0d1e1a4429d85350cf214dc483829918123432034c0050552145402383fb0a2223343e585d3147212cc00780690632342c4578861111e209446082790386285a034c5ad115e231c41288c1171a073c18880b90fd60a6468d867909261ea2023c0050a2a049a022c0050a3600142888005008e01a40228515062a003c081833586ce0c62081c00f02c2202419a87ca80d300140348047001e032c2e982e106320c2c2dc83150552245c3478679127e18441c1893d0bc2123c21180af0ade1f52034c0050a36040c0028315008e14543e5800f02c20cd418c8069115d0cd617282e70fd60cd43d4410382060d4418ac0450bae0012081c005008e011400782e1063214542d3406b8ba60d1c320806b0ba6) (ReplayFast.packedGroup 6 0x1b320d3c2ad0322146c15986368323032c1ea40d38366069c04088a50f82215c3a2887b00260834065881b0322312c3cf82570632034c182807a84af020437441a7834e06ce04084b4834f004c04087c1114a064440d81a7113602e42508319036602040ab859e83670204476866d0cf2226c05c83c9061e0c3447186930cea18cc3a2887b041a0d4c06b806711b9069e04087c10322206c47688e30e2a1a4c42b874510f6032c0d3816116e20d3c181825700be228c2f685eb095a15e44b241a785060d1c0d3889c8323020415987fe830b12ac226893b032101ee13985b3069e1a3c348868311be241c16082c3122623bc4c585bf030a148c03d843f012a06ca1b3c09111d906361828a3512122cda009c18d0f96063400987c304131454185418d855a0822009c18d04120ab400987cd0f960d0e15685150a0e14341c2887d084a120423782a315122c9a009c01304120ab43c582a90f6202443e587af0a1a1f1c4c1853d1346137a194c98b122a244a188c075030106661708bbb0b96070c237833d03310c2e21887ba8413082406587cb0a2a1eec1028418858f141c21d428990da144445541d18102074213bc0af0a55082606585170a3632bc43a8611087906f621c87da8027004c0de859505521ec44c182090f8a1f2c136c5150c69082615487b10b2a1f1c04084e50f8106f61568012833f1abc2d88bd8808b1d0c022412782c20822009c0810026049c1a380cb031a12140cf81bd0579086e33c83c8837b121428d887c833f13bc2e3418d8102086a093c711090a0acc3e040cd835e287a009c013024d0116144808b0089004e0de8013031a03340cf87cc841302e411f419f8a2e2332066c161033e0d3c348868f0cf2237c1e580cd0891070628a8414833f067c28b81c0833f1ef43dc872d033e1ec20e0c80910c2223c3ac819f8412067a0c6c18d037b0a043d7418d831a0acc3e6418d810206340b0834f0d22241c10d81bd063216cc0e085bf0a7a293c129c5170f8d0706053840d081e11c41bb41bd814e0acc0de87c70a7a25c42e241bd837a0e9a0c6c303060a0c6415982df0f820b34495818d037a07020cfc16116e21a4446f8907143e23b4615819f035a022c2fc860117b216c413d88e708ba250a104c30f061a094c12b8915143e067c50f81ad133d004e00987cb0a2a1eec218827680270acc009826d04e20824140c5170fd509b628b88248413145c28988cd1182293c104423f869e23f4224422981720e7a10fc33b059a08fc2f841d98b16130a0dfcb4315e615243f54199895e06fc2f441918956108a0c3c4310fb502060408005030d056e4e88310829301744d888d8810305240408ad68293145440c8081886e10ac040850910da129464f4081885610dc0cc88af01020aa4215843703322954252837d139a17a419c85690632202446380011622264208cc119069d02062158437068e032c0cc81d9057a22bc0c8808102ae10ac21b8199115e05241fd8ad904da056a0ecc51b195e295a0ccc27f0a2a295a0c8c4a514aa27342f48385048a2c0c1ca85c909920b841144171939a12942f48245185e05c4114834307ce051c2134171832212945bb89cd075611b422682c70b95056e18c85b30d2a0d3a040c08102e1040e17383390385020604087a90a2a181a040c15b0206087c040821f085611fc2e3854903b21d2c1d58199139e128c0bc8904843f11fc2e389bf08262734252833f0bd2149c10f82810eb60eea140c47f0b8e0a040038c42843f11fc2e384a50bd2149c4e6833f132a0cd20d3c30b0343009c52a418b8aba0682081c1030506056c0a483470196087c3c887a9034e0ca433988f105a21e640c58ac886af0eac2b98b7718c617aa10fc3470292056c081835718aa040c1a382830826087a1b0c0af09410d5e23f819b06ae0c9c4128329115d0c9e23f85c7033607642a48327075605ac2518a95068615e42f44357939a1294552813d0bd209141a1435184e209cc407432788fe171c0ec85490756128c49985e88207040c56781030f1e056c1938808866b13342c1432788fe171c39a81d90a922c1425185e9050315e42c48865098d040e081828115910bde59f89ef0a922302140c15b05ee1c442e4817308e6098e29483aa845304f41a141a18a9a0eaa081c15b137a1ea44de827f14aa040a0c5c7a1094a2ddc0c587a5143214cc2e3847b0779062e2ae8bc50f39056e1fd80cb02b6098c0c5415b82b606820f5c42b0ff9056e284815b163906860f5828102b6202406582290d22237c4c88319067227342f5852d055a160c0d0823f18bd08a60ad8149069e053404084a5045229520adc42b07f609fc52a815a862b05e4188c9cf021d0a060f58281068e032c28582bc8617309c15e4281868e032c14082d18a360af2140c819070a295458b41eb855207ac56d882702920acc140883b04f22b743e68827094a29541be829918ca2322140c08f07f609b456e408f811e145464941eb855210ac0f541038a2a040a0f5c1eb0f422b2452a827f0f5107ae0f5817084c7145440c41eb850207ac457828107f609b413183188533280c5cc8ab884c7295435384a5104a31940eb851d118e0e5413189f283d7052413f851514aa141c436881d115a00d40e782990b6609e45068a030492093c33d867f0fc6189436d860905e6))) (q (q (ReplayFast.packedGroup 6 0x3944e188c902161f2401c82af1046143413888bf05420a1c47a853d19d500e600288cb01ca042c3e4803f100e270c464888b10be1d543c180390fd22dcc34888df120e248c202859b0365042e0eb82bb030503960908433114101ee46e84050bfd00fe158884d007e2284040821a807f0ac44268005119601ec100819911921d5c01f88fb00f60ac4426800511961d5c31e80e502161e9c23088b7081a002414884d702860b344fb84a3067607642c1410b80f61d5c2b083a681cb01ec31e80e5116e305c206840907ba0a441bd83a10285039645f818f0a7a0ac4426807b0c7a171438c87150d32190c4af828b06060b3416a82df01ca1e9c554815d021608ec043820f11310a2e158884d122e086a0c7c7e900f60ad43c182b1109a0a2c0c7815708c50a2e03d863d05ba0b3418182b505661f2410088ad0552208c34786910cf2241c4ea8c44831f01ec16e82b1109a18f416683030696231c1248515081a10241498124807f1d5c0c7803f116d063e464844f170222fc03d82b1109a080445687570012063c1d387a702ba0a2c052842f0f050a2e158884d000a232c03d8a2b056a1fa40c1853d049e250a10dc2b50f05080615a82a9040101ee15a82b1109a001446582a90f06086c45b807b04c7231c28a8aaa80f7081403d421b8552208c158884d0f0600144658183106e0c1413c89170d1e19e462288ad0403081446341d195120eaa0e6c757124d048628a8872822716b451e83b50bbd02a608980a8807f11d4235803e80970b8c02581208393001403288ca830701943c141538b820a2c2df414793a226c408740038002107c4fc84ab000504de0578425113503be1bf829881bf2e2c29e86de818f19fc31184548147074400b831b0ade047c4f185df00f2060c569407780ee145428885090a36028c15c80c701be11e40bd8b931376080426583ab026e1d6c0774137860623ac00387350ea61ce439781c90ded031e4bb80c7028e273206fc0770a2a146c05182b90151028e2848511057a028c06f8b93137620944278137160a135c4b741378f9604dc181830512b60c6407985eb03620b52077c5ed0afa12fc55340d981b22e7a03bc51500ee2a545dc8ba1081d01de288807701de142440483030f9604de460882507b6231a03bc3030a36142428882b9129201dc52a8391081d01de4048825026e054c0e487c300ee1e2a0e4c3db123222b410d866c82a722ac03b87a4826f1d9c3c183db0f0101de05c8076816f11dc05b840c81df0aec16840b7816e11dc472840906e6098a023c40906e6011a05bc47711a60ea41d0851511ca172c299856505ea0b944a380b709462e4c51380a902da03fa05bc8c5101a20f41c3825b110902ce29f82150766138200ec24f075a020411f867311e21824336890111c606bc13980010442138c00e819109322d3c0f183b106be00bc0e681c90be60dc434e86850d42195c333849f09e60f34060861702a602cc05b830901de04da1d6c035088909fe67e84ec815b213c05687f5056a0aa413f40ad875a0abc0568770877715dc63343ad875a1edc42788110a1a141c28a884b109a20fc0d489190cda19cc480860911e2301a056c0ad109e143428a883f086e253c42243ad8a2e213a1d1c455146e079203ec55100f90e0e2528b7686db0dfc1a4c1cf04e200046478286829326c40a485ed028a0b3a1a1c0010dc62f6a056c84f10862d741a480ad10920abc1a1434986921fd41b68847056a10c43b8436d86921fd415a8387058e213a1a4c087109e145c408884f06921eda056c087109e1cf442580ad056a0aec3fa87b7055e20441a4c31f0a0e213218fca1b0ce623c430481a9192227f41c484e2815b02b418f8349108902b6056831f8e7a212c18f82a9055a1fd43db81a9134a11e4054431f909e09fe13f8611063e211a1a4c2b5086e1dc21a1c4390ee10c7e3b8851517990c762d785350b790c4616681b10bd504c618f82c30262178212bc9f7178e2a52125c3a70ec908fe139892080970b8c4f281f9009508ee0ae835284631d1c11d8ba28413001445380810f11074618e82c10462177a0e0c3a1075215920d9cc2b17b106b6182866a834f30ec61587e6832306a40f4413b87a2146424f412787560efc20740d3832a03cc16a4045808a06b45ff4093861a092c1a6407b894a108c6388a5500f627342f488e9028e091402e4089894a108c55284c302760c4203dc4a5139a17a419d852d0a06160a032c065002601ec04087c101961f2c2ac85c711ca1a942408b270ae62ddc2f5814b095e0d0c1024065855a01ec00981d1128e022406583d5068e340c15980930bca0c64217881d00ca1e82049c8e505a2157c32a408983a2022418c82ad128e0acc3c780cb07aa1fc44008279060a024a044c2e50566292c0b985cb0aa20d22032c30500c901ee03d80890f8608243e54093942e19e4249408980f61f2c03d85150a0e1eec1c2868c80f70ab40d38013041a064404983190112034c4128305024e01ec0b088b8824f22ec09388b081a702240c881c08113069c04983190322034c28b8825036608fc0488088847f30140d9407b860a08fc00d80b910fe216403d41b38942038605c88ae8127069c0698093068e0a0c06582d10a26253a049c0e1034e0a0c04940e18026069c0c881b505060d1c06582d101c2) (ReplayFast.packedGroup 6 0x1f9412781a3117217f408788b518fa2482072c2af103e0aec3e282b9109203940ee88b90bfa043c1ed88b481cb0834072848108de26ac52540c183ae0adc15d884f0f0a001403288ce80cf0a0c26d89c70f96223c3ac8067086e02d2033c7cb0506136c4e3888f0eb2019c4c3831f0cda19cc33c860911e22da401b40678f96246433680c10ce500de0e7827100020a7c539813313fe139c1168067006d03063e5867914e624045ba8237039e09c4000829f02660a0c26d89c7111e1d64430860911e227fc2738bdb09c60ff4033852107621c045f2813a816b073c1388001012e0a144c38c9114ca02e405a866d0ce6030448086090d5208ac273802f0c05012e0fe81b50285001e003804a8293001c0a44167800e059a12ec0070ec1086e003821a8473001c4c441a1800e0972067c007047102de00389ce80ef001c4d84063800e097a02ec007065500f600388fa804f001c02e402390221e4401e882480130024003c00700c6001c03b86ff004e008c21684250d9901de003807703ae033a03bc077052e009c00380b70572068430886cc8343001c05b89730a2a1acc15c84310ded02de00386bb016e018e03186b2816f001c4b9800712c2001435e81a10d9a143408780b70d8505c62788170836313c40d8402d877600b2130c593005908c6278823084af13c4188423389e20dd210dc9f10059083e27885a2840329ec01641d383a600b20fdc993005907d6280802c83b315fc01641cd8af600b20e4c4d5005906ce278851c833713fc01641998a1200b2012c4f10049063e2788582831715dc016418389f600b20bac4f109b1056e269802c828f13c41c2410f8a0e00b2080c3c1078a1022067c2b712c2001435e82bb00ca1bda05bc077086212e439486eb056a19dc48c8734811300d44fe407780ee31c43a580070dee1d6c28a84310e8101de1578738807f30f43c2402d805a213415c8088805b1adc26d80b7119200b441b85b3007e201c139808911161d5419b87c912360a8413f866d11c614d433c86830d260abc5bd8a4310460c140fd841d0582071c0fa402d819e022415d88c7005a22dc044807702ea00fc40380b711921d5c3e48b81117e0a846758039089e051a01cc53d0071033e00288ca80ef00fc0678347016e01dc1808757000a232c19e89b1118e00b445b808902fa1d5c12f83ed02b6274453685e709462a141d540cf868e02dc01f80770602201c044802d116e1d5c46381011046001415d850d11961f2445f82a1021e2a542f5891902fa09ac2b9867313a20eac47883c708ea0fac06788a082030abc044407780ee1fa4080800501f6232a080c03f100e1d5c181800511960ce44d8882304e20404227803f100e02dc4648ae908be1f2445f850f118d040601688b7011205f44e888c680ef01dc0e683a1000a232c19e8a630202272a0adc17d13d901de044802d116e00fc00288cb02b60abc15d80770306147466d846b18e5060e01688b70eae060c1d5857316ee17ac25489b104be0fb4535418388d627dc25181d882b702243d3803f100e228446382bb0a1a1f241508bc30ce623c4044850d007e0aec3e482a1117e1454067c90310e502de067802d116e11dc00288cb016e239443e802d116e14340ad40cf807e201c0678089005a22dc450800511960abc0cd882307ba1e9c1c28873013610a445689cd094a1084181827682e30ea412b40cf819e08341a38089005a22dc01f8005055e232c15d83dd04c205c4258832705f505c628e802d116e056e2a682570315033e4638005119600b445b87e9068e02242ac88e511420abc28a8171019d022604487c90f06072415b884c8113231c0448783055614541638aaa81131e0c01688b7109a020400288a11196022423a846b0756231c28a838315550226463884d000a232c01688b70eae075c01f82bd02b60c5401688b70f06213400288cb0112098a0adc84d005a22dc00281d7007e0af4465875702b6231a090c2ef18fd0466259841482170c241838c01131500b601688c6820f0b6c2e540e585ca172a016c121005a213421c82b90f0500e651288f5124500b6016850d117d00b600288cb02161f2428a887300721e9c0ae803f100e222c42f81a908721e0c1578823143e19cc47186090d2600b404680e50fd2093c0c881e306960c3c09440e5807e201c00288cb01ca228408587c9035200e43d3851510e610e43c182af1046287c4718693166e00fc40381a9143e238c38a86931116217c3aa830f061a0c1441b8d03119230ec60481e1020e2532016c03f100e12cc00288cb01ca228408587c9035200e43d3815d0a2a21cc21c8783055e208c50f88e30e2a1a4c1c2888b10be1d5401687e9030623242308119187630240f08107175e0c344a6402d8352287c47186930ce623c433286090cea182c0ae824f016612640c881e3069600cc0168233061e25744a6845301d604220c1c03f100e060c681842506c220da0c1c8cb0ab2171c352848106ad03962198120807300fc07288a1007220dc403850d066e145445f87c910e606a459588ee81cb060c07289c91191060e28a887308721e0a072c039106e16cc01f8807000a232c08587c90a2a21cc13981051116217c15788230a1a0c1445f82a10a8e246c0f088f50e3219b44c586790d061144096844880730014465803f100e)) (q (ReplayFast.packedGroup 6 0x223c02987fb0552145415a88670eee0b1c0f740ff83ba0b42052c293060200242068075089a02940538291027203fc0c0802704062a021b7c1fb03ba0b52130c40903ba0a4c1304075860201d416a436b83420d8615083aa86af085c2f443378286172a00cc5a9003100e60d18038826316e4098420f8b52083a195c1430fbd0c9e259848a862b12cc24441d589660752188c4b3095d004e2648012860f131c0094301898a004a16ac4c300250b46265801282fb05f4009417f82fe004a0b5c16b002505b60b6801282df05bc00942a188da004a149c46b00250a2e1f18012850b0fb4009427787d2004a131c4c10025097e25f8012848312a4009422b8946004a10bc4a5002507ee1f0801283bb11d400941a188f6004a0bdc3df002505e623c801282e305e4009416388fe004a0a1c4770025045e0bd801280a7014c087888e80a7014c0a1805307a20f3400082af102e073c27c86eb0cee2464443850d111d03f648c8b0d16e9014e02980130eee110421c886680a71ddc07e85bb07a20f3400081170556205c1388163056e1ef40e784f90dce1c8402941638556205c1e883cd112e0adc3de81cf16b613e418186eb0d020a7c05c89cd10fd045e3bb82831082001444b826f057a045c43f84410862219a08bc9770546273207ec283112611040a3886701fa1ddc21c84370862004c43d887f022e225c30880050556210207ec0fd02870aec3de40fd82c61104433889301fa21ec214887f0572050a07ec3cd00020f441578817039e13e43758677057221040028897123203f444341638882219c0a383d1079a0004009842d10fe0abc21282bb102e02bc3de8271039e13e45cc829e8287051c1e883cd0002210404087770d8a000c40b8271039e2d6c27c83050dd60c6433b89230fba06fc52540fd88ee14345948bef02e20eaa07dc7eb0a2a1f6a037c1730b9615445c7401393b217f4009806f0bae253a037c06f010e175c0a3886f116a17943e2801303520c7c147881f0cea19cc31988f109c60d94157877f01f600d4218884911522fcc2048425015e0a8c06b8bb916fe2bfa009c013117100a648c86730c1219b433c81a901fa00a420b40fd83520d12009c1a10f4603f40098c690286200c15c88490bca1f1415f89d9055e207c0ee83db02c503f607e889c834301bc44e80fd055e207c1d285e50f8a143445a81a90ce623c4304866d0cf2138c2f287c50352032c441874d06d20dbc43780370331028e13985b30002262c19486710e1e19e4341893f0145057e19c8256829f107c2f781470315004e009806f8286200a009c01300de097a009c06f0fca22e43bf881f0482004c28688b50a2e14543e2886f0072183c627406f8fca22e4009806f0f8a296433988f10a1a2e2c45a406f85761dfc0a7815f00de07ea0afc7c50346296433986090f8a1dfc288886f006a27f45c1414f916a09c400989210ce623c428b8b8b0f89001e0d08239042e03e400341438286053a0a8c3f1105a12e20a1c9d90196175c0a382a90c220daa04dc9b30ca101be002826f1179004e2fe80131006053c0a188491176004c401815117c21f9445a8081113a01bc04d4151916a22ec009880304c61f940a8815f00df0b84154831902862124002801310060ad43bf88bb135a2bfc45e826f0f8a207c0ee870300de08aa0afc14310920014009880302a20ad43bf88bb135a2bfc45e826f0f8a098c3f288b50b9605cc2e48ba908de149c0af85eb06320c0c154806f103e21bc381819884df075c03241518286212400981511005098e0a188491176004c401820d05ea172c0b985c9135611bc0a8c89d0102053e15a877e8287004c158880281cb062c2f4409b828622ea018c30902a20d3a014c36f006d004e009889d11760394040877f00521f942ea87a301360aec3e28031116a09bc5c18319122619b433c82af103e07745394031810206a45e1866d0ce619e430488f100620664481886e806306a43bf874d11062da42718369006e097a014c013113a0394040877f117617f445a802905761f12014c1af000200a445e8031019a053c40f403181021dfc33982af0c12207c01889d884bf0abc40f414f978623bc3d1810306310396009889d01ca212415c877f086e21bc45a874d1106146c3e281a90b1e02d40cc40e59092227407285111031039615c877e802722ec00980e51752053c4ca88b8829f22d40a787c5000a07ee15b8848829f001442480e51752041c18c8273029d0396072800510920664155881f099e22d40fd851b0f8907ee002884907b60c6c1eb82db063103964378005109204843f289b90f460ae43bf815b000a039207dc31f0a0903960488849056e1f140d18581006a19cc30489fd0b1d004e45d88bd01ca1dfc07d83190026175c007884903f60192007c2ef0242003a0fdc9470f46024457f886f006a09cc51888b9073602bc3564013917a22ec07280fb06321dfc3f281fb1092004c12f81990a22007445a425f849e21bc1d68b608457066443741fb82860d5413985fd116a248433689010556207c0fd82b70f8907ee2f5856916ea07ec45c41438b960f5c5d440fb917a270c0a1832d05b603ea0a1c849117a03943bf806513861e8c04888b91a06175c28687e510de22d41278581006a19cc304819081cb0ae415d82af10921f1440f827101ca) (ReplayFast.packedGroup 6 0x1fd406e880b02821fcc2d98279060a06b400c80ef0cf620043128907029e085c16184330706110c041c08307f105060e7880b022a03ec3fb87330bd617b42b4858b0af215cc5ba8167028215d20b3c06102da08ac40082d1160a10a40ee87fe82831b9448386eb0d32118459b8bc9175e171461d8c09061a0f7206ec80d0a2e1ec40958805021e17ac2b485870ae62dd42e485c70dd62a3c3408b05035a120418c87ff07ea0da41ff4049900a0124405811d101a202406582950f620ae43fa83030fe204ac1c3810f0282069407d86bf079e156468e87f311d2171c3c781ad01ba19fc33c815d0c461a3c1a58b75049215a40ea8590828304ac18182b90fea032c14a87b1021e0504400816713fa27fc12780fb079e1fcc13c838d0531059e1c381470c9e19e454d839e8283073c077827906320f3c07d824f034a02ca08ec00502390126024811d85721fd2024c3030fe220140958387000a2034404810f0a2e051c3d881cf0092045407d80dd023a0a1403b87f304f203bc09c8800823b0b5402f82410bce08ac582855b02fd037608e80dc822b093c08a411d8b16089206ec05f01ba090422385e700c62a1458240dd870e051c181801301ba05f4210807710021fcc13c80ee80bf152c0c94049800a2034181805f0a6614f407d8167089e27cc18c807704d607bc59b834f0f1e05040a681b500920b24203811c82cf017c29e80fb000a203418181ab13e60c6419d807702ce1e3c117cb3703df1a3c3488679120e0a320b3c1b505c6059c0248407024506ae22c846103561ffa02fc005101a1fdc39987090ffe017c227846103572e743c7405f860627cc2e283190e1e1c6438a80770cf2240434c895f00be280c5ba8baf069a137c59d827d045e07bc0d585f687c3292c07d42ef88c205744a1412b82561fe211bc2ef01f505c6170833680ff08dc03f40178ae6005c5bb416b82d605c2188c7bb044221c2078c0f111450a760bc82d0828b05141884281861e0a7200bc5eb02960c42006c00d002e07920dec0b90779038e2f580e3059903ee3f580fb050214540de429b839e0ef20dfc46f037d061e2048b97076e0b4207dc7eb030e043c28a81470fc603ec14080cb055618420c3c7eb050214540c340fb85021f5c00287ef0fd603ec0878515028e04e42ce42818ed21fac087850d07c21f9c15787d305021ebc00287ef056a0a6c3e843e388de10221f0c2b90fad0f7e59887aa87bb14ec1b943d9888e0c421ebc8d310e90f560bc8b9c82db05f40b6802685ef0bdc06681be800f1ea43f580071071092e125877a87a300cc12a8190879b23441c384db076509fe13f853511be1b6c483828709c62f9c02943cb8a7a0f2a1c7c38f15e901be03785c8879706bc13f43bd800228a21ddc43111650ed61828279145d0dc605383708767050c43e439d8286171a19ac42511650c2601587ff1036229c14dc0fd04f7269c1ed423d8bd60a1405b422584be17a20c9c57316ee09040bf417182e2009a09ec305035a23f4563413784f632a2015c5fb056a00aa012c193004902ce0f18a3708a900ae09e88a301e2211405987e10a2e1f043bd8af9113e00ac43580350ae2194436d8b8b114a093c506882f05c204dc2e4421f81d203b41ce42158ad20d5a109c309175903961a082410bd902ce072882f114603c442282a9103609e4182810f0a2e1f0405982b50ef502ce0788845140619e43478005114e245c059413d8552206a059c515021e21ac0a384310272226a036c225043a01b409e80b283e3063c2f440e581ca0ac442240e581ca001445340e583e20b742f4821f01ca227c28684cf0669039615a877b0562211415987c103e217b419c881b0bd215a43a28857114603945ba86eb03ce145443541f183e20b7432582d282ff018c2c8416f82de05fc01341f18dd203ca09bc5330ab22af43f040f1821e03c4155881b056e1f0415c877b0a1a227c28a886b028e04da0eaca8503a907b60e782790112254c14d4137886204dc64b40f185621ffa059c23d004d018610b85ec801706a467e891b04e619b433986830c12199447881910426085461980b3002207b40058061061207c407882c287631184338437182f210320ddc1bb0011046e1b886a102350eb610b8b76874307741498afc833f08ac1d5405380a6067a014c053005100de0298036816b014c05a415380a6054a03dc05300f5042e029810a84f7014c13d439d80a6239a094c0530251002e029800a8737014c201415580a605520f3c05303cd0e160298bfc8707014c635437b80a6300a096c05302590c8e029832286eb014c310437380a625320f8c05303e10d6e029839c864b014c34d429f80a61ad2132c0530c0507fe029861c83df014c30c405180a6014208dc0530d5d044602985fe8143014c192405986b60b4202bc11f053e2a7c3b7404d815a02840f782f301021bdc0db804d0f0e015c2e5404d809a028404086f7036a1dbc15982a90ece16cc299811100b219ea088c76d04f20c1450181c8809b028404081ff009a09943c2404d8142020437b81b705e60aa4026878700ae1c42026c081036a1dbc3b68305000a1e240ca8223023606d43b785b30eda09e43b38111009a072426b801907560fc4226820389561df20ffc0a101021bdc0db82f303fd07be3b480810fad04e610b841e80a7)))) (q (q (ReplayFast.packedGroup 6 0x3cc0f840d5873206fc2e5408f86261db203ecc950f0d01b63cc83630ec9011e3088147030a011a034c31900931e140a88824807f01240368291007e06645c1894e809707745a0403f856a012413e804b041a01b415982b50562012414682c9063202b4154803f01aa01a201fc50d0a22051c09c803e80db0ac4056820d056a01241648319051a09f4158802b01021d94015808105521db418282790566064c3c384650b661dcc393806d035a19ec13f86250db6241c28682c30b86054c29d8535042a2da40ce821e80db043c13f404985620ad40248337023a088c03e4049856a0124025c787011e2332024c20d009200ac052806d0632012c00440a584560292036c06d056a039c0cc810f10ea10c43c240e781f60ad4154820d05660124015837100da035606a876d104a145465f40d58b66064c13c8305035a19ec33f86250c460b0416180d50ba604ac28a875901ce1ea2095c4310e7e1e64073c0e705962dd412a824d0a4a04ea06ac7850a2a03bc3ba406d81f60834024802b06e20ad410d80d5063201a4286851100da00fa034c5b30ba60ad415982a90256051c0d98139041e01a43be88590e9220743d0886d1156073c13c8305035a00d40f3867b141a1bac27a862504aa093416082c30a4a039c09d412b8a2a22bc09c8217072a0e44009842301b2103a06ac21b01f60834024802b06e20ad415982a9007a035428a8257067a0cec4578357189a063a06ac147036604e4107806902921df442c8749103a21b445581cf050a079c02f86eb09ea15a42f48227033d012602482b1010202b2036c20d0a2204aa024c20d01aa0ad43c382a90eda0acc3b383fb04fe145408781470eea01b418c82790b6601240b1406d82920a1413584290efa085c1ab80610026161c03640d5856a035210ac515021e1dd448186d9120212e45ba82150ef9054e0a9884a841b0aa415a82b101f60014106887904961e2410283ba841b0ac428a824a81f70ac4056407d80fa03ea007c00f01f506ae0d580fa838308340e040e3841a038a0bfc17f01f50e665ef80fa87172fa407d405f80be03ea021c04301f501be03780fa87070f3c07d406d80da03ea025c04b01f5048609080fa834f08340d3437f933603ea1b5cd0301f5049609280fa869b11f407d434399c603ea0dac1b501f50c5e18b80fa85f7275c07d4239847203ea031c06301f50be635880fa85eb267407d426b84d603ea179c55101f50bb6106856485cb0be407d404f841a013a171c91101f50b762b180fa843b087407d42db8ab603ea16bc55901f50b3617280fa85930b7407d41b7836e03ea133c26701f50a8617680fa85330b8c07d428d85e603ea13fc8a30562213c040868884b319b433c83bc840709140c741f9855e209208fc5330ba6092c29e88cd00b60c6406087cb055608fc412866d0cf2089408f41b183f203ea0a2c8b1171622aa03ec2f517be172c150807c801b073c5ba81a90dd619dc34086491436003401b405180a20962081c2cf059a06c44f481450be101c6068807105561dc2038c9c512ce1e0400287890f0a0ab43b38a8700e20ce463385ed0ad215cc081851517521dd42e385330aae0d0c1d5837f0405040e002878902061d943bd8abf178501c64b38781055a2a1c1418767068e1e143b7825b123614cc33985c90b8e23c4271807105f6121413f4071800a1e2403885eb0ae62ea413fc77b06d212da13ec2f501f5058e09c877c823b1e1408e8789000a1dc40b189590ed609f416d876f05560adc3b687670636043c1ed89950f0109f62e5816386d615240a1877b02c61d9408e8789000a1dc415b85c900b6043c3b382ab05d61dbc3b6876b063629cc33d88df0749047608e85c70aae15242c383ab045617a208ec14306d61dec1d6877d0a2a10a43ba4071816e0d042ac827d050a0e7408e817f0ef615a40c585e717be01c41b5899480e302dc19c876f0a2e1e043b58001050a1d9c543891b0cda19cc48088f109e6240c271837d0eea0d941cc8071002509f62ac85c70a2a043c3ba814708661dec5d486a516de005a113c3e501f500e6230815d020a1e1400287890b761c9c3b985150a1a145c3ba810f0f021d9c21681470efa081420f84ad09560aa4247822700320c9c00081a903c200e41e283b904fe03ec37286d102fe12f42b4838b09e508be230822e84d312042e340a38476028a12ec25d01f5092e467823d800a02b2096c8c5000a212a051c8ef01461144096423b84e20ec2096c8e30e2a19b4341867904e216b418d898b11c215bc22e812c844b073c10d415381021e0209bcc2b02a616c409b837a83b700042d981db0215088e040802a83fb16a439d4197849e1db41fd810f040a073c3be837f02ca193c34781e30476065c12541ef8f0a145410281d58d0e1dd20d5c2dd001207f43898327078a0f1c111419380ca1d9a0b3c2b50ee105460b083b50f420634458412b828e04e200cc80902560e1c0a0880d000a1fd400c876b0556054200cc97d003105962d48bb482832024095850d00321dac21c814082a310c41638800828305043b5414f84d203ea0a0c12b070e043c0a3813902c901d6115829300ea02dc2f6411d8ae608f402f409b813615c206ec2d701f500661578018809316a40a8401980921fc4402812b070e1fdc404810f023a203428b87b10572) (q (ReplayFast.packedGroup 6 0x81400b8515002600cc056802504de043c0c9806d00fa00ac01f82bc805711844da8b730d1e1a4433c890713aa10e440a8aa110d9009628a87750026081434340178a2a00ac2868a830056005c10c80a4802f009418c80130ae6005c63382048057043c019850d009202b428a809f004a0c641c1801300be145c01582a903260da41ff806880bf05040d7805f00ca01c43bd83450ed9017e0eb82bd087201c2012c515002600cc056805f00e2009405bc439013d009602f80b70552009205bc515021e051c2868425150621f4151848103a1009602f82ad006602b403881930282004c03780a5006602b4286851500490296352826907550096139853305ae0c4401a802480bf14540098033015a017c286820500de02940a0810f00d60c1405b80650f022ea42e3853304160b5a05bc3db011e21c2052c05f040a14540098033015a145c01f810f135a064c036815d0e0601aa02fc013006602b4034830504f2043c0528517007e00ac0408193093a017a052c033015a02943bd80b584de0af2052c033015a027628a809f0026020465c405f98b623fa00ec09119d1004e28a8013021e051c286801d0f0221c409c8ab4804b068c12785d103d100760528033016a075c00982bd021e009419c8319028202b42e9825b00be007408e853d0f0d017e01980ad014a050405a8013021e00940eb82bd05460d0419c8319016e0a1404e825b0a66017c0bf85e700ea0dbc1d5409d923619cc478866d1202096c29981a9028e00042e9809f12061dec00e817f0ad2179c509809c813f1dd4040886a804b00cc00980a5016a17b42f58579048201840eb82bd01920094152407781a605d2009c0b5014a0504157810f0186004c03b8a8900c217ac2f685690af208ac120816d004e0a1416883ab03ba03f4073881c80ef004c54480c30a1a01842f585ed115615e4115816d075607ec07d82d080270c0c05a810f0186051c28682af014a050401980ef00260eb404f83db103a033c079859b06a201dc0be828505a2113c06f88270286039a079c2210a6614f42148827073a206a067c0b5014a050401982af0a1a043c0618303028e03bc009809f03522ddc1d6805f04be2694067409f875a0004455809f104103be1818003045617a42bc816d06020a4c06780f31155033e2e983db14b60c22009c01303f60eaa009c0c3021e143415780b5014a050401980ad002605340b680cf048a0cec2c8831906a214cc1d5822105b61c0c410401386060b44009821701de22ac1d580fb83ba03ce214889e81df0f6c40e83a101cf10a440d40c3821e143415780cb016a02940a0873f102a21c4006c27b001902d601980ad00ca02d43dd82bb0ee902d60878033015a019405a80c305761f040738a890bd617b40778579045605b407f8b2681cf039c07780f30bd2004c2bc816c81e708ac2f38b2703ba040416880cf0b2103be2c581fb0bd208ac59340e789ae1aea061c5170ecd02d601980ad00ca051c2148163057604e43e140b38a1a094a055c1a908aa0e8c1c786e4814b02ac05282b5007e145c1548033015a064c127810f040a143404781a5013614f401a8bbe814b029415a810f028e0aa4308807c814b0ad401980ad023a0204015839d014a08d2055c2b5007e145c01980ad0f761dd412780810056043c154850d102a21c40e781a514120454299839d10ed00ce01980ab0a2a247a055c51500660aac40a80b50156062c01982ab102a073c2b4886d01661b4c33f40b385720ac43ba81bd028102ae28a8033123e1454087850d0bd60c0c1588141130a00cc0558814811f22ac21887808067030c15c82ab006600f4047403381e6039c08781a9068e174c15c80fb04e2073c64b801b02061df425c80ef01660e8c05e86eb045a00cc33b8323047e0142081c0f301ce043c07d81a90112194446f891881f70ae415580f3103a10c43b640f385560ae410240e7856e1f0c21882b90ecd02d615c80e6812f025c648801f035202d2073c2970409030e1588140815704d448c82b9052e023e3c08205115610c428a887080df0ea400b406b998a1db2026c0430332073c0fe404381821f2a01fc2b1008600ac01f804d056a02aa034c811103602043b6403f856200fa024c153113d00fe01f8043005500fe024803f056a0204302403f8092020401f82b3056a1d9a01fc063052e00fc164827d051a0c6403483df00d603cc2b3406b833210cc43b406985920c641468081007e063415a87648093010c01f8ae702cd010e07d800500860124468806905920a3418c87ad0186063401f406980860014154882900d61f3c01f804911a2002418b87ad00d2063418c406983920bec181822e8093010c002827d00dd011e17983aa8087086c02380490732010c17a823280930aa410d803f008e01a414680e705920c6415a80490a2a145c0c9806d01e601b42b3808e81e71a3c3488679120e06b44138bb11465012618c82b50091039e15a84e9081a0aa42078205077e13ac0d983270722297a034c04700c70dfc0044047856a086c01f80a7001206dc15482b30522064c06a8063008e18440f781ab06fa051c0b083190faa0c140e7816512ad018e004829101aa0ad4154819509ae13440db80a7043600fc034851501ce17ac2f4814b07b2018c092840881cf16342c3821c80d301a408182d30676) (ReplayFast.packedGroup 6 0x8ac02b4031810201ec0658021806211bc14185cb05ca0082023c075057900c601883ab05ba09a2018c0d3008e0c64012809f05e60e74002805700ca024428f80010cde244c12a824d0cda238c480869308722cdc0188303085e2a243ac813b06ea0802069c2cd01a60eac17983e081a712041c5404786860d3402340b99956302c05c404182120434020821e802f006400b869111be2964038401781a60c1400b40d380062b1c021401786060c640018019000a015c0218a59199e238c0ae8715004a034c00b40d780062182069c2e70385033e067805681a30a64012400b804a002c19589c10631033e0d886dc80f7000c451403b807601ea063c21700ad031604885808187246c47187150d2619b41398c3b1792076c1a740bd8246009205cc37b049a0dca05bc029004902d61b8802481670cfc2be40ab80062092044c0910346160407e866d0ce619e4304829b011202e414440a78192074a047c2c1058607cc076808e814b0364206409f80061e1204ec09b06a6166c1214017904a218400b88cc813716644914093814e0092047c35b0cbd020e1d7802480d3048403483610b9501f600188cc80f30a8401240118022139a03bc179004901c6001804280df0f54012406d82ba265a035c117004901a60d0838a80bf097401240578006233a024c91b0631011611c835c80770114088402b848a05b2012c0030f510036099812f01ae2aa40ef82108007000c01580ad000a009400688d50f1100ae2868515005500ce18d83da80570034155802500d600341558205004a00ac0fb878080570ac400c802b004a00340d481190efa1dd41b6810e80570adc006876704da0092014c25d0631009628a850d00660aac012800d058d00960128033005207ac0784029801a00cc1558517058e00942db800d00660aac0878029058e00fc00c80250056003401982ab021e00a4163803f00320094047803b02f201b4048831f018900ee014803f05b20062019c029007e006428b8025001a000c0568005041214343e788c5021e14540d4814710f200d41dd8425134a02bc0bc87ad02ae02444984029801a000c2868029006602b4096800504120f3450240338a2a043c155800d028e00cc01d861110d900ee01982ab001a00ec163881c807700ec019810f0a2e1434158801914ba0004012800d000609c40e780890c9e194433c86db009205143fe88b300ae050c0834049828e0aac0068610807700cc28b82ab001a0b1c3e140338a2e009418582ab021e104c28682b1003200940158431004900a6087850d0a2e000c014801905520ac4056812d000a20a43e781cf022900a62868025000600a415580ad025a00143e7851510f200b601a809a80531434012800d0a2a0b1c2db802b0796023a012c00d004a14343c04025801a000c3c48005015a0adc3b3810f056200640d482ab0eda073c65a89190cda19cc480860911e2145427b84e709c60e243ba400d807a0aec28a800c803f24643368679044a107200dc0bd0501005e1278ccf0126055409b400d801a000c15c80ad025a00143e782b50032043c0568003000a21e40a38c97015e073c055833480270ae4056400d80060ae40568005055e20a2001c01700060ad40a040038006004c28b85150cba00f4006810f0006005c065801b035200a400f83488037000c00b85150726004a006c0030026145421988708007009400b810f001a02cc28682af1042073c15a814104e2145443881470006280c06380491155000e0128017021e003428682b5028214544388147002600cc1818a8918ee036c00181270819003600b82b50282043c15782bb0196145400d873f102a00343dd401b804a005c0878515028e1434157802d0036012440e401b802e0ad40a0805f021e032c01980ad192e0c7c00d807907b60c0c186830f0bd600ec2b4862d16ea07fc375864907a1017e28a8017021e051c28682bb0f86012606d894e805b10b40094025802e0aec28687c10ba6227c0128309021d00961578017806602b40098017004a1dec28a80b6804b00cc056809d002f009400b8013040a145402481d4804b005c01283190a2a004c01980ad0a2e00fc0878193027a01aa00bc2a9055a043c0128319006602b400b83fb0a2a004c0a08193005a1c9c3ba87730f0e00e4477803d150d00e62d98273000219b4471868312021a4c38a821314862f244c588e10222099422e8451053e14842918a130e02020c162402d8a1a005c0a080130a2a24a40098033015a14540128319055a064c21c85b302c209cc39f885510e20c440d4891b0a6a0e1447186910e2a2d5c085834e804b005c28a8013006602b40128339005a2a242f680390a1a0aa402f825d00ed017e0a0892902c201945b989970d22025404588df0db6241c4918b8b034e09d44ea875110ba1174029c5f900a500e601282ad002e004c01980ad0a1a1d9c3c38781007206945c6853d0b3623d449182a9028100e601c8554804b005c009820500de009402f878700d20a54068803d0f020f2c0da817480d3017c0198767057a00cc056801300be14543ba8197007d017e0128205002e14540098033015a09bc087819300fa012401f83a705be2dcc071868f0d220c0c33c86db1716017c40a822910d9017e0dd808e809300cc05a80ac80572054438886d0172073c12c8918804b))) (q (q (ReplayFast.packedGroup 6 0x22c047401d803a2b02016c00d00d600b4032807700da027404980bd08160b4413b817b009d01b600c800d00060aac4128065005a000c02387cb04e2000c46680770a7a2f0406c4065801a0ac4001804300f600640328003005a233402381af0d8219cc4788b8a80cb019400181f9013d019600682b1000600b446680470032000c021853d181900b6016800d00d601e403b830105a2021c11c80e700c900de1558826805b00340168003164500b601f802b000600640238043017e228c00e81988057027c00fc2b90019006e069834a80230344036400d80e202b400880e3055202b40778011001a038c00d80e5007e093c00180f5119a05c404d8319059622ba00dc0ad0022038c00d800301e9006e0568011008e027c00d853d049e06945048199005a015200dc0ad002200fc071401180de02a406b80ef002202b40068047000606a44668143073a007c15785330382093c015882518a20bdc4578271106a198c33686730332094433c86090036015200fc39d0a66007c17982dd06320eac13983e306ca036200fc2cd066d006e00d8084802302b40068047056a032c00c800303520abc4128a1f0cda19e44808011115e031c06180db06fa02bc55c84490336022a008c1a9143e19cc304866d0cf202a400f8055033200dc0e7801117a9007e0d48a1f0cda19e4138801b0ce618241e8801e810b1a2c13881a9000206440f181cb0252099404683f701761b3c04280eb07020e3420d401f8352287c4718715181230ec0f08b45061a007a077c0ad00f60204077809e81170c0c04540ef856a03bc00640dd81ba2092077c07b008e006400181a901de19cc47880f101ba07e2078c04712060152077c1a9178500ae0638057060200ac04b40e5823a1e1a067c09300c5003600680ad019e038e0718018819f033c05a807a81c7002404f40cf815a020404f406d819e01b4013400d801a01be15a8018801b000c037807b055e2094023800d01bb005c0cc400d8506011c006834510e902ce06e80a501c60392058c0b10166033c01340e780ee0a2c13b8b9681cb00ec04b835d010e08e2071c05302dd029601d809480cb01941ae409b81b6030c0638143076602941ca830680db01b404d40df8b92172c0b982f30105026e068809b059d019e0638096807300e404a4057818e015a032c06700ca009a06dc0c7084503660d489db1865029e05385ca81a70c0c04a40c980ae080c04b40c3818e107a060c10506290096146802481730b9401240b382d20092058c1770049029e242802481430bc4012409d85d2009204dc0f90049015e2f48056812f17b402b40958bd6015a045c5ef00ad021e120805680e7073402b406d867a015a033c33300ad0196198805680a7076402b403b865a015a01cc32f00ad00de0d48036806316a40f6401b8b56006a014c35f0235007621b8096800f053c00340178182019a006c0c1138d002e13880010506280400b4009807a001402b8009010201ec006839d0a66000c0328031049e068c06b88c1040e002a006c01d02c2001402b800900620194667869111be020403d800d090a000c4e0804911810076004800500ae020403d800d090a0194018824f0346058449a808708210036002805700ca00240188025012201b2004c00500ae019403e8009007200a40128091003a1184006869106522dc45ab831901ae02a4126803b014202c201cc00902c201f4002805700ca093c5b98997013602743488095011609d42a08539120e035c0548052805300a401c803d008d01560018874807300240b0807d000a015c01c8064808f000c46040398152030a004c07d0072001402b806503ae020403d80cb05060d1c0018047057a02e40598ba1075606cc1df83b705a20b5409f821700aa00240b5833f014d0156065808100f6001402b807d068e0a0c03281d7057a000c05c8039008e02cc5d081b307560efc1db82d505a204fc064814d07820f0c012818101220154039899705fa0b8a064c18318cd02ce0028057068e032c141806503ae020403d8047000600e406480b3118103260d9815a81730d1c0658283000a015c03281d700fa020403d804706ee00e2054c0030eb100e601c80d280c330ec5d780b88073001402b806503ae0a0c043800300c200e4054831901620a3c5c189c68163001402b816100ca265c00188e30d261c545b88b57181609345c188c1187632ac12e8b45001a0092054c061007205840018759000a015c03280c314c100e60b080030eb2035c043800500ae0194040807b0152244c06183290072230422783d68153021c0b0800500ae01944cb831900be02860b080d7000a015c0328001003a1a4433d8b71122e2d5c126800d073600ec05081ff0e3219d40e786391816182c05880f71551003600e8691122e2dc43178161000a015c006806480c30014001805700ca075c0658283068e0af406c83190672319c072806101922e8c0fa815f015208c206cc00500ae020403d800301ae021c03281d70506244c33a86730c1623c406c88750a2223044e38bdb09c614ec29a8409089e05e40128157021204340768015023503660028057010201ec0018261070e051c09c843c81a70204207807a81670d941a380cb0506001402b806503ae020403d82bd03522e841cb80b309c61b8433b828f012200940b5829c80eb) (ReplayFast.packedGroup 5 0x6a400d800900f200040058347001a23bc33688e30cf2240438a82ab181630ec6558023064a281c37a849f16ea00b200fc01f013d007603c80b0802300ec03c835d04ce0042005c01b007e002c03e801b001e0022005c0090016229415c8787086a0032005c00b0436003400d8009046e000c2e482dd05e6172c06084470191005e45180171011002e00480470032002c01088a5006e0ae400e87868043006c0048079024205cc04185ca8017002400d800b056e1f32005c2b70015006e10d8021008e006401380030035009e038801f001200340238027000600643c280d7015203140ac80910cda19d4339860b11e2126455e85330a7e016c2e38319089e06240204027801201c400c80470142000c2e480270a6600e40528351044100861588008803f0ae4004401b8796233200ac28713be19d4014860b013200544bd4009801201c2005c0b90b920f4c2e540098016007c056808100f6002400c800301ea000c0238009003200840d2824f001a0584016870313fe0c6432982e10d26009c00d402d833210e402a402184fa0352005c09f056a0064023800d015a008404f82af00062094005875f0199008601f801f005a01ec0568021003e01ec023801906d6012433686790006006402185c709021a941b5831916820abc41281ad02b5010e1b58319008e14cc12d402180421daa016c03f001a011c00c843300aa027c157800301b9005e00b8824804b02e406f401f80e201f400f800d008e02b4012802d049e14f4177402d801200aa012c01f015a0034023802516e626cc3484025810201ec004801901260094031401f80e201f404f82b5015a0034023801f055e038a00fc01f003100ae01f8018803f035c05480ab1232238c349871517920182006c00d0556007a013c0270b91007e026801f012d009e0b9804e803f01d4022802b009a007c08e8003012a015c412800d00560bac00c80a1012a15a403a808700ce000c021802d00a60eac01381a105160162021c0890085015e2e581a103710116015800d009a08dc2e58097010e098c022404f8a4e0bb2026c00d0562011c006802b0076007c027811d06aa0c0c001801906a224842e4866d02e619e4176852700ae0132027c35500d100ae00682b7005501364128a17115d00b603980948057000c466802d00e200341588019008e0aac015853d181a02aa015c00d0556000c412800d056200640158091008e06a4147866d0cf2000c138804f03320134070829a809f011c00682b1003200ac04881a9051e19cc606853b0a6a035c13886090cda1a0c0018875036610c401a80b3115e139c18c80c70186071c0e585b30336)) (q (ReplayFast.packedGroup 4 0x1e005803e8003002411e82b900e2002c000801100ee01ac05a801905a20aac0cc82770156001c0068318800f01e415f805d000e0d72008c2ab001600ac0058071013e02ac00485a501520004023834703520d9c3368673033219e4480860914e6073c4ff807f0642139c01780508003002c01582ab00e2027c02a803501ae011c0d480010012006c0558011063223bc18d80310cda19cc471893f0c121c54089819080230044005805e80230aac0388047013e015401a809103520a3c3398609032207940e282490cda00240558271063e10c400a8011063100560058003115e18440cd801502b6061c149804a8037002c001801b1199004633c85b900020fec18d83c9002100560b783590029006e11b8336802b06c412340118d0624fc38081310586178407480ed07dd002e0048005015a0ac4005400d801200cc023400b8016011c00c8009000a000c0388013023e027c062867311e22af2005c01900160f2c023400b801602ac0048005055602b2005c00b00120014056807d0142029a005c2970012001405680470006005c15c8379013d002600d803f0032007c008800b001a011c0048071055606a421c8091051e238c38a815908c202ac21a82711812170418e8cab0029004600d800900420c6400e80108043035c00f8071008e) (ReplayFast.packedGroup 3 0xf4001807b001a002411e82b9013e001c004823d00e20a9c00c807d008e06a4002800105fe0022003c00300f602ac0038019001208f40058071001e00140048001008e06a411d807c801f08dc5e781210756002411e800b05ba120417c400d80160024007823c800b002411e80d7000a002c0124005855601c403e800d001601e400280190016033a002c0010012002c03c8347008e06a401180a900090036001807a800b028c00580b6800700241fd80050016011c0568003007e004c04f80bf03320aac00b4001801a000403d400d8012001405682b9001600240008005015a0aac01f80190006011c04f80dd017d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h64 h66 h73 h113 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4026,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1058,(R u44 Z2130 44),Z3327⟩,⟨⟨(R u1 Z404 1),Z4117,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u57 Z1254 57),Z2372,Z3579⟩,⟨(R (R Z647 u69 69) u73 73),Z1552,(R u116 Z2627 116),Z3833⟩,⟨Z805,Z1787,Z2853,Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4044,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1126,(R (R Z2218 u105 105) u108 108),Z3390⟩,⟨⟨Z478,Z4135,Z478,Z478⟩,(R Z1366 u28 28),Z2409,Z3635⟩,⟨Z702,Z1572,(R u37 Z2703 37),Z3883⟩,⟨Z873,(R u101 Z1891 101),(R u57 Z3010 57),Z3972⟩⟩,⟨⟨⟨Z264,Z4068,Z264,Z264⟩,(R u71 Z1172 71),(R u37 Z2291 37),Z3456⟩,⟨⟨Z519,(R Z4154 u56 56),Z519,Z519⟩,(R Z1469 u30 30),Z2465,Z3716⟩,⟨(R u71 Z742 71),Z1598,Z2773,Z3916⟩,⟨(R Z913 u66 66),(R u101 Z1937 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3990⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4095 u56 56),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1217,Z2345,Z3528⟩,⟨(R u92 Z586 92),Z1533,(R (R Z2564 u49 49) u52 52),Z3783⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),Z2798,Z3937⟩,⟨(R Z991 u28 28),Z2051,(R Z3234 u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z4030 u56 56),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1072 u69 69),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3335⟩,⟨⟨Z441,Z4121,Z441,Z441⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2377,Z3596⟩,⟨(R Z675 u30 30),Z1556,(R u124 (R u116 Z2681 116) 124),Z3861⟩,⟨(R Z833 u49 49),Z1822,Z2888,Z3959⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,(R u7 Z1132 7),(R u44 Z2225 44),Z3424⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4140,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u124 (R u92 Z1424 92) 124),Z2418,Z3651⟩,⟨(R u7 Z713 7),Z1581,(R u113 (R u101 Z2732 101) 113),Z3896⟩,⟨Z879,(R u101 Z1901 101),(R u57 Z3014 57),(R Z3976 u56 56)⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,Z1182,(R u101 Z2311 101),Z3477⟩,⟨⟨(R Z541 u73 73),Z4160,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1487,(R (R Z2486 u108 108) u128 128),Z3753⟩,⟨(R u71 Z749 71),Z1614,Z2781,Z3923⟩,⟨Z921,(R u101 Z1941 101),(R (R (R Z3206 u122 122) u125 125) u128 128),Z3994⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4104,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1223,Z2351,Z3545⟩,⟨Z605,Z1538,(R u116 (R u113 Z2568 113) 116),Z3789⟩,⟨Z787,Z1726,Z2806,Z3941⟩,⟨(R (R Z996 u28 28) u52 52),Z2055,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1097 u30 30),(R (R Z2168 u105 105) u122 122),Z3372⟩,⟨⟨Z452,(R Z4125 u56 56),Z452,Z452⟩,(R u92 Z1326 92),Z2385,Z3615⟩,⟨Z683,Z1560,(R u124 (R u116 Z2687 116) 124),Z3874⟩,⟨(R u65 Z849 65),(R u116 Z1847 116),(R Z2909 u128 128),Z3963⟩⟩,⟨⟨⟨Z159,Z4057,Z159,Z159⟩,(R u7 Z1145 7),(R u44 Z2232 44),Z3434⟩,⟨⟨Z496,Z4145,Z496,Z496⟩,(R u124 (R u92 Z1433 92) 124),Z2432,Z3666⟩,⟨(R u7 Z720 7),Z1588,(R u113 (R u101 Z2745 101) 113),Z3901⟩,⟨Z884,(R u37 Z1911 37),(R u57 Z3111 57),Z3981⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4077,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1194,Z2332,Z3509⟩,⟨⟨(R u44 Z555 44),Z4167,(R u44 Z555 44),(R u44 Z555 44)⟩,(R Z1497 u125 125),(R u121 (R u113 Z2523 113) 121),Z3759⟩,⟨Z761,(R (R Z1631 u28 28) u64 64),Z2788,Z3927⟩,⟨Z943,(R u37 (R u7 Z1974 7) 37),(R (R Z3210 u122 122) u128 128),Z3999⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4108,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1239 57),Z2362,Z3566⟩,⟨Z615,Z1542,Z2594,Z3817⟩,⟨Z795,Z1734,(R Z2830 u56 56),Z3945⟩,⟨Z1032,(R u57 Z2067 57),(R (R Z3263 u123 123) u125 125),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4040,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1109,Z2188,Z3384⟩,⟨⟨Z457,Z4131,Z457,Z457⟩,(R Z1362 u28 28),Z2395,Z3619⟩,⟨Z693,Z1565,(R u116 Z2692 116),Z3879⟩,⟨Z865,(R Z1866 u108 108),(R u57 Z2924 57),Z3968⟩⟩,⟨⟨⟨Z185,(R Z4061 u56 56),Z185,Z185⟩,(R u71 Z1163 71),(R u44 Z2241 44),Z3446⟩,⟨⟨Z503,(R Z4149 u56 56),Z503,Z503⟩,(R u124 (R u92 Z1439 92) 124),Z2439,Z3691⟩,⟨(R u71 Z733 71),Z1592,Z2762,Z3906⟩,⟨Z897,(R u101 Z1933 101),(R u57 Z3118 57),Z3985⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4087,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1206 u56 56),Z2341,Z3519⟩,⟨Z573,Z1529,(R u113 (R Z2537 u97 97) 113),Z3775⟩,⟨Z771,(R u92 Z1638 92),Z2794,(R Z3931 u56 56)⟩,⟨Z971,(R u101 (R u71 Z2000 71) 101),Z3230,Z4003⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4113,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1248 57),Z2368,Z3572⟩,⟨Z628,Z1546,(R Z2619 u52 52),Z3823⟩,⟨Z799,(R Z1759 u97 97),Z2841,Z3950⟩,⟨Z1051,Z2086,Z3321,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4027,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1060,(R u44 Z2132 44),Z3328⟩,⟨⟨(R u1 Z405 1),Z4118,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1288,Z2373,Z3589⟩,⟨(R (R Z651 u69 69) u73 73),Z1553,(R u113 Z2632 113),Z3835⟩,⟨(R u1 Z814 1),Z1799,Z2855,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4045,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1127,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3395⟩,⟨⟨Z479,(R Z4136 u56 56),Z479,Z479⟩,(R u92 Z1373 92),Z2411,Z3642⟩,⟨Z704,Z1577,(R u37 Z2710 37),Z3884⟩,⟨Z875,(R u101 Z1892 101),(R u57 Z3011 57),Z3973⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4069,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1174 71),(R u37 Z2294 37),Z3458⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,(R Z1470 u30 30),(R (R Z2482 u108 108) u128 128),Z3733⟩,⟨(R u71 Z745 71),Z1600,(R Z2776 u56 56),Z3920⟩,⟨(R Z914 u66 66),(R u101 Z1938 101),(R (R Z3183 u30 30) u58 58),Z3991⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4099,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1220,Z2346,Z3530⟩,⟨(R Z594 u108 108),Z1534,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3784⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),Z2799,Z3938⟩,⟨(R (R Z992 u28 28) u52 52),Z2052,(R Z3235 u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4032,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1075 u69 69),(R (R Z2165 u105 105) u108 108),Z3337⟩,⟨⟨Z443,Z4122,Z443,Z443⟩,(R (R Z1312 u28 28) u58 58),Z2379,Z3610⟩,⟨(R Z676 u30 30),Z1557,(R u124 (R u116 Z2682 116) 124),Z3866⟩,⟨(R u65 Z840 65),(R u44 Z1823 44),(R u116 Z2891 116),Z3960⟩⟩,⟨⟨⟨Z155,Z4050,Z155,Z155⟩,(R u7 Z1135 7),(R u44 Z2227 44),Z3425⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4141,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u124 (R u92 Z1427 92) 124),Z2420,Z3661⟩,⟨(R u7 Z714 7),Z1582,(R u101 Z2736 101),Z3897⟩,⟨Z880,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3015 57),Z3978⟩⟩,⟨⟨⟨Z288,Z4073,Z288,Z288⟩,Z1184,(R u101 Z2317 101),Z3488⟩,⟨⟨Z546,Z4161,Z546,Z546⟩,(R Z1494 u89 89),(R (R Z2487 u108 108) u128 128),Z3754⟩,⟨(R u71 Z751 71),(R (R Z1627 u28 28) u30 30),Z2783,Z3924⟩,⟨Z922,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z3995 u56 56)⟩⟩,⟨⟨⟨Z360,Z4105,Z360,Z360⟩,Z1224,Z2356,Z3550⟩,⟨Z606,Z1539,(R u116 (R u113 Z2570 113) 116),Z3792⟩,⟨Z788,Z1728,Z2817,Z3942⟩,⟨Z1023,Z2056,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4013 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4036,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1098 u30 30),Z2170,Z3373⟩,⟨⟨Z453,Z4128,Z453,Z453⟩,(R u92 Z1328 92),Z2388,Z3616⟩,⟨Z684,Z1562,(R u124 (R u116 Z2688 116) 124),Z3875⟩,⟨(R u113 (R u65 Z853 65) 113),Z1848,(R u57 Z2919 57),Z3964⟩⟩,⟨⟨⟨Z160,Z4058,Z160,Z160⟩,(R u7 Z1146 7),(R u44 Z2234 44),Z3437⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,(R u124 (R u92 Z1435 92) 124),Z2435,Z3668⟩,⟨(R u7 Z722 7),Z1589,Z2753,Z3903⟩,⟨Z887,(R u37 Z1912 37),(R u57 Z3112 57),Z3982⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4078,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,Z2333,Z3510⟩,⟨(R u44 Z559 44),(R (R Z1498 u89 89) u125 125),(R u121 (R u113 Z2525 113) 121),Z3762⟩,⟨Z764,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2790,Z3928⟩,⟨Z958,(R u101 (R u71 Z1988 71) 101),Z3211,Z4000⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4109,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1242 57),Z2365,Z3568⟩,⟨(R Z620 u5 5),Z1543,(R (R Z2615 u49 49) u52 52),Z3818⟩,⟨Z796,Z1749,Z2834,Z3946⟩,⟨(R Z1046 u5 5),(R u57 Z2070 57),Z3317,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4041,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1123,Z2196,Z3385⟩,⟨⟨Z459,Z4132,Z459,Z459⟩,(R Z1363 u28 28),Z2401,Z3620⟩,⟨Z696,Z1566,(R u124 (R u116 Z2693 116) 124),Z3880⟩,⟨Z866,(R u37 Z1885 37),(R u57 Z2925 57),Z3969⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4063,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1167 71),(R u37 Z2278 37),Z3449⟩,⟨⟨Z509,Z4151,Z509,Z509⟩,(R u124 (R u92 Z1440 92) 124),(R u44 Z2442 44),Z3699⟩,⟨(R u71 Z736 71),Z1594,Z2770,Z3908⟩,⟨Z899,(R u101 Z1934 101),Z3158,Z3987⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4089,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1209,Z2342,Z3521⟩,⟨(R u92 Z575 92),Z1530,Z2541,Z3776⟩,⟨Z772,(R u92 Z1644 92),Z2795,(R Z3932 u56 56)⟩,⟨Z973,Z2026,Z3231,Z4005⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4114,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1250 57),Z2369,Z3574⟩,⟨Z629,Z1547,(R u116 (R u113 Z2621 113) 116),Z3824⟩,⟨Z800,(R (R Z1761 u66 66) u97 97),Z2843,Z3951⟩,⟨Z1053,Z2117,Z3322,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1064,Z2135,Z3331⟩,⟨⟨Z410,Z4119,Z410,Z410⟩,(R (R Z1309 u28 28) u30 30),Z2374,Z3591⟩,⟨Z652,Z1554,(R u124 (R u116 Z2675 116) 124),Z3841⟩,⟨(R u1 Z817 1),(R Z1814 u97 97),Z2858,(R Z3956 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4046 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1128,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3401⟩,⟨⟨Z482,Z4138,Z482,Z482⟩,(R (R Z1393 u89 89) u123 123),Z2414,Z3644⟩,⟨(R u7 Z707 7),Z1579,(R u37 Z2716 37),Z3886⟩,⟨Z877,(R u101 Z1895 101),(R u57 Z3012 57),Z3974⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4070,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1175 71),Z2299,Z3463⟩,⟨⟨Z538,Z4157,Z538,Z538⟩,(R Z1472 u30 30),(R (R Z2484 u108 108) u128 128),Z3746⟩,⟨(R u71 Z746 71),Z1605,(R Z2777 u56 56),Z3921⟩,⟨Z917,(R u101 Z1939 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3992⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4101,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1221,Z2348,Z3531⟩,⟨Z599,Z1535,(R (R Z2566 u49 49) u58 58),Z3786⟩,⟨Z780,Z1712,Z2802,Z3939⟩,⟨(R (R Z994 u28 28) u52 52),Z2053,(R Z3236 u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4033,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3339⟩,⟨⟨Z446,Z4123,Z446,Z446⟩,(R (R Z1313 u30 30) u58 58),Z2380,Z3613⟩,⟨(R Z678 u30 30),Z1558,(R u124 (R u116 Z2684 116) 124),Z3868⟩,⟨(R u65 Z843 65),(R u44 Z1827 44),(R u116 Z2892 116),Z3961⟩⟩,⟨⟨⟨Z157,Z4053,Z157,Z157⟩,(R u7 Z1137 7),(R u44 Z2228 44),Z3427⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4142,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u124 (R u92 Z1429 92) 124),Z2427,Z3663⟩,⟨(R u7 Z716 7),Z1583,(R u113 (R u101 Z2738 101) 113),Z3899⟩,⟨Z881,Z1905,(R u57 Z3106 57),Z3979⟩⟩,⟨⟨⟨Z293,Z4074,Z293,Z293⟩,Z1187,(R (R Z2325 u105 105) u125 125),Z3505⟩,⟨⟨(R u44 Z550 44),(R Z4163 u56 56),(R u44 Z550 44),(R u44 Z550 44)⟩,(R (R Z1495 u89 89) u125 125),(R u121 (R u113 Z2516 113) 121),Z3756⟩,⟨Z758,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2784,Z3925⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),(R (R Z3208 u125 125) u128 128),Z3997⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4106,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1226,Z2358,Z3563⟩,⟨Z609,Z1540,(R u113 Z2573 113),Z3810⟩,⟨Z791,Z1729,Z2824,Z3943⟩,⟨Z1025,Z2057,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4038,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1102 u30 30),Z2183,Z3375⟩,⟨⟨Z454,Z4129,Z454,Z454⟩,(R (R Z1339 u89 89) u122 122),Z2392,Z3617⟩,⟨Z685,Z1563,(R u124 (R u116 Z2690 116) 124),Z3876⟩,⟨(R u113 (R u65 Z856 65) 113),(R u116 Z1850 116),(R u57 Z2921 57),Z3965⟩⟩,⟨⟨⟨Z161,Z4059,Z161,Z161⟩,(R u7 Z1148 7),(R u44 Z2236 44),Z3439⟩,⟨⟨Z499,Z4147,Z499,Z499⟩,(R u124 (R u92 Z1436 92) 124),(R u44 Z2436 44),Z3670⟩,⟨(R u7 Z723 7),Z1590,Z2758,Z3904⟩,⟨Z891,(R u37 Z1913 37),(R u57 Z3116 57),Z3983⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4079,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1199,Z2335,Z3512⟩,⟨(R u44 Z564 44),(R (R Z1499 u89 89) u125 125),(R u121 (R u113 Z2529 113) 121),Z3763⟩,⟨Z768,(R u92 Z1633 92),Z2792,Z3929⟩,⟨Z966,(R u101 (R u71 Z1997 71) 101),Z3225,Z4001⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z4110 u56 56),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1244 57),Z2366,Z3569⟩,⟨(R Z621 u5 5),Z1544,(R (R Z2616 u49 49) u52 52),Z3820⟩,⟨Z797,Z1752,Z2836,Z3948⟩,⟨(R Z1049 u5 5),(R u57 Z2074 57),Z3318,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1124,Z2214,Z3386⟩,⟨⟨Z460,Z4133,Z460,Z460⟩,(R Z1364 u28 28),Z2404,Z3632⟩,⟨Z699,Z1568,(R u116 Z2696 116),Z3881⟩,⟨Z868,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z3970⟩⟩,⟨⟨⟨Z247,Z4064,Z247,Z247⟩,(R u71 Z1169 71),(R u37 Z2281 37),Z3452⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,(R u92 Z1441 92),(R Z2459 u64 64),Z3701⟩,⟨(R u71 Z739 71),Z1595,Z2771,Z3910⟩,⟨Z905,(R u101 Z1935 101),(R (R Z3179 u58 58) u64 64),Z3988⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4091,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1210,Z2343,Z3522⟩,⟨(R u92 Z578 92),Z1531,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3778⟩,⟨Z774,(R Z1656 u128 128),Z2796,Z3935⟩,⟨Z976,(R Z2034 u56 56),(R Z3232 u64 64),Z4006⟩⟩,⟨⟨⟨(R u1 Z395 1),Z4115,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1251 57),Z2370,Z3575⟩,⟨Z635,Z1549,(R u116 (R u113 Z2623 113) 116),Z3825⟩,⟨Z802,Z1765,Z2847,Z3952⟩,⟨Z1054,Z2126,Z3324,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1067,(R Z2142 u58 58),Z3333⟩,⟨⟨Z440,Z4120,Z440,Z440⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2375,Z3593⟩,⟨Z653,Z1555,(R u124 (R u116 Z2678 116) 124),Z3854⟩,⟨(R u1 Z823 1),Z1818,(R u116 Z2886 116),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4048,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1129,(R (R Z2222 u105 105) u123 123),Z3412⟩,⟨⟨Z485,Z4139,Z485,Z485⟩,(R u92 Z1421 92),Z2415,Z3645⟩,⟨(R u7 Z710 7),Z1580,(R u101 Z2729 101),Z3895⟩,⟨Z878,(R u101 Z1896 101),(R u57 Z3013 57),Z3975⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4071,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1177,(R u101 Z2304 101),Z3469⟩,⟨⟨(R Z540 u73 73),(R Z4158 u56 56),(R Z540 u73 73),(R Z540 u73 73)⟩,Z1476,(R Z2485 u128 128),Z3752⟩,⟨(R u71 Z748 71),Z1606,Z2780,Z3922⟩,⟨Z919,(R u101 Z1940 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3993⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4103,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1222,Z2349,Z3534⟩,⟨Z602,Z1536,(R (R Z2567 u52 52) u58 58),Z3787⟩,⟨Z785,Z1724,Z2804,Z3940⟩,⟨(R (R Z995 u28 28) u52 52),Z2054,Z3257,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1088,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3353⟩,⟨⟨Z450,(R Z4124 u56 56),Z450,Z450⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2382,Z3614⟩,⟨Z682,Z1559,(R u116 Z2686 116),Z3873⟩,⟨(R u113 (R u65 Z847 65) 113),(R u44 Z1833 44),(R u116 Z2897 116),Z3962⟩⟩,⟨⟨⟨Z158,Z4056,Z158,Z158⟩,(R u7 Z1139 7),(R u44 Z2230 44),Z3433⟩,⟨⟨Z493,(R Z4143 u56 56),Z493,Z493⟩,(R u124 (R u92 Z1430 92) 124),Z2430,Z3665⟩,⟨(R u7 Z719 7),Z1586,(R u101 Z2742 101),Z3900⟩,⟨Z882,(R u37 Z1909 37),(R u57 Z3110 57),Z3980⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4075 u56 56),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1193,Z2329,Z3508⟩,⟨⟨(R u44 Z553 44),(R Z4164 u56 56),(R u44 Z553 44),(R u44 Z553 44)⟩,(R (R Z1496 u89 89) u125 125),(R u121 (R u113 Z2519 113) 121),Z3757⟩,⟨Z759,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2786,Z3926⟩,⟨Z926,(R u37 (R u7 Z1973 7) 37),(R (R Z3209 u122 122) u125 125),Z3998⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4107,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1228,Z2361,Z3564⟩,⟨Z611,Z1541,(R u116 Z2579 116),Z3816⟩,⟨Z794,Z1732,(R Z2829 u56 56),Z3944⟩,⟨Z1028,Z2059,(R (R Z3262 u123 123) u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4039,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1105,Z2185,Z3382⟩,⟨⟨Z456,Z4130,Z456,Z456⟩,Z1341,Z2394,Z3618⟩,⟨Z690,Z1564,(R u124 (R u116 Z2691 116) 124),Z3877⟩,⟨Z864,(R u116 Z1856 116),(R u57 Z2922 57),Z3966⟩⟩,⟨⟨⟨Z163,Z4060,Z163,Z163⟩,(R u7 Z1149 7),(R u44 Z2238 44),Z3443⟩,⟨⟨Z500,Z4148,Z500,Z500⟩,(R u124 (R u92 Z1438 92) 124),Z2437,Z3690⟩,⟨Z728,Z1591,Z2760,Z3905⟩,⟨Z895,(R u101 Z1932 101),(R u57 Z3117 57),Z3984⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4085,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1205 u56 56),Z2339,Z3515⟩,⟨(R Z567 u28 28),Z1528,(R u121 (R u113 Z2532 113) 121),Z3764⟩,⟨Z770,(R u92 Z1637 92),Z2793,Z3930⟩,⟨Z970,(R u101 (R u71 Z1999 71) 101),Z3226,Z4002⟩⟩,⟨⟨⟨Z386,Z4112,Z386,Z386⟩,(R u57 Z1245 57),Z2367,Z3570⟩,⟨(R Z625 u5 5),Z1545,(R (R Z2618 u49 49) u52 52),Z3822⟩,⟨Z798,Z1755,Z2837,Z3949⟩,⟨Z1050,(R u57 Z2080 57),Z3319,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4043,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1125,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3388⟩,⟨⟨Z462,Z4134,Z462,Z462⟩,(R Z1365 u28 28),Z2406,Z3633⟩,⟨Z701,Z1569,Z2700,Z3882⟩,⟨Z869,(R u101 Z1889 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3971⟩⟩,⟨⟨⟨Z261,Z4067,Z261,Z261⟩,(R u71 Z1171 71),(R u37 Z2285 37),Z3454⟩,⟨⟨Z515,Z4153,Z515,Z515⟩,Z1447,Z2463,Z3713⟩,⟨(R u71 Z740 71),Z1597,Z2772,Z3915⟩,⟨Z908,(R u101 Z1936 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3989⟩⟩,⟨⟨⟨Z334,Z4093,Z334,Z334⟩,Z1212,Z2344,Z3524⟩,⟨(R u92 Z584 92),Z1532,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3780⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),Z2797,Z3936⟩,⟨Z982,Z2048,(R Z3233 u64 64),Z4007⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4116,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1253 57),Z2371,Z3577⟩,⟨(R (R Z646 u69 69) u73 73),Z1550,(R u116 Z2626 116),Z3830⟩,⟨Z804,Z1773,Z2850,Z3953⟩,⟨Z1056,(R u44 Z2128 44),Z3325,Z4025⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
