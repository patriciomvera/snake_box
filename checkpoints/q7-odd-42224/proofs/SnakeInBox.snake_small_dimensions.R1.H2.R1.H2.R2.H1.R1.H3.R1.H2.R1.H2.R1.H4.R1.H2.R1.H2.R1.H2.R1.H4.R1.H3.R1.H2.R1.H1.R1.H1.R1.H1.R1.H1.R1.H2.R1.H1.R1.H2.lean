import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2326814 : Store4 := (node (node (node (node (node (lf 1204357) (lf 16846135515) (lf 1204357) (lf 1204357)) (node (lf 14966595743) (lf 132507057823949) (lf 14966595743) (lf 14966595743)) (node (lf 132503030849709) (lf 3440961) (lf 132503030849709) (lf 132503030849709)) (node (lf 1859779) (lf 13087703092) (lf 1859779) (lf 1859779))) (node (node (lf 1237127) (lf 15772459235) (lf 1237127) (lf 1237127)) (node (lf 55528894341157) (lf 9445818464107210014896) (lf 55528894341157) (lf 55528894341157)) (node (lf 12550824083) (lf 3252619) (lf 12550824083) (lf 12550824083)) (node (lf 1044949476249747652) (lf 1884342) (lf 1044949476249747652) (lf 1044949476249747652))) (node (node (lf 647215) (lf 1071984270166999238) (lf 647215) (lf 647215)) (node (lf 100617059377319) (lf 208915598770268) (lf 100617059377319) (lf 100617059377319)) (node (lf 101717107974313) (lf 16912539772) (lf 101717107974313) (lf 101717107974313)) (node (lf 5167947789) (lf 16913072252) (lf 5167947789) (lf 5167947789))) (node (node (lf 100615985504407) (lf 16846266603) (lf 100615985504407) (lf 100615985504407)) (node (lf 11068532859376786243596) (lf 1148555359906676926) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 140200551866543) (lf 2080920) (lf 140200551866543) (lf 140200551866543)) (lf 1728659))) (node (node (node (lf 1335431) (lf 16980353243) (lf 1335431) (lf 1335431)) (node (lf 4362346525) (lf 8855504637150434525356) (lf 4362346525) (lf 4362346525)) (node (lf 97318390276241) (lf 3227973) (lf 97318390276241) (lf 97318390276241)) (node (lf 112713432342661) (lf 125356405981236) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 92918464454789) (lf 195720318328900) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517413499043) (lf 2056403) (lf 99517413499043) (lf 99517413499043)) (node (lf 101167217918116) (lf 3416479) (lf 101167217918116) (lf 101167217918116)) (node (lf 1044949476249747592) (lf 14362869824) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 927837191354318982) (lf 1071983720075411622) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 127005875364007) (lf 141304224653533) (lf 127005875364007) (lf 127005875364007)) (node (lf 101717107875993) (lf 12080840756) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832738501) (lf 16107823216) (lf 14832738501) (lf 14832738501))) (node (node (lf 118209782145171) (lf 9224444023324234498218) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819243183) (lf 141304224686273) (lf 12819243183) (lf 12819243183)) (node (lf 7084410014100092207262) (lf 15436316700) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 14765670596))) (node (node (node (lf 873787397950718084) (lf 16980353181) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532131) (lf 140203907735783) (lf 11208532131) (lf 11208532131)) (node (lf 132503030800529) (lf 3514795) (lf 132503030800529) (lf 132503030800529)) (node (lf 15369609413) (lf 17047126068) (lf 15369609413) (lf 15369609413))) (node (node (lf 92919001391241) (lf 1062977070778040516) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229469349) (lf 1728691) (lf 125906229469349) (lf 125906229469349)) (node (lf 12349513892) (lf 12080701492) (lf 12349513892) (lf 12349513892)) (node (lf 876623) (lf 1753283) (lf 876623) (lf 876623))) (node (node (lf 11879456905) (lf 132506789404873) (lf 11879456905) (lf 11879456905)) (node (lf 128104447385737) (lf 141304358985951) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115288604825) (lf 1638552) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827023) (lf 16107880560) (lf 1827023) (lf 1827023))) (node (node (lf 101165338640520) (lf 62129722662957) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819226791) (lf 3211535) (lf 12819226791) (lf 12819226791)) (node (lf 175926222913568) (lf 13423149096) (lf 175926222913568) (lf 175926222913568)) (lf 1802436))) (node (node (node (lf 11074117765) (lf 1004422578034032798) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 1657386792662171728) (lf 12013887651) (lf 12013887651)) (node (lf 12148170899) (lf 3408241) (lf 12148170899) (lf 12148170899)) (node (lf 127008023060679) (lf 1491023) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 7379454313395251101828) (lf 131407277777123) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229436549) (lf 16980599003) (lf 125906229436549) (lf 125906229436549)) (node (lf 828762948696850582) (lf 1695879) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1925325) (lf 1638479) (lf 1925325) (lf 1925325))) (node (node (lf 7674638256168252833928) (lf 132506789159081) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8560118009301034123400) (lf 1153061709118554334) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691372703) (lf 15302066276) (lf 106115691372703) (lf 106115691372703)) (node (lf 132505178579089) (lf 138554572243056) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 10478164982626875817996) (lf 139104396091627) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 62125695672361) (lf 3391797) (lf 62125695672361) (lf 62125695672361)) (node (lf 565315) (lf 12215222316) (lf 565315) (lf 565315)) (lf 999917328870719638)))) (node (node (node (node (lf 1335429) (lf 1810525) (lf 1335429) (lf 1335429)) (node (lf 12819095703) (lf 139104396091597) (lf 12819095703) (lf 12819095703)) (node (lf 106114751783081) (lf 3473729) (lf 106114751783081) (lf 106114751783081)) (node (lf 1613893) (lf 13423247412) (lf 1613893) (lf 1613893))) (node (node (lf 1368199) (lf 15369789603) (lf 1368199) (lf 1368199)) (node (lf 95119098552483) (lf 9445818464107209818288) (lf 95119098552483) (lf 95119098552483)) (node (lf 6863008549520194945170) (lf 3449251) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 936859236700815496) (lf 16107618416) (lf 936859236700815496) (lf 936859236700815496))) (node (node (lf 9961593105864873607174) (lf 1071984270166999206) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127005338443943) (lf 25502392428) (lf 127005338443943) (lf 127005338443943)) (node (lf 101717107974297) (lf 10470227996) (lf 101717107974297) (lf 101717107974297)) (node (lf 14027432133) (lf 2080968) (lf 14027432133) (lf 14027432133))) (node (node (lf 118208171548823) (lf 16040943843) (lf 118208171548823) (lf 118208171548823)) (node (lf 1062946280693907596) (lf 141304359002353) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 140200551866527) (lf 12215091228) (lf 140200551866527) (lf 140200551866527)) (lf 14698602707))) (node (node (node (lf 1335443) (lf 14832853149) (lf 1335443) (lf 1335443)) (node (lf 106113677910169) (lf 9298240007368015970476) (lf 106113677910169) (lf 106113677910169)) (node (lf 132504104607917) (lf 3195211) (lf 132504104607917) (lf 132504104607917)) (node (lf 15369576645) (lf 15436513332) (lf 15369576645) (lf 15369576645))) (node (node (lf 110510650499205) (lf 195720318328868) (lf 110510650499205) (lf 110510650499205)) (node (lf 125906229436579) (lf 2056371) (lf 125906229436579) (lf 125906229436579)) (node (lf 12349513906) (lf 3441021) (lf 12349513906) (lf 12349513906)) (node (lf 1044949476249731208) (lf 125357211287616) (lf 1044949476249731208) (lf 1044949476249731208))) (node (node (lf 5435957257) (lf 132506789404901) (lf 5435957257) (lf 5435957257)) (node (lf 6715398561535624495238) (lf 140754468946156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115288703145) (lf 1491096) (lf 106115288703145) (lf 106115288703145)) (node (lf 15906480325) (lf 2080975) (lf 15906480325) (lf 15906480325))) (node (node (lf 118209782210711) (lf 1941613) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040468655) (lf 141304157569216) (lf 16040468655) (lf 16040468655)) (node (lf 1581121) (lf 98967321215016) (lf 1581121) (lf 1581121)) (lf 1802450))) (node (node (node (lf 4630585349) (lf 1135028616763637916) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 140203773485287) (lf 15235063971) (lf 15235063971)) (node (lf 132504104607889) (lf 3391845) (lf 132504104607889) (lf 132504104607889)) (node (lf 13758931077) (lf 12886392896) (lf 13758931077) (lf 13758931077))) (node (node (lf 110511187435657) (lf 1062977070778040484) (lf 110511187435657) (lf 110511187435657)) (node (lf 125905424130181) (lf 137454121795762) (lf 125905424130181) (lf 125905424130181)) (node (lf 105015642742935) (lf 1491079) (lf 105015642742935) (lf 105015642742935)) (node (lf 12175328519692063703106) (lf 16107724912) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 14026940553) (lf 132506789404841) (lf 14026940553) (lf 14026940553)) (node (lf 6789194545579406164104) (lf 140204578824415) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 864792845495992488) (lf 1245263) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1958095) (lf 16913186940) (lf 1958095) (lf 1958095))) (node (node (lf 101165808427144) (lf 68727060930605) (lf 101165808427144) (lf 101165808427144)) (node (lf 16040452263) (lf 3391773) (lf 16040452263) (lf 16040452263)) (node (lf 1153027620231119024) (lf 14362673192) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 122060220809414))) (node (node (node (lf 13221798021) (lf 761937) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 1657386792662171696) (lf 1351717) (lf 1351717)) (node (lf 12282388643) (lf 3441009) (lf 12282388643) (lf 12282388643)) (node (lf 7896134315035445444742) (lf 1695926) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 24740957921293) (lf 128108608643239) (lf 24740957921293) (lf 24740957921293)) (node (lf 8412490009117514285188) (lf 17114816747) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 855785096552431766) (lf 1753095) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1794243) (lf 1753288) (lf 1794243) (lf 1794243))) (node (node (lf 945853788618670227) (lf 1080992018976014504) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 837765199746654370) (lf 1153061709118554302) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 140200686117047) (lf 1884312) (lf 140200686117047) (lf 140200686117047)) (lf 132505178546321)) (node (node (lf 121506572230797) (lf 139104127639781) (lf 121506572230797) (lf 121506572230797)) (node (lf 62126769446957) (lf 3424565) (lf 62126769446957) (lf 62126769446957)) (node (lf 1614019) (lf 14362705964) (lf 1614019) (lf 1614019)) (lf 6241869851)))) (node (node (node (node (lf 1597573) (lf 6241869853) (lf 1597573) (lf 1597573)) (node (lf 14966579351) (lf 139104127590605) (lf 14966579351) (lf 14966579351)) (node (lf 132503030849705) (lf 3506497) (lf 132503030849705) (lf 132503030849705)) (node (lf 1459208065340948484) (lf 13893009460) (lf 1459208065340948484) (lf 1459208065340948484))) (node (node (lf 1630343) (lf 15772475619) (lf 1630343) (lf 1630343)) (node (lf 99517145063587) (lf 9445818464106941382832) (lf 99517145063587) (lf 99517145063587)) (node (lf 1482805) (lf 3219847) (lf 1482805) (lf 1482805)) (node (lf 8560226109437932765320) (lf 16912924796) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 1433745) (lf 1044962122311188646) (lf 1433745) (lf 1433745)) (node (lf 127005875314855) (lf 25502392412) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115288719529) (lf 11275534376) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832771277) (lf 1753167) (lf 14832771277) (lf 14832771277))) (node (node (lf 118209782161559) (lf 16040943787) (lf 118209782161559) (lf 118209782161559)) (node (lf 1062946280693858444) (lf 141304359002305) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 140200551833775) (lf 13423050780) (lf 140200551833775) (lf 140200551833775)) (lf 14430134419))) (node (node (node (lf 1597587) (lf 16980353229) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 1957999) (lf 106113677893785) (lf 106113677893785)) (node (lf 132503030833297) (lf 3244363) (lf 132503030833297) (lf 132503030833297)) (node (lf 13490495621) (lf 131953475846196) (lf 13490495621) (lf 13490495621))) (node (node (lf 92919001325701) (lf 195719848296484) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119098552453) (lf 1859795) (lf 95119098552453) (lf 95119098552453)) (node (lf 101167217918116) (lf 3473789) (lf 101167217918116) (lf 101167217918116)) (node (lf 647245) (lf 1638595) (lf 647245) (lf 647245))) (node (node (lf 9731940489) (lf 128108608659657) (lf 9731940489) (lf 9731940489)) (node (lf 1384489) (lf 140754468946140) (lf 1384489) (lf 1384489)) (node (lf 106115288703129) (lf 12886147136) (lf 106115288703129) (lf 106115288703129)) (node (lf 15906611405) (lf 15302574180) (lf 15906611405) (lf 15906611405))) (node (node (lf 828750302635278472) (lf 59930565189677) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11745452199) (lf 3449251) (lf 11745452199) (lf 11745452199)) (node (lf 175926223028272) (lf 12215189544) (lf 175926223028272) (lf 175926223028272)) (lf 1720516))) (node (node (node (lf 11074084997) (lf 140202699612375) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 140203773452463) (lf 11476983971) (lf 11476983971)) (node (lf 12282405043) (lf 3424613) (lf 12282405043) (lf 12282405043)) (node (lf 15369543813) (lf 1597622) (lf 15369543813) (lf 15369543813))) (node (node (lf 110512261243017) (lf 1044961022799544484) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413499013) (lf 17114833147) (lf 99517413499013) (lf 99517413499013)) (node (lf 855785096552530086) (lf 1597575) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1679555) (lf 16913031292) (lf 1679555) (lf 1679555))) (node (node (lf 11879587985) (lf 128108608430249) (lf 11879587985) (lf 11879587985)) (node (lf 8560118009301034123428) (lf 140204578693311) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1564735) (lf 1695896) (lf 1564735) (lf 1564735)) (node (lf 1712209) (lf 2080982) (lf 1712209) (lf 1712209))) (node (node (lf 87421711769747) (lf 68726792429613) (lf 87421711769747) (lf 87421711769747)) (node (lf 1450033) (lf 3424553) (lf 1450033) (lf 1450033)) (node (lf 1153027620231119008) (lf 15436415016) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 122060220809366))) (node (node (node (lf 73735) (lf 1585318752055590944) (lf 73735) (lf 73735)) (node (lf 55528357437477) (lf 1657386792527724592) (lf 55528357437477) (lf 55528357437477)) (node (lf 12282388627) (lf 3457393) (lf 12282388627) (lf 12282388627)) (node (lf 8486430125394151096454) (lf 1753270) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 647185) (lf 131407143526567) (lf 647185) (lf 647185)) (node (lf 100616656707747) (lf 17114816731) (lf 100616656707747) (lf 100616656707747)) (node (lf 855784546461073558) (lf 1753223) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925315) (lf 15302459492) (lf 1925315) (lf 1925315))) (node (node (lf 100615582834835) (lf 16040960235) (lf 100615582834835) (lf 100615582834835)) (node (lf 1053937981860438178) (lf 1153061709118423230) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 140200686117039) (lf 16107372656) (lf 140200686117039) (lf 140200686117039)) (lf 1761491)) (node (node (lf 10805829783) (lf 139104127639725) (lf 10805829783) (lf 10805829783)) (node (lf 62126769446953) (lf 3473717) (lf 62126769446953) (lf 62126769446953)) (node (lf 1630403) (lf 12215287860) (lf 1630403) (lf 1630403)) (lf 6376087579)))) (node (node (node (node (lf 1204359) (lf 8389369885) (lf 1204359) (lf 1204359)) (node (lf 14966841503) (lf 139104127393965) (lf 14966841503) (lf 14966841503)) (node (lf 132504104607919) (lf 3195205) (lf 132504104607919) (lf 132504104607919)) (node (lf 13758963909) (lf 14362771508) (lf 13758963909) (lf 13758963909))) (node (node (lf 1188959098322862084) (lf 15504007331) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125905424130211) (lf 2056419) (lf 125905424130211) (lf 125905424130211)) (node (lf 20669964324) (lf 3391869) (lf 20669964324) (lf 20669964324)) (node (lf 1044945627757707400) (lf 2080950) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 1433759) (lf 1071984270166769830) (lf 1433759) (lf 1433759)) (node (lf 127005875298467) (lf 208915598770268) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115288719513) (lf 11543969836) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906513101) (lf 1753295) (lf 15906513101) (lf 15906513101))) (node (node (lf 100615985488019) (lf 15772442795) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 141304358904001) (lf 11879702695) (lf 11879702695)) (node (lf 140200551833759) (lf 14362574876) (lf 140200551833759) (lf 140200551833759)) (lf 14698569875))) (node (node (node (lf 1597603) (lf 14832738461) (lf 1597603) (lf 1597603)) (node (lf 106113677861009) (lf 132507192090855) (lf 106113677861009) (lf 106113677861009)) (node (lf 106114751733905) (lf 3490145) (lf 106114751733905) (lf 106114751733905)) (node (lf 125907571875973) (lf 138550545711156) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 110512261111941) (lf 1603340847750348836) (lf 110512261111941) (lf 110512261111941)) (node (lf 99517145063557) (lf 1859763) (lf 99517145063557) (lf 99517145063557)) (node (lf 12148162724) (lf 1245319) (lf 12148162724) (lf 12148162724)) (node (lf 745551) (lf 1753155) (lf 745551) (lf 745551))) (node (node (lf 10805715081) (lf 128108608659625) (lf 10805715081) (lf 10805715081)) (node (lf 1333091880732491784) (lf 139105000063196) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 101716973658265) (lf 1597592) (lf 101716973658265) (lf 101716973658265)) (node (lf 1695943) (lf 1884374) (lf 1695943) (lf 1695943))) (node (node (lf 101165808427158) (lf 68727060930661) (lf 101165808427158) (lf 101165808427158)) (node (lf 16040452267) (lf 3211529) (lf 16040452267) (lf 16040452267)) (node (lf 175926223028256) (lf 105564391079976) (lf 175926223028256) (lf 175926223028256)) (lf 14765670596))) (node (node (node (lf 13221568645) (lf 140202699579551) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 1974385) (lf 12013854883) (lf 12013854883)) (node (lf 12148170915) (lf 3457381) (lf 12148170915) (lf 12148170915)) (node (lf 8412634141899923931268) (lf 1638582) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 6198790635083801870468) (lf 1062975421309026468) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229502117) (lf 16980599019) (lf 125906229502117) (lf 125906229502117)) (node (lf 855785096552530070) (lf 1638535) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1794253) (lf 2080963) (lf 1794253) (lf 1794253))) (node (node (lf 14027202705) (lf 128108474212521) (lf 14027202705) (lf 14027202705)) (node (lf 8560118005452542083208) (lf 140203773386943) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691372719) (lf 1753240) (lf 106115691372719) (lf 106115691372719)) (node (lf 114912724066449) (lf 15436906596) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 1286173) (lf 59930162339885) (lf 1286173) (lf 1286173)) (node (lf 35737416605737) (lf 3391789) (lf 35737416605737) (lf 35737416605737)) (node (lf 1153027619828400288) (lf 98967589650476) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 118211594469526))) (node (node (node (lf 1122439) (lf 15504023779) (lf 1122439) (lf 1122439)) (node (lf 55528894308389) (lf 9445818464107210014928) (lf 55528894308389) (lf 55528894308389)) (node (lf 12550824099) (lf 3482023) (lf 12550824099) (lf 12550824099)) (node (lf 8486466157489704943750) (lf 15302312036) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 647199) (lf 131407143297191) (lf 647199) (lf 647199)) (node (lf 127004935774371) (lf 2072701) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115288719541) (lf 16107233392) (lf 106115288719541) (lf 106115288719541)) (node (lf 1053962173398220994) (lf 16107765872) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 118207768879251) (lf 15906726115) (lf 118207768879251) (lf 118207768879251)) (node (lf 1417261) (lf 1153061708313116862) (lf 1417261) (lf 1417261)) (node (lf 140200686117023) (lf 16912679036) (lf 140200686117023) (lf 140200686117023)) (lf 1794259)) (node (node (lf 12819112095) (lf 139104396091621) (lf 12819112095) (lf 12819112095)) (node (lf 97318524526761) (lf 3408193) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728707) (lf 105565196386356) (lf 1728707) (lf 1728707)) (lf 14967087323)))))
set_option maxRecDepth 524288 in
private def p2326814 : Prog := (q (q (ReplayFast.packedGroup 6 0x62c2164471815602e40f0817e812b025406543c780ba04e21cdc11506ab050c09541cf8736073c1aa81d3078d11be0a08115025511b61c5809f07ad0446088816c88d70be40b64469850e09f40074467859607341664465861608aa231c195065d071e15281c7054111860f581dd07390c7e08b831e88bf006c0f64437848e0904153822707fa10dc065445d828e04da22dc40f0647062c191441580460094123407f88ae01fa059c24f016510261268414815b0424056428f84a20a3a13fc27f08110ec613d83b0866b089419a419f804a067a077c02501dd1166057812c803f013c00f433780a600da087c27d059500a60878028815b02b40144317849e0cda0cdc025033507e60f2806903f1020e09c808302690b1e0f08229056204b2114c0a5015e05fa0e4c1ed03d6060c1018229062e0b1a0cbc1ed03d607240cb44578042008c09c4455823204b206ac0d5002a036211ac11b0469114e1d480fb06f511460cc81a6889f046c0be40d781aa014406b430d823a0c32059c21f0166029c0be8244889b09540cc824683c70af40f14129815604a2225c119089305340954123801e003400281bf02460e52215c18d0855111e0a8810f0206056402480610275111602e8070886f0a540ae82da880f0524203440585c61012204c24b08110a3e147822507f1105610f842701e60fe2075c437087a1052040c15b02ea05cc04080ea84cb092c132443d85220b6404382da866709bc199408180fa020421e81368887046c063813c83d307740f44441844a0aca00bc1ed002e01c221fc18d03d91076138829a87df0ae410482cc866f087c12240cf819e05c2181c2b103d507460a1835682230744181410582220412199c33704510bbe19881c906650b0e0a38159026a04dc064841c84db09b41a041d380ca0fc200ec013003a009c0e982ee85330b0c1f78298884b09bc04f83e585860f9409340f381e6032a1e4c06903ca100a0f3c1e702320aca1dac251044e031c121431f82320c7a119c21f049a08ca0f1c1e305650ece08a813f02b604d21d8c27f050a00461e4800f000a003400843ad822a04fc095439582fe06041594385816a04c21c0c1d105f90dbe15b827b059d0be617c8126869f0be40b7431d870a0c721a0c09d04550cfe1cd800f000a003418f433984560cde1b7829a8127024c159431d801e0034002831c853b03e414e433585260902199c2a903d5088611082b2839707340e581ee86630aa40f6432f856207ba008c33f00210ca61a08328864b0cbc192431f86660c7a18ec33106390c1e19e830684330cdc10c419f839e067a0dfc339037d05f6012817c8337073c0cd40ef839e03ba0dfc335037d003e00781be800b00140df400d801a06fa008c3b300210ca61da8010864b0d3c008431f872a004218ec38100210c1e1d8801084330eb400841bb837600420bec17d002105fe0bf8010836b06d4008417b82f600420c0c1810021074e192830683a30c7c18e40c1829203020cfc17d033d061608b8328804f05e40c2401d803a009a075c1d301d500e60e88424803f007c01c4037803e00da065c0230195065e0bd8196833b074410c419b82fa066a077c17d0339037607780dc87f30664120432d83320cb2014c02901a5043602a83f8820304340808048887b0aac16e4201840207fc16e443b868a027c1ac4439812e0aca21bc25105220a92060c137026a0184060443580ca01ba1fac1c9038b07140d0415982b2055c0244321821e0fd20b3c16502ce012202cc03100b1099610f843081bb099406e430986420c22219c03501b110c61488240885f052c098442d83ba07b2078c21103d501fe09c813701e201fa215c1ed056204ba1f1c12d056207b2196c035034d0c5e1968316879709bc1614187856a061c1e142f5818a04d2067c0cf07c60bd2186c069027106ce18681b2876f01940fb41fd80ca04da0c3c2b5076e0f2c0fe82b70552061a11ac0bd0269063e0c782348833087c12784188853019409c4427843e066412682448837082420d4425810201540244423843e062c1268234884302cc0ca8234883f078c0f9441d80c2012220dc1df03d110660538232820b041402442fb831607b20c3c2fb030d101615a8404830f061c0f444178226041c024441583b60122075c05501d601221b4c34306d20d9c1b1836508270774208c0650805067e0cf825503350f8611683e1024d103e0c5823086230b941884163833207e20b0c16102c60122206c211081707740f5421d855a07aa0fec2b7057206fa0fdc1fd03f60872060c0c10091102610f8230865302a409742f386520bca203c0c501ad101614882da880706640fb440183c207b2196c31f06590ffe0c5823487fb056c16d43fb82ae04ea1fcc0e900ff01fc02443f783160c8c11a43f5820601221b7c31906270ca41894129822e04a2191c2ad03d90bde19482f685f30be417f431583c2016a185c32306290bc60a6814f06dd010e02181b305e20c9418543f383ba060c0f64311856a0b2a187c311061d0fc60ee81f687df0c9c18c43ed823204aa1f5c1dd03e50fa60a7813087cf028409343e585da0caa193c329064d002e000800b01750f8e191830087c30bf41efc31f062d0bee104820d037d0bb617682fa85f30ca417c43dd84a6031406c41bd837a00421edc18b03d1) (ReplayFast.packedGroup 6 0x53c07740f384de1192036c14509110166127806c8013002402c40c18292030202dc11d00b50256076809480eb045418f406b804201ac0244067801a001423d405b80ce01d402d40f181f61072077c2a7044e11641ca40a5814a02bc19240eb850e0b3a06cc18b084611c40f64091848a090404880f28167117c0cb40a38286045402783d48143031412780b3080d027e01a818b04ae069a04bc38b070e01941f88199070501fe1d4804f80ca01c4037804f00fd0206158844f076d016605180d301fe0424024402f81ee05c2014c2b70881008e1138456802b005400d81a480330e1c00bc017079e0e841ad8019029201940e980ef006a01c200cc01706ea00641eb812508da005c08683ce8033005c1d0835b079e07740e982fb01dd005e0758023018a006401780650292005a011c0d900330284040831706ae0f4c1b98149018a025c0ad848d046a008c09a805d00c2120c22382af055603c4183808f0052067c1ed83cd00320a34137805903aa0a6204bc08106e60d5c1d4809f06ae02041b98149062e025c246802307a2018424180310209028605080eb862e0e741a5808106da0e5c0cc803504aa0cb419a81a903860cfc10a841e81430c5c0178165005e028403280eb0292031400bc30d02720ac408d806503a6005c0be40f1855e11a424040eb81420366017808103ba10441b840a1805e0afc040831707520dcc07583d1012e027e0aa83bb018a052401a8255080e036404d80f508d5025e0408373018a052418b848d004604d411a805d00c20abc1838483033e11a4056828d079a114c1bd827101420ce2017c31701020d141ab802f06a1020604080f1019a0c5c04f839d074a049c1cf8425012d049e1f28396813f027c078831702b6051c0118127062e03c40ad809f028e008c09d82ab05760af422e8135081e017406381b503260cc209dc08107a603c418b83db084a07141e6412780ca0f0c21a409f810203c4066831706ae0d7c04f8359084a0d4421b835c813f0f941a84097874610dc1cb408181e20c5c04081f10276025c1cf809f024e0bf41ef822b04d60c4204bc317019a025c1cb413b862e03c417282b502b601940a383fd08ba04ec158823f076d05960ad8147004605920f8c081062e03c417282b50696056c1d882dd08ce0686002800f07b9020618b80f105ca0ad41ce835702b6051c011808082df0aec15e800e81e3068407883ab013e0ea4086c3f307c103c60f881a101e204340fa839f02de0e920fac413077a0f040b7c09f03e904360f881a101e20c5c100839f013e10340938369021a0bb404480fd060205bc19b83a28403104c100836901120c8418b83bd077e027c202812702aa0d3a100c077081a0d920f8c1a1079a027c0f883d303eb049c1f082ed03060cac10182c483e3027c18b812707c20bb40c1830103e20d9c044810d02de03f40aa840507a1025e10f8199081209342138335012e02440f18233050a003a0d0c0f1062e06841d481f5072506860d080f1062e07d4239839683eb0774245821f00ca074c0fa844f05660aec16882d50401068618b81a104ca09fc1f283d2834306841e981c587ca0eea0d0c0fd0776108c0c5809b03e204341b340f183420d2c1ab831703ba03c41ae829706a201a41488199051e0ed412883eb064a10c410a818d000a071410e429787f60d5a078c35703ba0d34066843b052e03f417c810d01e20d0a0d0c35106ae03340d043fb88060d421e1c147090e03241fd431787aa0d841d381dd08220f0a036c149018a01b418b844f027112360a480c50275122e0ca81ec888f031422342dd857a0b72100c1ed03d608040c84489818a111c06c4487811e022c0244485857a085416c43dd801a0c92031c06f00e6018c0188048820b04141ee4483818a05240608049055e0a7e14a819e83e308440f84057853e015c1504457818e0912060c45702ce030217cc34506be0d742128358821b022417c406d805a0524062813b02720354086806c88d3093c210444d805a01c216ec21505b9067e124819f048510561298291048d0b4e14982250491059617282b50101035615780c5048a0354227402f818a07741e4819904aa113423481f3048a0cd410a82d3055e089c1ca802f000903ae1298291082a0e741e980c5056a0b8c2028247087a05940cd810501d51206062844f062d11fe0f282b2889f047422743b185760ec2207c005001a003c18343db873a0f6c1e84191832a06440df800d001e05ea1edc2e705220ff21d8c29307f909fe0c5821f049a09fc20783d10762077410483da88fb088c159443785ce06641488251086d09960cd83cf04ca0f4219bc155080906860ee818b049a06640d381a1087e0cda23dc00f04310f96126821f0846103c04d826b07c911a6010802503ed020604083fc80470084011813a86430c841de4203840607c2190c0fd013e0be20e7c1cf064111460e78468888f073c2234123839e048a075c1cf01d50b0e0e782c2820b073c0824005839e0012006c1cf0019003e0e7800e82b3073c0ac410d839e04320b3c1cf02cd05860e781608183073c0604101839e040203fc1cf00fd105e0e784168093073c024402f805e06242284479805606240eb81aa80a7014c02b80d8868309c41a04363874a08441b142f985f205c223bc0af026111d60a6806e88e7)) (q (ReplayFast.packedGroup 6 0x13603e826f00d500de00b834906c20d5c00a834504160c940ac834d0332031c03e81c9051a008c0e9835900a600d408a80fd064e02b40328037009a01441e5835f03c6024a056c35903060ccc035c35f056a0082032c36106ae066406381c903ee08ac00b8349022a068c032822100d6075c0f181a080cb0b5c01e405380f60512027c053009e0c92029c20b06ad013e1ab8199009e0724156843e809f013c1b08357033208ac0c981f700ca059c16b8053083e0682029c02b06ae06640294065802e0d2408a813d00d600ac0f181a100a7075c0c481a2809f005c1a4836106ae066411581150382071415681f7009e0c94029813d00d6051c10a84790341014e0cc82d703e5013e03481f905ae04f200ac199022a0504062804f03aa0194029830d01ae0054192400980120df2041c12504f209740e480f3038502060078005001a05f203ec1f1030101c60da81bb042501be085803480cb059c09a406181ba036c07681c280af08440d482a101f2015a00fc06f003e01c202ec0c301a5016e15381250596119c14440598186055a019c14d0066017201ac03506f10106020810c80ab01540b94035802e00d2027c1d5017d00d61a38377022a050c027837a8063005c1a4402d822a050c02783d2801300240a4802d018a10a2016c00900ca05242268080801300b408d80bd00120dec1ea8149010608d402c83cd00da0ea408281f107a203ec030402d877600b4018818d02f500c61ea8149023a03040188444805b00d401683d104b20eea016c06d005a114c1bd83a900b20f340a480c502c2016c03e806101de0062030c155033e0a3408880f080b703141578115033e0e1c14683e7070203c2016c3d5029203140b08009055e046c02d8307015a059c0248061045d00261ea814902c200b40608083015a0024183403587760f5401a80c10562047408d843f060d00d601a8149018a014c0d5405980b20eea016c02d00620c1c08d80c0811f07fc0ce406d829201b40628231011e034c0168031041e047408d8218811f08c40a4808f0062034406a820e811f05240bb808f00e505de10782b1023a046c0744059806a01620b4c1e102fd02fe0f880bf02d1028608c847e80bb08ec039405980b2017405040f38332096a073c26f01e60cac16040a386c2005c1d380a30721029e08a82b2807b07740a34027804e0c2401e404385fe0c4c116403d807a06ca020c2b705720644198403f814e039a01ec1b1035e06b4020803f007a010c1cc81dd0772089c1a9417583a6116a0a3c19903e502be057842e827306dc09c40a7828e029a0b4c199038105960a6838482c304741e3412d822a05040964159818e0eca036c1d5006a01b2082c14902ca041401a819a82af0544219410d82020aca074c10d03d9029e0ab808b01f1021e0cc80a680af0b6c16c82a100ae021c0b080e902ce05a20abc0e702e6055c11d40e7828e05d40bb811302b101f60a4823880ab05d4073807d00aa0122010c1dd0565004610682090021006e010801a821b008408640ef804203ba06cc02101b108f601082c684630084118423b8042121a031c02100c50416010810480db00840364059804201620e7c021039d08a60108228841f0084107417b804205ea0c0c021030106ee01081ba837b00840de417f804205fa0dac02103690566010815882cf00840b341618042058207cc021082d00e601080388093008402440e381f20a6a02dc05b01c5069e0d380e282cb059407140ef81de038a11cc2f501c5036606c80e28143028407140918122038a119c41301c500a601480e28463111c07140d581aa038a082c10501c508be24680e284570b4c07140238046038a036c06d01c5016602c80e2833f067c071416382c6038a113c41101c508961fc80e28443110c071421f8812038a10ec28f01c5084621e80e2841f0b0c071420b8792038a101c41901c5080621180e283fb100c07140c98192038a061c0c301c502fe05f80e2818f031c07141998332038a0fbc29501c507d614980e283e3089c07140c5818a038a0f2c25301c5076e12780e283ab095407141d3849a038a0e8c25101c5072612480e2838b091c07141c38486038a0e0c24501c506fe12080e283530a4407141938472038a0b7c23d01c505b611d80e2824b08940714101843e038a012c24b01c50086012802107e20cf207ac03500e5038e07180170715038e07183a081cb09cc14e40e387360d6a053c1e500be07da04fc12504ae027c21080a702f9038613b80e1038208ba05dc1dd039102a60ed82a4812702a422880e480f70c2c1a04009817a002202dc0c3053d006e05c801a800f0454003812a803702ac0bf4007800e102c0e84007841e082c10883ad022a0e6c097846f013605bc0ee809300360004003805b001a01a415d819304420c5415980bb00f6097c131826701c603d408082eb05b605542008183069a05b417f8313045a0f5a00dc115041e04bc0b781dd01260e6c00d832482df0e6c1ab401b822a04bc00d842c812705bc04941a7884602ac05c817c83270aec2204171822a04fc09a4139832204e20b2c0c50829051618d80f081ff06fc00680fe80870f141d7833b008502c605883e8827704540a181fc82730a04118412783c2065a092c25707ed043600d817a821300d4016819681ff0014007839481df) (q (ReplayFast.packedGroup 6 0xd4401d802d005e011401f801502d200040e5826100ad00060538000808f118c0004045812a0002021c08b000101060228000802b0054000403f809a000201ec041000100ee0ba80008073076c000403582020002019c203000100be0e98000805b0804000401b80360002015c48b000100a60c88000804f0dbc000402584f60002011c285000100760008101046e017c0c8401386fa0e5c008c0d90001002e0588000800f0df400380230001001e1ab801d000e0d42004c0010202009405f80ab010206fc01082b3033607840d340078002074c04a821e800b066404840018012000401880eb000a00b40088351000e0d7402780df040e002a008c06900ea1122005c12f0136039a002c00100160014004802b06bd00160c3800901720004233803507de0012005c0970002002405c803507de061c03580170639001e05f806f015100060758001000e00ec0138009005e0e9406e835e800f001c1df800706ba009c00580eb04ea002401980ba800f009c004801106a200240138011072e001c1dd4011817a02fc05480f9020e034406a80850072030c23a83568017000406680270012002c1ec80b9030e0b2c16683ef01e2004402a80d701460344064819d03ba020c06d80ca8017002403e8028800300041a28009004e00040b582f1001604ac0748130800f030409d4001805e0004003835103aa0d5c01e819903ba031c0f583f500ed001e00480270296001c11e83bb016604240238073039e017411d40078296075407a823b02060162000c009004e001c004802702d603bc00080270012052c009402f804e002405c818705960b3403e81cd00b60154078805101ae028c06880c9011e02840108117037a02bc0658082804f005c0758009005e00fc1c7803b071a0d240138092807f02e40c3807d071a09c403d831b01c60a3405b837c8077027403d80e70636086c072402f802e00241a4836b00da024a014c3c1017e02f40e880a901f2044c068804905de02d2013c0bd007d004e04680f48013004c004801706920076013801d06960294062830d06ad009e0a0834a8013004c00b8009029e08f4013843f00ea04aa013c14f047a03b40cb400f88360cbc07f4005801e001200ec12d0695004e0098345002e021c1b5401381d601fc01480f7013a00b4044802f019e0bfc182804305e60bdc189830f00260384136801d004e00ec025820503f601e2016c02d00620afc02980038736000a029c36308c100360068348805300b400cc031015a061c03580630736019400c82cf041200141cb804f037a0464014401980a60064164809e8033018c03583ef0009003600c80f301250016002800d00e1021e1cd836c805b021c1af8097005a0e9204bc017071d021e043800300620e6c043c34b006203ac04b806500c60e741cb843f010e01c204bc275017500c60498031002e025a079c233070501fe1a6839301e604540a1807e81e7005c1bf40f18596119c12e805081df0bc409840bb81760e72054c0bd03a202a40e3804881d703ac00b838881d30ac408b80e880ab030402a40ed829e11da075c35907360e7a05bc0c101ad012605f8049010202da06fc11702320c9205ac0bf01ad017e06980b500be072206ec0c102760f4a05bc0bf017a035a02cc0590475000600080b303ba08a41b940018002049a024c0d101920122053c101014d020615380b7016a02040df407d85d2061c05f80d70146034406480c101f2012406e82cd059607fc13c800501020034007807d037e07240f280ca81bb0a0c0ec82a281b707c421c4067841a019a054c1d101510236046836881470b6405140d785b6028a06ac2df0145034e0fa80a281a3057c05140c982ba028a063c2150145030e10b80a28183056c05140bf8352028a05ec2e7014502e617280a2816f0af405140b58576028a041c27b0105009e0bc8026809b0404026408b8646022a056c003069501ae106806a80ab04fc08a817100aa04da055c1b9027101961588064813f07ac1818064812b088c05583fe80170534005405f812a09a200fc05f003d01de03b82128127005c1be4033822a00cc107408b8316100404f4045822e11f2019c045006501c60bf8036809f013c215406580c604bc0278168806b0adc032400b80161152015c02b0069018606f806080b7037c02d406b81d600d2034c1650069019608780348017037c0054063830a00d202bc0df0515014e13e803480a3037c144404f816a00d2023c151008e022c031403782f607b2011c14d089604a4011819502f500ae0a68385030a112c1944023829a0f8c00d81ec800f0d140a583ed014a10ba001c36106ae000c1ae800706be0d440d482e3090a0ad40e8821d00ae0a0c0d04007802e0d241ab82bf06c2001c01181f106a207740fe840b00d210fc038402386c2000c1ae81a906ae0d440e882248007000c1a84015816e00d2001c35706c2066400a8003009e032401b82a7055a04940b7816d00a2085c10a8049000a00ac0c4802280a3058c09982e0806f00dc00b834906ae0454010404d8172074c0c74037802a000c02780c906c20d5c0cc82a905760af40028189006e085c024802b03ae068a01bc14706ad008e0eb81a4802b005c1a4836106ae00541a28199022a082c192807d02b2008c06381c9069a074c14680fd06b2013414d80370631) (ReplayFast.packedGroup 3 0x1000600c2000c001015a001404980110016066c003800900ce02b40058007001200a40c381ef001e078400d8023003900260c3803503be08240f3803d0082011c0dd4007806a009402f40058002061c01a81dd005600140508041006d00160568001006a003400281dd0056061c01080070012004c00a820d024600940698269002e017c04c8153003e05f200bc035007200cc030401583d2009c0144013823e048410c4005815a010c002400d8412102a002c035005e0014016400980320002003c017000d000600b8013001a04541aa81150012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2326814 : (runProg 5 (evenMask 217) (s2326814,get4 s2326814 0) p2326814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h44 h48 h52 h58 h59 h60 h64 h74 h94 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2326814 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z2310 101),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),Z2791,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1212,Z3616,Z1212,Z1212⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4021,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2519 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,Z2907,Z882,Z882⟩,⟨(R u121 Z1280 121),Z3854,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1865 u108 108),(R (R Z4045 u27 27) u51 51),(R Z1865 u108 108),(R Z1865 u108 108)⟩⟩,⟨⟨(R u7 Z316 7),(R Z2641 u123 123),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z948,(R (R (R Z3179 u58 58) u61 61) u64 64),Z948,Z948⟩,⟨Z1422,Z3936,Z1422,Z1422⟩,⟨(R u37 Z1912 37),(R Z4112 u36 36),(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨Z525,(R u101 Z2734 101),Z525,Z525⟩,⟨(R Z1102 u30 30),(R Z3263 u123 123),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1594,(R (R Z3959 u12 12) u63 63),Z1594,Z1594⟩,(R u121 (R u106 Z2100 106) 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u106 Z2361 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 Z774 48),Z2802,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1220,Z3635,Z1220,Z1220⟩,⟨Z1751,Z4028,Z1751,Z1751⟩⟩,⟨⟨Z179,(R (R (R Z2562 u49 49) u52 52) u58 58),Z179,Z179⟩,⟨Z895,(R u121 Z2940 121),Z895,Z895⟩,⟨(R (R Z1336 u94 94) u122 122),Z3875,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z1869 u108 108),(R Z4071 u43 43),(R Z1869 u108 108),(R Z1869 u108 108)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z2646 u123 123),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z961,Z3198,Z961,Z961⟩,⟨Z1428,(R Z3942 u12 12),Z1428,Z1428⟩,⟨(R u101 Z1936 101),Z4125,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z535,Z2748,Z535,Z535⟩,⟨(R u71 Z1163 71),Z3305,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1600,(R Z3975 u51 51),Z1600,Z1600⟩,(R (R (R u106 Z2164 106) u108 108) u122 122)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u106 Z2374 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z840 65),Z2837,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1227,Z3763,Z1227,Z1227⟩,⟨(R u106 Z1755 106),(R Z4033 u63 63),(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨Z184,(R Z2588 u122 122),Z184,Z184⟩,⟨Z905,(R u121 Z2944 121),Z905,Z905⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z3904,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u37 Z1880 37),(R Z4088 u43 43),(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩,⟨⟨(R u71 Z366 71),Z2679,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1012,Z3240,Z1012,Z1012⟩,⟨Z1437,(R (R Z3948 u12 12) u36 36),Z1437,Z1437⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z4143 u43 43),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z2766,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R u71 Z1172 71),Z3384,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3987 u36 36),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2430 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R (R Z2880 u52 52) u64 64),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z1271 121),Z3827,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1799,(R Z4039 u27 27),Z1799,Z1799⟩⟩,⟨⟨Z190,Z2621,Z190,Z190⟩,⟨Z910,(R u121 Z3137 121),Z910,Z910⟩,⟨(R Z1391 u123 123),Z3920,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u101 Z1892 101),(R Z4103 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z386,Z2692,Z386,Z386⟩,⟨Z1021,(R Z3258 u123 123),Z1021,Z1021⟩,⟨Z1585,(R Z3954 u12 12),Z1585,Z1585⟩,⟨Z2053,Z4163,Z2053,Z2053⟩⟩,⟨⟨(R Z676 u30 30),Z2781,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1195,Z3564,Z1195,Z1195⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4000 u27 27),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2222 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2329,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),Z2793,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1213,Z3617,Z1213,Z1213⟩,⟨Z1712,(R Z4022 u36 36),Z1712,Z1712⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2523 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z891,Z2909,Z891,Z891⟩,⟨Z1282,Z3861,Z1282,Z1282⟩,⟨(R Z1866 u108 108),(R Z4046 u27 27),(R Z1866 u108 108),(R Z1866 u108 108)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z2642 u123 123),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z950,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z950,Z950⟩,⟨Z1423,(R Z3939 u12 12),Z1423,Z1423⟩,⟨(R u101 Z1932 101),(R (R Z4113 u36 36) u63 63),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z526,(R u101 Z2738 101),Z526,Z526⟩,⟨(R Z1126 u94 94),Z3292,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1595,(R Z3963 u27 27),Z1595,Z1595⟩,(R u121 Z2102 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u106 Z2362 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z790,Z2803,Z790,Z790⟩,⟨Z1223,Z3663,Z1223,Z1223⟩,⟨(R u106 Z1752 106),(R Z4029 u51 51),(R u106 Z1752 106),(R u106 Z1752 106)⟩⟩,⟨⟨Z180,(R (R (R Z2563 u49 49) u52 52) u58 58),Z180,Z180⟩,⟨Z899,(R u121 Z2941 121),Z899,Z899⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z3876,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R Z1870 u108 108),Z4073,(R Z1870 u108 108),(R Z1870 u108 108)⟩⟩,⟨⟨(R u7 Z341 7),Z2674,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z964,(R (R Z3206 u94 94) u122 122),Z964,Z964⟩,⟨Z1431,(R (R Z3943 u12 12) u27 27),Z1431,Z1431⟩,⟨(R u101 Z1937 101),(R Z4131 u63 63),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z538,Z2753,Z538,Z538⟩,⟨(R u71 Z1165 71),(R (R Z3316 u112 112) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1606,Z3981,Z1606,Z1606⟩,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2379 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z2843,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1228,Z3776,Z1228,Z1228⟩,⟨(R u106 Z1756 106),(R Z4035 u27 27),(R u106 Z1756 106),(R u106 Z1756 106)⟩⟩,⟨⟨Z185,(R Z2589 u122 122),Z185,Z185⟩,⟨Z906,(R (R (R u121 Z2945 121) u122 122) u123 123),Z906,Z906⟩,⟨Z1384,(R Z3906 u27 27),Z1384,Z1384⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4096,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u71 Z367 71),Z2680,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1017,Z3251,Z1017,Z1017⟩,⟨(R Z1442 u124 124),(R Z3949 u12 12),(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z4145 u43 43),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z2768,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R u71 Z1174 71),Z3452,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1654 u94 94),(R Z3991 u43 43),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R Z2217 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u48 (R u44 Z2446 44) 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,(R (R Z2881 u52 52) u64 64),Z864,Z864⟩,⟨(R u121 Z1276 121),Z3828,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1813,(R Z4040 u27 27),Z1813,Z1813⟩⟩,⟨⟨Z261,Z2624,Z261,Z261⟩,⟨Z913,(R u121 Z3142 121),Z913,Z913⟩,⟨(R Z1392 u123 123),(R Z3923 u43 43),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u101 Z1898 101),(R (R Z4106 u36 36) u43 43),(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R Z436 u74 74),(R Z2699 u124 124),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1070 u69 69),(R Z3259 u123 123),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1586,(R (R Z3955 u12 12) u51 51),Z1586,Z1586⟩,Z2056⟩,⟨⟨Z687,Z2784,Z687,Z687⟩,⟨Z1197,Z3566,Z1197,Z1197⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4009 u43 43),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u37 Z2285 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u48 Z2333 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),Z2796,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1215,Z3618,Z1215,Z1215⟩,⟨(R (R Z1734 u36 36) u42 42),Z4024,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2525 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z2910,Z892,Z892⟩,⟨Z1288,Z3868,Z1288,Z1288⟩,⟨Z1867,(R Z4048 u27 27),Z1867,Z1867⟩⟩,⟨⟨(R u71 Z321 71),(R Z2644 u123 123),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z952,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z952,Z952⟩,⟨Z1425,(R Z3940 u12 12),Z1425,Z1425⟩,⟨(R u101 Z1933 101),(R Z4116 u43 43),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z529,(R u101 Z2742 101),Z529,Z529⟩,⟨(R Z1128 u94 94),Z3294,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1597,(R Z3968 u36 36),Z1597,Z1597⟩,(R u121 Z2106 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u106 Z2372 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,Z2806,Z796,Z796⟩,⟨Z1224,Z3665,Z1224,Z1224⟩,⟨(R u106 Z1753 106),Z4030,(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩,⟨⟨Z181,(R (R (R Z2565 u49 49) u52 52) u58 58),Z181,Z181⟩,⟨Z902,(R u121 Z2942 121),Z902,Z902⟩,⟨(R (R Z1338 u74 74) u122 122),Z3877,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u37 Z1873 37),(R Z4080 u36 36),(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R u71 Z361 71),Z2676,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z970,(R (R Z3207 u94 94) u122 122),Z970,Z970⟩,⟨Z1432,(R Z3945 u12 12),Z1432,Z1432⟩,⟨(R u101 Z1939 101),(R Z4141 u43 43),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R Z593 u74 74),Z2760,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u71 Z1167 71),Z3333,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3982 u27 27),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2420,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z2850,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z1265 121),Z3778,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z1758 106),(R Z4037 u27 27),(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩,⟨⟨Z187,(R Z2591 u122 122),Z187,Z187⟩,⟨Z907,(R u121 Z3132 121),Z907,Z907⟩,⟨(R Z1389 u123 123),Z3914,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u101 Z1890 101),Z4100,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R u71 Z368 71),Z2683,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1018,Z3253,Z1018,Z1018⟩,⟨Z1553,(R Z3950 u12 12),Z1553,Z1553⟩,⟨Z2011,(R (R Z4146 u43 43) u63 63),Z2011,Z2011⟩⟩,⟨⟨Z626,Z2771,Z626,Z626⟩,⟨Z1182,Z3510,Z1182,Z1182⟩,⟨(R Z1655 u94 94),(R Z3994 u51 51),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R Z2219 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u48 Z2459 48) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z877,(R (R Z2885 u52 52) u64 64),Z877,Z877⟩,⟨(R u121 Z1277 121),Z3829,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1814,(R (R Z4042 u27 27) u43 43),Z1814,Z1814⟩⟩,⟨⟨(R u7 Z306 7),Z2633,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z945,(R u121 Z3143 121),Z945,Z945⟩,⟨(R Z1393 u123 123),(R Z3924 u43 43),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u101 Z1899 101),(R Z4108 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩,⟨⟨Z522,(R u101 Z2729 101),Z522,Z522⟩,⟨(R Z1072 u69 69),(R Z3260 u123 123),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1588,(R Z3956 u12 12),Z1588,Z1588⟩,(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨(R u71 Z736 71),Z2788,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1200,Z3568,Z1200,Z1200⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4017 u27 27),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u37 Z2291 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u48 Z2345 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z751 71),Z2799,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1217,Z3633,Z1217,Z1217⟩,⟨(R u106 Z1749 106),(R Z4026 u43 43),(R u106 Z1749 106),(R u106 Z1749 106)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u121 Z2529 121),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z894,(R u121 Z2939 121),Z894,Z894⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z3874,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z1868 u108 108),(R (R Z4049 u27 27) u63 63),(R Z1868 u108 108),(R Z1868 u108 108)⟩⟩,⟨⟨(R u71 Z330 71),(R Z2645 u123 123),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z958,(R (R (R Z3184 u30 30) u58 58) u64 64),Z958,Z958⟩,⟨Z1426,(R Z3941 u12 12),Z1426,Z1426⟩,⟨(R u101 Z1934 101),(R Z4117 u43 43),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z531,(R u101 Z2745 101),Z531,Z531⟩,⟨(R u71 Z1161 71),Z3299,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1598,(R Z3972 u43 43),Z1598,Z1598⟩,(R u121 Z2109 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u106 Z2373 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z801,Z2833,Z801,Z801⟩,⟨Z1225,Z3762,Z1225,Z1225⟩,⟨Z1754,Z4032,Z1754,Z1754⟩⟩,⟨⟨Z183,(R (R Z2567 u52 52) u58 58),Z183,Z183⟩,⟨Z904,(R u121 Z2943 121),Z904,Z904⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z3896 u12 12),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u37 Z1879 37),(R Z4087 u43 43),(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R u71 Z365 71),Z2677,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z3209 u94 94) u122 122),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1434,(R Z3947 u12 12),Z1434,Z1434⟩,⟨(R u101 (R u71 Z1997 71) 101),(R (R Z4142 u43 43) u51 51),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z2764,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R u71 Z1171 71),Z3352,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3984,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R u106 (R Z2168 u74 74) 106) u122 122)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z2859,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z1270 121),Z3780,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1761,(R (R Z4038 u27 27) u36 36),Z1761,Z1761⟩⟩,⟨⟨Z188,(R Z2592 u122 122),Z188,Z188⟩,⟨Z908,(R u121 Z3136 121),Z908,Z908⟩,⟨(R Z1390 u123 123),(R Z3916 u36 36),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u101 Z1891 101),(R Z4102 u63 63),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u71 Z370 71),Z2689,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1020,Z3257,Z1020,Z1020⟩,⟨Z1584,(R (R Z3952 u12 12) u43 43),Z1584,Z1584⟩,⟨Z2050,(R Z4153 u51 51),Z2050,Z2050⟩⟩,⟨⟨Z652,Z2772,Z652,Z652⟩,⟨Z1193,Z3528,Z1193,Z1193⟩,⟨(R Z1658 u94 94),Z3999,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R Z2220 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2516 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z879,Z2906,Z879,Z879⟩,⟨(R u121 Z1279 121),Z3830,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1817,(R Z4044 u27 27),Z1817,Z1817⟩⟩,⟨⟨(R u7 Z315 7),Z2639,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z947,Z3158,Z947,Z947⟩,⟨Z1421,Z3932,Z1421,Z1421⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4110 u36 36),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z523,(R u101 Z2732 101),Z523,Z523⟩,⟨Z1076,(R Z3262 u123 123),Z1076,Z1076⟩,⟨Z1589,(R Z3958 u12 12),Z1589,Z1589⟩,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨(R u71 Z739 71),Z2790,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1209,Z3615,Z1209,Z1209⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4019,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 Z2304 101)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2326814 ok2326814)
