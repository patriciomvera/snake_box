import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469531676) (lf 155653) (lf 155653)) (lf 3288719399) (lf 1531274456545771540) (lf 16980582593)) (node (node (lf 5436088337) (lf 12214362166) (lf 5436088337) (lf 5436088337)) (lf 3691405335) (lf 121510733455517) (lf 3408169)) (node (node (lf 10404369013426501148690) (lf 14227767375) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8523358239) (lf 7449960491) (lf 3473751)) (node (lf 29140078338053) (lf 745549) (lf 1657386792527724592) (lf 3506559))) (node (node (node (lf 73735) (lf 105564391079976) (lf 73735) (lf 73735)) (lf 35737416605737) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 29139004497941) (lf 123157785346106) (lf 29139004497941) (lf 29139004497941)) (lf 136902151184567) (lf 105785658223678075989245982) (lf 3473717)) (node (node (lf 6375596059) (lf 138552693194836) (lf 6375596059) (lf 6375596059)) (lf 811075) (lf 68727060930605) (lf 3514795)) (node (lf 88859811120685952352403462) (lf 6241755205) (lf 137455463973042) (lf 12886007872))) (node (node (node (lf 92919001391241) (lf 105564659515436) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766697) (lf 119311307448473) (lf 3326223)) (node (node (lf 47830433718291) (lf 13422362691) (lf 47830433718291) (lf 47830433718291)) (lf 11585104749883086422042) (lf 6913040483) (lf 3522881)) (node (node (lf 53330676293661) (lf 131956697071716) (lf 53330676293661) (lf 53330676293661)) (lf 125908377215173) (lf 139104396091565) (lf 3457387)) (node (lf 828759099802173576) (lf 1695943) (lf 8389615707) (lf 15435874311))) (node (node (node (lf 385031) (lf 105565196386356) (lf 385031) (lf 385031)) (lf 12282405043) (lf 53332555817045) (lf 3391773)) (node (node (lf 10330320810210796666888) (lf 2031683) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139101174472885) (lf 1876164) (lf 3260747)) (node (lf 2617548835) (lf 40136939708425) (lf 69826438291503) (lf 3252619)) (node (lf 1417261) (lf 1728595) (lf 1711436586065690716) (lf 109961363914776)))) (node (node (node (node (lf 548899) (lf 116558702215196) (lf 548899) (lf 548899)) (lf 385063) (lf 119311307530437) (lf 1144052860462170336)) (node (node (lf 14026940553) (lf 116560447045686) (lf 14026940553) (lf 14026940553)) (lf 828762948696850582) (lf 9298167940976811344076) (lf 3195179)) (node (node (lf 1286173) (lf 15301640271) (lf 1286173) (lf 1286173)) (lf 8523276335) (lf 16040943787) (lf 3490139)) (node (lf 88255274414891845003001860) (lf 12175328519692063703106) (lf 1007699) (lf 10469212167))) (node (node (node (lf 1122439) (lf 11274936360) (lf 1122439) (lf 1122439)) (lf 62126769446957) (lf 9076770979996205891734) (lf 3178761)) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (lf 106115288703145) (lf 9371954918371161129118) (lf 3408183)) (node (node (lf 10671579287) (lf 126458199326806) (lf 10671579287) (lf 10671579287)) (lf 1613893) (lf 59930162339885) (lf 3424613)) (node (lf 1035923583082487942) (lf 6241755149) (lf 16712130743) (lf 13422362631))) (node (node (node (lf 900803498022609030) (lf 11543371820) (lf 900803498022609030) (lf 900803498022609030)) (lf 106114751733905) (lf 136903761928345) (lf 3227927)) (node (node (lf 84023517546408279781031942) (lf 14227767363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1126003273486385306) (lf 6913024035) (lf 3211591)) (node (node (lf 53330676293649) (lf 131956831289446) (lf 53330676293649) (lf 53330676293649)) (lf 1026937276964839618) (lf 130307497500845) (lf 3285391)) (node (lf 101166882300040) (lf 53331750395977) (lf 8523833403) (lf 2031623))) (node (node (node (lf 1302663) (lf 12080242740) (lf 1302663) (lf 1302663)) (lf 1387137825643986964) (lf 68725718605853) (lf 3178785)) (node (node (lf 1261025489527668744) (lf 17046683715) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139100905906333) (lf 1612349146651181126) (lf 3211601)) (node (lf 87650737709102135901454371) (lf 12101424440460528091144) (lf 140203773485287) (lf 3375485)) (node (lf 59926672416805) (lf 6107619411) (lf 2089087) (lf 125354526933016)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 16040452267) (lf 990910679573217428) (lf 3187075)) (node (node (lf 82814444134824463330082835) (lf 126456051843126) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1107986675685179542) (lf 69825498701915) (lf 3391789)) (node (node (lf 10478164982626875768844) (lf 16912449615) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1581121) (lf 62129722712109) (lf 3277151)) (node (lf 30239724216359) (lf 1794243) (lf 679987) (lf 11543085063))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 62125695639569) (lf 136903762043093) (lf 3195149)) (node (node (lf 99516339658901) (lf 117660629778496) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280857) (lf 53332689952801) (lf 3277119)) (node (node (lf 35736342749213) (lf 139652339056726) (lf 35736342749213) (lf 35736342749213)) (lf 46734143692805) (lf 110016824868412175078228012) (lf 3359079)) (node (lf 22542605918217) (lf 14832738501) (lf 16577781975) (lf 14227767303))) (node (node (node (lf 9887797121270329483268) (lf 125355869110316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8855301943827497287824) (lf 6107586587) (lf 3424537)) (node (node (lf 819742003801809030) (lf 15033172035) (lf 819742003801809030) (lf 819742003801809030)) (lf 103916399665325) (lf 1603340847750594628) (lf 3408201)) (node (node (lf 106113677910169) (lf 138554572243056) (lf 106113677910169) (lf 106113677910169)) (lf 98531217785703672605851654) (lf 9298240007367613317292) (lf 3441009)) (node (lf 58827831861283) (lf 53331750363153) (lf 16980598971) (lf 17046683655))) (node (node (node (lf 1140957193) (lf 125356405981236) (lf 1140957193) (lf 1140957193)) (lf 1387137825643986964) (lf 68725987057741) (lf 3506467)) (node (node (lf 7969714099905612644488) (lf 117661166649416) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362559543) (lf 135255904018630) (lf 3391829)) (node (lf 29140078338083) (lf 972891882211819716) (lf 62129856946257) (lf 3473789)) (node (lf 11068532859376786292748) (lf 14698586323) (lf 17114833145) (lf 138548666662936)))) (node (node (node (node (lf 2483134469) (lf 139648446742556) (lf 2483134469) (lf 2483134469)) (lf 62125695688749) (lf 1761367) (lf 3285391)) (node (node (lf 46730922074131) (lf 139650191573046) (lf 46730922074131) (lf 46730922074131)) (lf 101717107974297) (lf 69825364451415) (lf 3178801)) (node (node (lf 8117414157133615939724) (lf 125358553464916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1597507) (lf 68727060930661) (lf 3408225)) (node (lf 56628540203047) (lf 5436448837) (lf 2023603) (lf 12214255623))) (node (node (node (lf 40133852274697) (lf 138549740404776) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783085) (lf 119311441666201) (lf 3211535)) (node (node (lf 98966516727957) (lf 131954281152576) (lf 98966516727957) (lf 98966516727957)) (lf 136901614182553) (lf 1585320401457250336) (lf 3408193)) (node (node (lf 35736342732825) (lf 16644833376) (lf 35736342732825) (lf 35736342732825)) (lf 97926090784102505085681668) (lf 139104396091621) (lf 3506535)) (node (lf 10920688686960707141640) (lf 647239) (lf 136905708208312) (lf 15033171975))) (node (node (node (lf 139271) (lf 138550008840236) (lf 139271) (lf 139271)) (lf 3557187619) (lf 14967070875) (lf 3195163)) (node (node (lf 13745439023113) (lf 15435874371) (lf 13745439023113) (lf 13745439023113)) (lf 139100906021037) (lf 1603340847750348836) (lf 3539273)) (node (node (lf 106113677893777) (lf 139654889193596) (lf 106113677893777) (lf 106113677893777)) (lf 8486430125394151096454) (lf 69826572574823) (lf 3539313)) (node (lf 10994736881380318601250) (lf 101553901283135817486237712) (lf 2072701) (lf 98966247473176))) (node (node (node (lf 2214731785) (lf 138550545711156) (lf 2214731785) (lf 2214731785)) (lf 101167217918100) (lf 68725718556701) (lf 3227943)) (node (node (lf 1269787) (lf 131954818023496) (lf 1269787) (lf 1269787)) (lf 4362526767) (lf 1108016365720617126) (lf 3539285)) (node (lf 55528357437477) (lf 972891882211819656) (lf 1657386792662171728) (lf 3383707)) (node (lf 130304812916909) (lf 51132995625029) (lf 17114734817) (lf 98966515908636))))) (node (node (node (node (node (lf 286725) (lf 13087506460) (lf 286725) (lf 286725)) (lf 401455) (lf 1531270608053633044) (lf 16712081633)) (node (node (lf 5436219409) (lf 13087719478) (lf 5436219409) (lf 5436219409)) (lf 3691307031) (lf 123709890928797) (lf 3424553)) (node (node (lf 102815008792731) (lf 14228774996) (lf 102815008792731) (lf 102815008792731)) (lf 8523309111) (lf 109412288176133265261609002) (lf 3490135)) (node (lf 55528894341157) (lf 745551) (lf 16175194349) (lf 3539327))) (node (node (node (lf 188423) (lf 11274838056) (lf 188423) (lf 188423)) (lf 26941055115281) (lf 9076798002144061571270) (lf 3482023)) (node (node (lf 46731190542357) (lf 16644522042) (lf 46731190542357) (lf 46731190542357)) (lf 101717107875993) (lf 140202833862871) (lf 3506485)) (node (node (lf 253975) (lf 139652204838996) (lf 253975) (lf 253975)) (lf 1614019) (lf 62129722466349) (lf 3539297)) (node (lf 100617059377319) (lf 7315497029) (lf 17114800375) (lf 1597447))) (node (node (node (lf 110511187435657) (lf 11543273516) (lf 110511187435657) (lf 110511187435657)) (lf 132503030833321) (lf 136903762026649) (lf 3457297)) (node (node (lf 30238650343447) (lf 13423370312) (lf 30238650343447) (lf 30238650343447)) (lf 846779546229620890) (lf 7181475939) (lf 3547567)) (node (node (lf 35736342700049) (lf 16644866148) (lf 35736342700049) (lf 35736342700049)) (lf 125908377247941) (lf 132507057627309) (lf 3195245)) (node (lf 101166882300070) (lf 1827023) (lf 8389615675) (lf 15436144742))) (node (node (node (lf 647199) (lf 12080144436) (lf 647199) (lf 647199)) (lf 12550840499) (lf 68725987057755) (lf 3440925)) (node (node (lf 1261025489527685140) (lf 2031811) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115557073053) (lf 15839568068) (lf 3293515)) (node (lf 2885984291) (lf 44535120453641) (lf 110620845065368920025317422) (lf 3449251)) (node (lf 26941055131685) (lf 5839167571) (lf 208915598770268) (lf 10201194520)))) (node (node (node (node (lf 9518817198302440767492) (lf 117658213859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 909359) (lf 121510599237781) (lf 1144052859925168320)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1107986675685277862) (lf 9298167940976811278492) (lf 3244331)) (node (node (lf 51129237020685) (lf 15435874383) (lf 51129237020685) (lf 51129237020685)) (lf 8523276319) (lf 1941613) (lf 3277149)) (node (lf 1368103) (lf 1679555) (lf 1007667) (lf 10470088732))) (node (node (node (lf 1237127) (lf 116559507521576) (lf 1237127) (lf 1237127)) (lf 62125695672337) (lf 9076798002144061472918) (lf 3227913)) (node (node (lf 29139004465157) (lf 109964048269376) (lf 29139004465157) (lf 29139004465157)) (lf 136902151184565) (lf 1843297) (lf 3473719)) (node (node (lf 14966579355) (lf 131955757547606) (lf 14966579355) (lf 14966579355)) (lf 46734412161093) (lf 68726792233005) (lf 3457381)) (node (lf 1035927981531652230) (lf 7315496973) (lf 17114783975) (lf 13422878792))) (node (node (node (lf 24740957921293) (lf 116559775957036) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607913) (lf 9150593986187843240136) (lf 3277079)) (node (node (lf 100615985504407) (lf 14228676692) (lf 100615985504407) (lf 100615985504407)) (lf 1126002723126591642) (lf 7181459491) (lf 3227975)) (node (node (lf 87045020344130017658339344) (lf 138553901154406) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1630279) (lf 139104127393965) (lf 3309935)) (node (lf 1400875) (lf 62127843418185) (lf 8255135803) (lf 2031751))) (node (node (node (lf 1433735) (lf 116560312827956) (lf 1433735) (lf 1433735)) (lf 169328347856932) (lf 53332555767885) (lf 3277089)) (node (node (lf 119307280507029) (lf 17047249022) (lf 119307280507029) (lf 119307280507029)) (lf 9298023808194401697964) (lf 1612349146651181094) (lf 3342673)) (node (lf 24741763391523) (lf 1477220814650114056) (lf 8855513644349823500462) (lf 3391869)) (node (lf 59926672416781) (lf 5839151123) (lf 8523735135) (lf 126454038577176)))) (node (node (node (node (lf 2483101701) (lf 131951865233436) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 972894631594852500) (lf 3195139)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (lf 1107986125593821334) (lf 69825498701911) (lf 3440941)) (node (node (lf 88521223397517) (lf 17046683727) (lf 88521223397517) (lf 88521223397517)) (lf 4362477601) (lf 68726792478821) (lf 3318163)) (node (lf 56628003282983) (lf 1925315) (lf 1666398938913718322) (lf 11543830572))) (node (node (node (lf 22541666164741) (lf 126455112319016) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446929) (lf 119311441764505) (lf 3244301)) (node (node (lf 117108525703317) (lf 123158187999296) (lf 117108525703317) (lf 117108525703317)) (lf 106115288604825) (lf 1585320401457348688) (lf 3326271)) (node (node (lf 35736342749209) (lf 125359358771296) (lf 35736342749209) (lf 35736342749209)) (lf 55530236715013) (lf 139104127639781) (lf 3408231)) (node (lf 26940786647049) (lf 15906480325) (lf 16577781943) (lf 14228185172))) (node (node (node (lf 9887797121271134789636) (lf 126455380754476) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1466419) (lf 104576584825608357357961242) (lf 3473689)) (node (node (lf 963857191877664902) (lf 15033983072) (lf 963857191877664902) (lf 963857191877664902)) (lf 103916399665309) (lf 1603340847750594596) (lf 3424585)) (node (node (lf 88521223381137) (lf 139654083887216) (lf 88521223381137) (lf 88521223381137)) (lf 98531217821735768159698950) (lf 1957999) (lf 3457393)) (node (lf 10994520702001000833058) (lf 62127843385361) (lf 17114816699) (lf 17046757502))) (node (node (node (lf 2214731789) (lf 126455917625396) (lf 2214731789) (lf 2214731789)) (lf 169328347742228) (lf 53332555702301) (lf 3178789)) (node (node (lf 7969822186296669536392) (lf 123158724870216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4362559535) (lf 135255904018598) (lf 3424597)) (node (lf 55528894275619) (lf 7969930299079227113608) (lf 62129856946225) (lf 3506557)) (node (lf 11068532857727317475340) (lf 14698602707) (lf 17114800369) (lf 139648178307096)))) (node (node (node (node (lf 4630618117) (lf 94569274638376) (lf 4630618117) (lf 4630618117)) (lf 35737416622121) (lf 1540282755446358086) (lf 3326211)) (node (node (lf 29139004465171) (lf 105565599039546) (lf 29139004465171) (lf 29139004465171)) (lf 136901614297269) (lf 69825364418591) (lf 3375413)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (lf 565315) (lf 62129722662989) (lf 3440993)) (node (lf 88858040197222780681601030) (lf 6241787981) (lf 2056403) (lf 12214919222))) (node (node (node (lf 40134926016521) (lf 139649252048936) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849709) (lf 136903762043033) (lf 3244303)) (node (node (lf 116558702772373) (lf 16644571200) (lf 116558702772373) (lf 116558702772373)) (lf 7084382990303170461848) (lf 1585320401323032608) (lf 3440961)) (node (node (lf 53328528777241) (lf 138553498501216) (lf 53328528777241) (lf 53328528777241)) (lf 97926681079912863791333380) (lf 132507057823949) (lf 3539303)) (node (lf 1333088032240467976) (lf 778319) (lf 2056315) (lf 15033491552))) (node (node (node (lf 253969) (lf 139649520484396) (lf 253969) (lf 253969)) (lf 3557187603) (lf 14698569883) (lf 3277083)) (node (node (lf 18143619768329) (lf 15436636262) (lf 18143619768329) (lf 18143619768329)) (lf 139100906021021) (lf 15839568068) (lf 3162443)) (node (lf 123708011454617) (lf 8486466157489704943750) (lf 62129856897071) (lf 3359091)) (node (lf 102816082665643) (lf 123709085524113) (lf 1711436586065690716) (lf 100065759117336))) (node (node (node (lf 3288473609) (lf 139650057355316) (lf 3288473609) (lf 3288473609)) (lf 103366241173652) (lf 68725718491165) (lf 3309863)) (node (node (lf 32437539397651) (lf 16644636744) (lf 32437539397651) (lf 32437539397651)) (lf 4362526751) (lf 1925227) (lf 3359063)) (node (lf 29139809902597) (lf 972891882211803272) (lf 1657386792662171696) (lf 3408255)) (node (lf 846773498580123788) (lf 51132995624981) (lf 17114603713) (lf 100066027552796))))) (node (node (node (node (node (lf 548869) (lf 109961632350236) (lf 548869) (lf 548869)) (lf 7449485359) (lf 12544200348022960848916) (lf 16712081601)) (node (node (lf 82209907429036952849055752) (lf 109963377180726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1396146124410372118) (lf 139103053717661) (lf 3457321)) (node (node (lf 120409073885339) (lf 14362001487) (lf 120409073885339) (lf 120409073885339)) (lf 8523309103) (lf 16040960235) (lf 3539287)) (node (lf 55528894275589) (lf 876623) (lf 1085498367919390896) (lf 10200743943))) (node (node (node (lf 319495) (lf 13087604776) (lf 319495) (lf 319495)) (lf 62125695672361) (lf 8191327264458147414166) (lf 3514795)) (node (node (lf 29138736029701) (lf 138550948364346) (lf 29138736029701) (lf 29138736029701)) (lf 136901614297257) (lf 140202699612375) (lf 3522869)) (node (node (lf 778271) (lf 123159664394326) (lf 778271) (lf 778271)) (lf 1630403) (lf 68726792429645) (lf 3375461)) (node (lf 127005875314855) (lf 5167947789) (lf 16712130791) (lf 1105987))) (node (node (node (lf 110512261243017) (lf 13087637548) (lf 110512261243017) (lf 110512261243017)) (lf 106114751766673) (lf 136904298930377) (lf 3358995)) (node (node (lf 47830836387863) (lf 1597519) (lf 47830836387863) (lf 47830836387863)) (lf 1126003273486450858) (lf 6778806307) (lf 3178821)) (node (node (lf 53328528744465) (lf 138553766936676) (lf 53328528744465) (lf 53328528744465)) (lf 954875284611965122) (lf 139104127590605) (lf 3309933)) (node (lf 96768366002312) (lf 1958095) (lf 8523833451) (lf 16107044871))) (node (node (node (lf 9961593105864873607174) (lf 13087703092) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550856883) (lf 53332555816989) (lf 3490077)) (node (node (lf 1261021641035644936) (lf 16912449603) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103915996946589) (lf 15839568068) (lf 3342667)) (node (lf 6644080675) (lf 44535120437257) (lf 110621361578709332567638062) (lf 3187075)) (node (lf 59926672416811) (lf 6107603027) (lf 16980353213) (lf 116558433779736)))) (node (node (node (node (lf 1589382) (lf 123155772080156) (lf 1589382) (lf 1589382)) (lf 11879702695) (lf 119311307415701) (lf 1135043461647171776)) (node (node (lf 3422724115) (lf 123157516910646) (lf 3422724115) (lf 3422724115)) (lf 1107986675685277846) (lf 1826911) (lf 3309867)) (node (node (lf 10477894764999764770828) (lf 16107044943) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 11732417493144888000542) (lf 62129722712165) (lf 3162463)) (node (lf 30239321546787) (lf 1794253) (lf 811091) (lf 11274616839))) (node (node (node (lf 1368199) (lf 117659019165736) (lf 1368199) (lf 1368199)) (lf 35737416572945) (lf 123709622509781) (lf 3326217)) (node (node (lf 46732801187861) (lf 12885549120) (lf 46732801187861) (lf 46732801187861)) (lf 101716973658265) (lf 53332690051153) (lf 3522871)) (node (node (lf 14966579351) (lf 16644751446) (lf 14966579351) (lf 14966579351)) (lf 55530505183301) (lf 110016382146554406048989228) (lf 3506533)) (node (lf 1384489) (lf 14027432133) (lf 17114783959) (lf 1105999))) (node (node (node (lf 24740957888517) (lf 117659287601196) (lf 24740957888517) (lf 24740957888517)) (lf 132503030800529) (lf 6376104027) (lf 3375385)) (node (node (lf 118209782161559) (lf 14362001475) (lf 118209782161559) (lf 118209782161559)) (lf 106115557187765) (lf 1876069) (lf 3342663)) (node (node (lf 87046200935750735069642768) (lf 139653412798566) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 56630687899719) (lf 9298240007368016167084) (lf 3375473)) (node (lf 58827026571307) (lf 62128917192781) (lf 17114833147) (lf 16912449543))) (node (node (node (lf 927837191354318982) (lf 117659824472116) (lf 927837191354318982) (lf 927837191354318982)) (lf 169328347856916) (lf 68725987057749) (lf 3359011)) (node (node (lf 119307280507017) (lf 13422420040) (lf 119307280507017) (lf 119307280507017)) (lf 9298023808194401632412) (lf 1612345298024710182) (lf 3227987)) (node (lf 29139809902627) (lf 1477224663142154248) (lf 9372026984762365821102) (lf 3416479)) (node (lf 11068262641749675245580) (lf 102157552558725185994768402) (lf 1720444884832075870) (lf 131951596797976)))) (node (node (node (node (lf 4630585349) (lf 16644276252) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 990909030104334484) (lf 3227907)) (node (node (lf 15944596496403) (lf 16644489270) (lf 15944596496403) (lf 15944596496403)) (lf 106115288719541) (lf 53332690001951) (lf 3457325)) (node (node (lf 121508719730837) (lf 117661971955796) (lf 121508719730837) (lf 121508719730837)) (lf 175926222913568) (lf 59930565189677) (lf 3342687)) (node (lf 56628540153895) (lf 1925339) (lf 2056439) (lf 12080021511))) (node (node (node (lf 40133852209157) (lf 131952670539816) (lf 40133852209157) (lf 40133852209157)) (lf 91880723694654925561987088) (lf 136904298930391) (lf 3326221)) (node (node (lf 117110136316053) (lf 125357211287616) (lf 117110136316053) (lf 117110136316053)) (lf 136902151184553) (lf 1585320401457348640) (lf 3350935)) (node (node (lf 53328528793625) (lf 126458870415456) (lf 53328528793625) (lf 53328528793625)) (lf 55531042086981) (lf 130307900350637) (lf 3424615)) (node (lf 10920688686960707141640) (lf 15906611405) (lf 16577650871) (lf 14362001415))) (node (node (node (lf 95118293082253) (lf 131952938975276) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 14967087323) (lf 3490073)) (node (node (lf 1253401) (lf 15301640259) (lf 1253401) (lf 1253401)) (lf 139100906021045) (lf 1603336999258325028) (lf 3457353)) (node (node (lf 106113677893785) (lf 16913465468) (lf 106113677893785) (lf 106113677893785)) (lf 127008023060679) (lf 62129856929895) (lf 3482023)) (node (lf 10994736874783114616866) (lf 62128917192721) (lf 16846250171) (lf 85772107743256))) (node (node (node (lf 3288473613) (lf 131953475846196) (lf 3288473613) (lf 3288473613)) (lf 103366442524850) (lf 68725987057693) (lf 3227941)) (node (node (lf 7969822190145161576584) (lf 125357748158536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362559519) (lf 130857387475110) (lf 3473749)) (node (lf 29140078370853) (lf 936859236700815496) (lf 62129856716849) (lf 3539325)) (node (lf 11068532859376786243596) (lf 981902380739748034) (lf 17114800353) (lf 92369446043676)))) (node (node (node (node (lf 4630814725) (lf 98967321215016) (lf 4630814725) (lf 4630814725)) (lf 62125695688745) (lf 1540282755446358038) (lf 3350935)) (node (node (lf 46732801122323) (lf 13087752250) (lf 46732801122323) (lf 46732801122323)) (lf 106115288719529) (lf 105785658228184424664121374) (lf 3391797)) (node (node (lf 270367) (lf 131955623329876) (lf 270367) (lf 270367)) (lf 581699) (lf 62129722662957) (lf 3473761)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 2056371) (lf 12483354682))) (node (node (node (lf 40134926082057) (lf 98967589650476) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783081) (lf 136904298930389) (lf 3260687)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 9150449853405433594008) (lf 15101321437) (lf 3473729)) (node (node (lf 35736342732817) (lf 139653010145376) (lf 35736342732817) (lf 35736342732817)) (lf 97926681115943859833552900) (lf 132507057823917) (lf 3359083)) (node (lf 1333091880732508168) (lf 909391) (lf 8523849851) (lf 15301640199))) (node (node (node (lf 385041) (lf 100067638165556) (lf 385041) (lf 385041)) (lf 3691405347) (lf 9224371956933029675162) (lf 3326235)) (node (node (lf 18143619751945) (lf 16107044931) (lf 18143619751945) (lf 18143619751945)) (lf 106115557138605) (lf 1933541) (lf 3195211)) (node (lf 8265006124671624773776) (lf 1646665) (lf 69826572574767) (lf 3391859)) (node (lf 129205167038635) (lf 132505178546321) (lf 208915598884972) (lf 10201096216))) (node (node (node (lf 5435957257) (lf 102266795671606) (lf 5435957257) (lf 5435957257)) (lf 103366442524820) (lf 105180088500219139439820828) (lf 3326247)) (node (node (lf 50031738724379) (lf 138551887888456) (lf 50031738724379) (lf 50031738724379)) (lf 8523358263) (lf 7449976939) (lf 3408215)) (node (lf 55528894308389) (lf 647245) (lf 13577312605488510795824) (lf 3441023)) (node (lf 1062952877965025450) (lf 46734814781461) (lf 16980582641) (lf 102265050841116))))) (node (node (node (node (node (lf 548883) (lf 10469629980) (lf 548883) (lf 548883)) (lf 385067) (lf 1531274456545656852) (lf 16711950529)) (node (node (lf 11879456905) (lf 12214460470) (lf 11879456905) (lf 11879456905)) (lf 101717107859607) (lf 139103053652125) (lf 3522857)) (node (node (lf 119857371906203) (lf 15033172047) (lf 119857371906203) (lf 119857371906203)) (lf 8523309087) (lf 15906726059) (lf 3359067)) (node (lf 88255274378863047984037892) (lf 876611) (lf 1007715) (lf 10201653272))) (node (node (node (lf 581639) (lf 109962437656616) (lf 581639) (lf 581639)) (lf 35737416605713) (lf 9076798002144061571222) (lf 3547567)) (node (node (lf 46730922074117) (lf 12885450816) (lf 46730922074117) (lf 46730922074117)) (lf 136901614297241) (lf 8265145767599913156766) (lf 3359031)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 1728707) (lf 68726792429613) (lf 3391845)) (node (lf 819750800968704134) (lf 7315628109) (lf 16712130775) (lf 1597575))) (node (node (node (lf 756688309946753158) (lf 109962706092076) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030833297) (lf 136904298930329) (lf 3211543)) (node (node (lf 47832447000599) (lf 1695939) (lf 47832447000599) (lf 47832447000599)) (lf 1126003273486450842) (lf 7181492323) (lf 3227973)) (node (node (lf 53330676293657) (lf 139653278580836) (lf 53330676293657) (lf 53330676293657)) (lf 1026932878649893058) (lf 139104127590573) (lf 3211631)) (node (lf 101166412513416) (lf 1712209) (lf 8523833435) (lf 16107233392))) (node (node (node (lf 1187975) (lf 109963242962996) (lf 1187975) (lf 1187975)) (lf 1482805) (lf 68725718605909) (lf 3522845)) (node (node (lf 1261025489527685128) (lf 16913031292) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139100905971885) (lf 1892455) (lf 3178833)) (node (lf 6644097059) (lf 1477224663142154308) (lf 132507192090855) (lf 3219847)) (node (lf 26941055082509) (lf 5704933395) (lf 1139548160517701820) (lf 117657945423896)))) (node (node (node (node (lf 872488965) (lf 125354795368476) (lf 872488965) (lf 872488965)) (lf 11745452199) (lf 990910679573217476) (lf 3162371)) (node (node (lf 1812127763) (lf 125356540198966) (lf 1812127763) (lf 1812127763)) (lf 9076626847213796245654) (lf 53332690034775) (lf 3375405)) (node (node (lf 10478164982626875818004) (lf 2031695) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 11732696716321784971294) (lf 68727060930667) (lf 3211615)) (node (lf 56627600613411) (lf 1925325) (lf 811059) (lf 11275395112))) (node (node (node (lf 1630343) (lf 123156577386536) (lf 1630343) (lf 1630343)) (lf 62126769446953) (lf 119311441764553) (lf 3178765)) (node (node (lf 46732801122309) (lf 116561118134336) (lf 46732801122309) (lf 46732801122309)) (lf 136901614280873) (lf 53332690051105) (lf 3359035)) (node (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 55531042054213) (lf 110016824881924623630434348) (lf 3539301)) (node (lf 26940786663461) (lf 15906513101) (lf 17114783927) (lf 1695879))) (node (node (node (lf 9887797112474236461060) (lf 123156845821996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8855301943827497320592) (lf 6241869907) (lf 3408153)) (node (node (lf 118209782210711) (lf 14362894422) (lf 118209782210711) (lf 118209782210711)) (lf 106115557187757) (lf 59930162274341) (lf 3375433)) (node (node (lf 106113677910173) (lf 16644964464) (lf 106113677910173) (lf 106113677910173)) (lf 98530627489893313900199942) (lf 9298240007368015970476) (lf 3408241)) (node (lf 58826892337187) (lf 62128917192777) (lf 16980599019) (lf 16912539772))) (node (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (lf 1387137825643986964) (lf 53332555767837) (lf 3424547)) (node (node (lf 6789122479188201341064) (lf 116561655005256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9298023808193998979228) (lf 1612349146650951718) (lf 3375445)) (node (lf 55528088969251) (lf 1477224663142137864) (lf 1974385) (lf 3441021)) (node (lf 11068532859376786292772) (lf 14430150867) (lf 1148555360443678942) (lf 16644243480)))) (node (node (node (node (lf 1409392645) (lf 138548935098396) (lf 1409392645) (lf 1409392645)) (lf 35737416622125) (lf 990910679573102740) (lf 3252619)) (node (node (lf 29138736029715) (lf 138550679928886) (lf 29138736029715) (lf 29138736029715)) (lf 101717107974313) (lf 69825498701855) (lf 3522861)) (node (node (lf 8117414157133615939732) (lf 123159530176596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 869298094524989600) (lf 68726792478765) (lf 3375457)) (node (lf 56628540137507) (lf 1053962173398220994) (lf 2023635) (lf 12080701492))) (node (node (node (lf 22541666230281) (lf 16644374568) (lf 22541666230281) (lf 22541666230281)) (lf 91882494582086001678942224) (lf 136903762043081) (lf 3162383)) (node (node (lf 117110136348821) (lf 126456722931776) (lf 117110136348821) (lf 117110136348821)) (lf 136902151184537) (lf 12986944728738600452128) (lf 3375425)) (node (node (lf 53330676293663) (lf 131956428636256) (lf 53330676293663) (lf 53330676293663)) (lf 55531042021381) (lf 139104127639725) (lf 3457383)) (node (lf 1333091880732508196) (lf 663631) (lf 16711884985) (lf 14362402902))) (node (node (node (lf 112711552966797) (lf 16644407340) (lf 112711552966797) (lf 112711552966797)) (lf 3959857203) (lf 14832853203) (lf 3522841)) (node (node (lf 18143619768341) (lf 15302418532) (lf 18143619768341) (lf 18143619768341)) (lf 103916399599773) (lf 13134568224772871192612) (lf 3490121)) (node (node (lf 123705863938201) (lf 17047683198) (lf 123705863938201) (lf 123705863938201)) (lf 7896134315035445444742) (lf 69826572574827) (lf 3506545)) (node (lf 10994736881380318609451) (lf 101553310987325458780586000) (lf 16846119099) (lf 92369177608216))) (node (node (node (lf 5435957261) (lf 16644472884) (lf 5435957261) (lf 5435957261)) (lf 846777897163571348) (lf 68725718556749) (lf 3211559)) (node (node (lf 7969822190145161560200) (lf 126457259802696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8523358267) (lf 135255433986214) (lf 3490133)) (node (lf 24741763391493) (lf 972888033719779464) (lf 62129722499121) (lf 3359103)) (node (lf 97318390292621) (lf 1744981) (lf 17114800321) (lf 94568469331996)))) (node (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 1540278906820018198) (lf 3416479)) (node (node (lf 15944596496389) (lf 13893058618) (lf 15944596496389) (lf 15944596496389)) (lf 106115288719513) (lf 105785658228184424395685918) (lf 3424565)) (node (node (lf 253979) (lf 16644735060) (lf 253979) (lf 253979)) (lf 680003) (lf 68727060930637) (lf 3490145)) (node (lf 88859811120685952419553286) (lf 5436448781) (lf 1728691) (lf 12885426183))) (node (node (node (lf 79791760605864921497911300) (lf 100067101294636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030849705) (lf 136903762026697) (lf 3293455)) (node (node (lf 30238247673875) (lf 139650862661696) (lf 30238247673875) (lf 30238247673875)) (lf 1531963) (lf 8302034753247350751392) (lf 3506497)) (node (node (lf 53328528777233) (lf 126459138850916) (lf 53328528777233) (lf 53328528777233)) (lf 117111747322053) (lf 139104396091597) (lf 3391851)) (node (lf 1333091880732491784) (lf 1712335) (lf 8389615723) (lf 15301927012))) (node (node (node (lf 253959) (lf 102266661453876) (lf 253959) (lf 253959)) (lf 3691405331) (lf 1810525) (lf 3375389)) (node (node (lf 10330320810210796666888) (lf 16107724912) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557138589) (lf 15839568068) (lf 3244363)) (node (lf 8265006124671624741008) (lf 44535120453701) (lf 69826438324327) (lf 3424627)) (node (lf 128654538801323) (lf 8855446076609906966672) (lf 208915598884956) (lf 13087473688))) (node (node (node (lf 3288604689) (lf 105565330604086) (lf 3288604689) (lf 3288604689)) (lf 1499191) (lf 105181121517887267174711324) (lf 3375401)) (node (node (lf 10404368998033204142098) (lf 139651399532616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8523358255) (lf 7315742763) (lf 3424599)) (node (lf 55528088969221) (lf 630851) (lf 1657386792661942320) (lf 3473791)) (node (lf 1062952877965025420) (lf 1531274456545771588) (lf 16980582625) (lf 105563585773596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12d24adc341081d 0x12ea4aec465091e 0x13aa4afc3cd08e6 0x9d24b0c1990ab6) (w 0xabc2dc4963855a 0x259e16e827492cb 0x25a631b87650d31 0x1a724b5c065046e)) (q (w 0x187430d496d8eda 0x170c2ee461b8016 0x25c6310869e92df 0x1b7a4b9c50b09b9) (w 0x2c1c486150ec2 0x25de049827a92eb 0x1b024bcc76d0de1 0x95413646c18c4e))) (q (q (w 0xc410a81c492f7 0x1d54395497d8316 0x134c4c0c6a112ff 0x2c30b86149307) (w 0x184c3b386388c2b 0x1aea30bc00b00ca 0x230c00649858ec6 0x1de435348c38f56)) (q (w 0x1cc63bc87308d4f 0x2d413c49878e4a 0x262e13082991313 0x1ae44c6c76d0ed5) (w 0x9b24c8c5df131f 0x189437b499384ae 0x265e4b8876e932b 0x13724ccc17d04d5)))) (q (q (q (w 0x5d4135499b8a7a 0x267e23a84b4933b 0x1876032861d0c81 0xb4c13d46418d9a) (w 0x268e05b827a9343 0xfc31b87650c51 0x1d6c2c949a580ca 0x26a623c85de934f)) (q (w 0x1da24d5c9950d45 0x164c2ef875b0ef2 0x26b63b6864e8eb7 0xfbc21149af8d3a) (w 0x1a9631386a49363 0x1bfa4d9c3f10b41 0x26de3be89b58ec6 0xc524dcc1a509ed))) (q (q (w 0x17442d049bb8272 0x26fe130828c937b 0x1dda4e0c26104e9 0x110c2dc49c38ef2) (w 0x1ab631386ac938b 0x9e24e3c5a70b71 0x1d8c39a49c98b3e 0x272e2d485b88e6b)) (q (w 0x9844e6c2d504e9 0x27464e1874c939f 0x13c24e9c98d0e9d 0xfbc21449d58a0a) (w 0x276635c831493af 0x1dac4edc76d0e31 0x1c7a4efc4b513bb 0x278635f871f8e42))))) (q (q (q (q (w 0x10424f1c98f0629 0x14d426e49e58906 0x279e20484e08a6b 0x27a6130829b04f1) (w 0x1b721cac3950915 0x1941c486390ece 0x27b62ad855513d7 0x27be14286a70cfd)) (q (w 0x71a4f8c9c30e2d 0x10e449649f3855a 0xab441b44398892 0x10e446149f58562) (w 0x248c2fa891e93ef 0x1bcc20349f9922e 0x2d413e49fb8c42 0x22743ce800c93fb))) (q (q (w 0x1ca63b18728913b 0x240e3d9890300d9 0x11062248441123d 0x324ffc26304e9) (w 0x1382412c8250f1e 0x1d9c3444a018682 0x280e4b686b88d13 0x281612082a90381)) (q (w 0x12ec4edc9db0de1 0x1f2c471800c940f 0x1f1c46f800c91c7 0x1a463b6869091bf) (w 0x3232cc7670cb1 0x109a454c7a11152 0x178a504c4a30b5a 0xeb41ef4a0b88f2)))) (q (q (q (w 0x100a1efc37906ee 0x11d40884a0d87c6 0x2846310871a941f 0xde41bb83ad0691) (w 0xeb619184e08693 0x1c9c30f874f0b01 0x1c9a50ac4d91427 0x28663a78a178eda)) (q (w 0x21163c988450019 0x1a5211ec23d00d9 0x286e3b886958eaa 0xde2333c6270ccd) (w 0x1a821dfc3bf0782 0xb40e34a1d8c46 0x28862d284f2943f 0xa42511c7210ee5))) (q (q (w 0x1bd2144c2890b32 0x1352148c72b0eaa 0xc941bb4a259302 0x111c07a4a278646) (w 0x954137415b82b6 0x1cbc352826e9453 0x1e1c3ef800c9457 0x28b63aa87708fbf)) (q (w 0x286e0fa8a1b0bb9 0xb1a517c7190971 0x28ce1468a318b2a 0x28d62d285a706b5) (w 0x101451bc5890bbd 0x28ee2e185de9473 0x17721d6c3ad0019 0x3251ec5bd0a4e)))))) (q (q (q (q (q (w 0x16c4214486590ca 0x174c1654a3f86aa 0x290e15689889483 0x187e34e861f13b1) (w 0x16bc1464a4584e6 0x90e12181c8948f 0x9c2330c76d0cc1 0x1ecc0064a499356)) (q (w 0x292e4d584028f67 0x12ea526c1a300d9 0x270c3b44a4f88da 0x1e2e3c5800c94a3) (w 0x1e2a432c79710c9 0x232c3d9478b9006 0x200e22488e28f67 0x232e3dd88d30019))) (q (q (w 0x7b40fa84ff03b1 0x13fe05980f083db 0x234e13281031465 0x32441c8830019) (w 0x95c13848c7918e 0x199631286649467 0xe22529c2d1058d 0x15642bc4a558dba)) (q (w 0xf94233840494af 0x296e0ed82c494b3 0x1b452ec103058d 0x162c2ef4a5b94b6) (w 0x1dbc37b8a3894bf 0x1a7c35186210c4a 0x1bce3b186f28c4b 0x177c2028a398ede)))) (q (q (q (w 0x1894138858b0b22 0x2604135462588da 0x161c2c584d51303 0x9b42c8840294c3) (w 0xf8c20e4a638152 0x299e3b1876e94cb 0x1772534c9970bb9 0xf542c04a6b8b7a)) (q (w 0x65c30b4a6d8466 0x130426941978332 0x29be12b826a8333 0x184630886db0711) (w 0x13c2538c0450391 0x8fc0364a7386aa 0x1ddc3bc869a847f 0x14ce29984dc8eef))) (q (q (w 0x29d631e87490d61 0x27fa53bc065061e 0x1de437d49ff859a 0x29e605482728df7) (w 0x13c36d87650c5d 0x1b6e1e683d50712 0x29ee0a389e30bb9 0x177253ec195036d)) (q (w 0x1dac53fc4d30b0e 0xf3c1b647278e4e 0x2a0612b899c8ed7 0xd9c2a9834b09f1) (w 0x161c2694a838afe 0x1dbc3958a858bc2 0x1a7c35086210c46 0x2a1e4c286508c43))))) (q (q (q (q (w 0x195226fc53d09bd 0x1f4c0064a898e42 0x15c0ff48eb91d6 0xe2430c86e080af) (w 0x6fa370c70b0c33 0x17344754a8b82ee 0x2a3e0548402951b 0x3a2548c2130ad9)) (q (w 0x2a5609d8a93807a 0x101a54bc0cd0519 0x8bc18a4a99865e 0x13542c684029537) (w 0x130428e84d2953b 0x2a862378a98953f 0x51c0714aa3815a 0x2a9e152828c954b))) (q (q (w 0x38a554c32f09b1 0x11242dc4aab895e 0x2abe0668428955b 0x13c427b85fd1521) (w 0x17362e785cd0b2a 0x1a022e7c4c109a1 0x26b43784a91942e 0x1a143aa86529563)) (q (w 0xe2255ac0e91567 0xf3c25d46df8dbe 0x2ae64c286d2956f 0x24f24c2c9850d05) (w 0x28c54a4abb8bfe 0x1a0e3b18682957b 0x100255fc985037d 0x6941454ac18126)))) (q (q (q (w 0x1b9c3b286369587 0x188c3424ac580ca 0x2b1e05b82768c47 0x3a2564c4c109d1) (w 0x5f41348acb935e 0x18e4032426984ae 0x189e31386568c73 0x1772328c7630ca1)) (q (w 0x288c32a46578a32 0x1cae516872a8cab 0x1342206c40d09c1 0x25a40324a2d8e56) (w 0x8e40364969846a 0xd342764239848a 0x2b364e98580848b 0x62c0de4acf8bba))) (q (q (w 0x2b4e51c840095a3 0x29e4342ca1d0d09 0x2b562c88400943b 0x1a743788ad784de) (w 0x173e19785ce8d3b 0x185a378c17d1451 0x9aa061c0c3017e 0x16242004ad984aa)) (q (w 0x2b76236840095b7 0x2b7e26384c912e9 0x2b862cc82d304e9 0x1784571c72b09a5) (w 0x7022f0c58b0b1e 0xb7c13e4ae58062 0x2ba62cf827a95cf 0x28e42ef4aeb8826))))))) (q (q (q (q (q (q (w 0xf441b64aed95ba 0x2bc612a828495df 0x3a4579c9af04d9 0x1c9e3b6872695eb) (w 0x130453e8a9109a5 0x2a46543831494fb 0xa6c4df4af781ce 0x3a44d6869c95f3)) (q (w 0x6fa34ec0a908da 0xb4413d49ad82fa 0x1b941c4427b84c6 0x2bee23a85de8dcb) (w 0x16942dc4afd8b86 0x2c064d5840095ff 0x1cc433f4b0384da 0x2c1e157827c960b))) (q (q (w 0x10a421583f30951 0x12d450886fe9613 0x18ae3b0862a8dff 0x2a363c7610d8d) (w 0x106a307c7650c1e 0x77a508c3e9091e 0x12342134b0b8a12 0x299c2ef4b0d817a)) (q (w 0x1374447469f8d3e 0x1e763ce806c94cf 0x9b2587c32909b5 0xf3c2c04b118d3e) (w 0x233e467800c9627 0x71a58ac3e3083d 0x16241ff4b17808a 0x288c2f14b198bbe)))) (q (q (q (w 0x92411e46f78dee 0x9263b785de847b 0x20c2511c2551339 0x29ca58dc18302ea) (w 0x154c2784a738b62 0x115c22a8422963b 0x1a7e2de869e88af 0x293258fc1a30515)) (q (w 0x2936146828b0196 0x220a46dc8db0019 0xf8c20048838f36 0x2c8e27088b49643) (w 0x2c962c683fd09a9 0x32342c685036d 0x5f442843918722 0xb242ce82c2964f))) (q (q (w 0xb263a4863c8587 0x1b1231eca7500c9 0x16f42ef47498c22 0x10942cb842a94eb) (w 0x16f422f85de884b 0x9262de82488857 0x19a22cbc0ad1621 0x52c334c6370eca)) (q (w 0xd7c20d414b80ca 0x19a4032435f8966 0x2c460c584f28cd3 0x27aa594cb2507fd) (w 0x250224dc49b0932 0x7741624b2b82fa 0x2cb613282d70baa 0x177a3cec89f0f39))))) (q (q (q (q (w 0x128c2f7489f95a6 0x1f4c2d782928947 0x9ca569c02b005a 0x2cc62ef8b2f932e) (w 0xa3256acad504d9 0x1d1a599c5b5019e 0xe242b186dd0ece 0x2cd62ea82c48dbb)) (q (w 0x1b259bc0ff0581 0x269a11dc2470476 0x163c26942478ef2 0x1abe3bc86ae934f) (w 0x27aa59cc48d0bdd 0x15e42c085570462 0x2e309800a9677 0x264a309c29d062d))) (q (q (w 0x18f41864b3d8152 0x17b42bd81250462 0x185231ec57b043a 0x2cfe12d825902f6) (w 0x2d062d785d30bdd 0x165a5a1c5530bdd 0xb24032459788f2 0xf8c063841c8593)) (q (w 0x2d1e56d85de968b 0x13aa46bc8d70019 0x2d2e2ac8b498982 0xd62585c2111615) (w 0xc941ab4359864a 0xd6e192835a86af 0x15b2253c3c3094d 0xc8c1a3456d878a)))) (q (q (q (w 0xfd619383f4868f 0x69a1e1c3c30951 0xf142b541a7805a 0x6a601681a8878b) (w 0x3420d5c20f0355 0xac06940d18056 0x126014804881a7 0xd12023c029008d)) (q (w 0xc9451a43458646 0x15ae2d48af88953 0x127a064c0230191 0xedc1eb449f8776) (w 0xd3e013834e87af 0xd4a1a8c02706a1 0x8401f4353804e 0xce618d8338807f))) (q (q (w 0x127219ec31b0679 0xeec250449d8776 0x158e1de85628943 0xf6219dc31b0675) (w 0xef42b243d9876e 0xfb618f83ec8acb 0x6720cfc025033d 0x940cd419d804a)) (q (w 0x68601281a08337 0x56a4f9c04513e5 0x844d2415b856e 0xd265138348934b) (w 0x1b72513c32115bd 0x99452d46dd877a 0x1b6e1db86da946b 0x2932061c0230185)))))) (q (q (q (q (q (w 0x18ec0324a4d8546 0x18de31b80648c77 0x212032c63f00c9 0x191404840858c86) (w 0x18fe33781688123 0x5a2321c66d02d1 0x1b8c1c441698ce2 0xfb637683ec8713)) (q (w 0x114a322c70908a5 0x1cfc28144538e0e 0x19be3a085028cdb 0x164a281c73d0a05) (w 0x1d7c2c946718eba 0x2463bc80908b27 0x114a321c7790c85 0x1de428144538ef2))) (q (q (w 0x1b563aa86d48a07 0x1d4a371c7550e6d 0x1d5404246ed8eaa 0x19be3aa866e810b) (w 0x1c0a36bc7210dad 0x1c8432247038e42 0x19b63b6866c8c8b 0x1b4a338c76d0ce1)) (q (w 0x1d8c31f46d38ec6 0x164e3b185928c7f 0x1a1a34bc6c30d2d 0x1d9438646878d86) (w 0x18de3b286368d87 0x1d0a318c7670c61 0x1d9c00547078ece 0x1c263b38a548017)))) (q (q (q (w 0x1922365c7610d95 0x1d8433a46498ec2 0x19e63b086788ceb 0x1921f6c76107d9) (w 0x1c4c1c440658e26 0x18b635a862c8713 0x197231ac6b50c69 0x1ad433e465d8d6a)) (q (w 0x1ace35a86b28cfb 0x32191c3230019 0xc9c006438b8716 0xe4e1c9800c864f) (w 0x3218cc3190019 0x1e8c0064325864a 0x1c36462800c8d6b 0xe5a006c8e70019))) (q (q (w 0xc741a743978f4e 0xd4618e8350869f 0xd3a1a9c31d06a5 0xee41a8434f8772) (w 0xd4e1dc835286a3 0xd62389c7af118d 0xf041ab43598782 0xd6e1e0835a86af)) (q (w 0x12a20d5c02d0355 0x1e9418c43c18782 0xc9601783248633 0x1c32254c01f0d69) (w 0x1ebc1cb46b58f5a 0x1c363df88d6872f 0x233a390c7c311b5 0x1f3c00647378f6e))))) (q (q (q (q (w 0x1cf616b8a34801b 0x61a39fc5b31371 0x185433986df0a4a 0x1c4c03641878c1e) (w 0x105619184148ce7 0x1d063fa817d101d 0x11a423d85bf0dbd 0x20d23a1c5e30bba)) (q (w 0x28c23a9c8310a32 0x96c30a47558b32 0xf74045475d84b2 0x994520408b8086) (w 0x109c2d8835887bb 0x175c22e475f884a 0x87c28789ea88bb 0x1d8e2cd84108ec3))) (q (q (w 0x1d9623a8141021d 0xd123b3ca8701d1 0x1db627084dd0766 0x2a7a3bcc2290b01) (w 0x19041a947a382f2 0x1a0c3a847a78772 0x8942c047af8b02 0x1dae01e876a918b)) (q (w 0x27aa463c2f11139 0x1b541b548cf879a 0x236e36a865291af 0x9b2473c51d1551) (w 0x11ac25d4a318152 0x290646d80e8946b 0x100252ac6011151 0x12c0fa4a5b87ce)))) (q (q (q (w 0x2fc048404b8446 0xcc0dd409187ce 0x88e01e81be817f 0x2b7e01b814501d1) (w 0x2be6248849713d5 0x10025a6c32f1539 0x13b2555cb451556 0x2d460ca8b4f8982)) (q (w 0x2aaa5a9c6d30ea1 0x1a8c37d8a89132a 0x2aae06383e30d36 0x16825aac4370b71) (w 0xf2457c4b57864e 0x11ac3724b5987a2 0xf3c50a4b5b88c2 0x106a50ac2250a3a))) (q (q (w 0x25d24dbc5ed136e 0x69a5aec09d015e 0x13520d3c4f10426 0x84c2b64b5f8652) (w 0x2702109c4f109ee 0xa6c2dc4b618536 0x2d9605e828c96c7 0x2d9e051846f0801)) (q (w 0x108a3abc71f0ead 0x15ea067c0cf0786 0x2d945324b699432 0x2dae37d864c96cb) (w 0x2db60a381391019 0xa3c04980bd01c9 0x9840de818b04f2 0x2dc60bc84d296df)))))))) (q (q (q (q (q (q (q (w 0x2dbe343862716dd 0x2dce32789791531 0x2af25baca170da1 0x2af6051846f16e6) (w 0x2dce1ec86110dcd 0x26b25bbc1af0629 0xc0431d49ad956a 0x125c0644ab585fe)) (q (w 0x2dee3ae8ab496f3 0x2c725bec1751489 0x2dfe20d85ed0696 0x264a067c0cf0851) (w 0x30430a461f8c3e 0x8c01080e49703 0x2c9e0ba8b269707 0x2e160c580bd0525))) (q (q (w 0x26541378591151d 0x1354397872d0d4a 0x1d263a48338970f 0x15ea5c4ca0304d5) (w 0x2c440db4b8b93a2 0x155c286857a9623 0xf942308400971b 0x2e4605e80e2971f)) (q (w 0x2e4e28684c309a5 0x6825cac5590bd9 0x11142dc4b978cf2 0x2e6e28d86de9733) (w 0xddc1b88089008d 0x136419a8708808f 0x2c9412340899726 0x91a5cec16f098a)))) (q (q (q (w 0x17b25cfc31f0642 0x100a5d0c3bd0776 0x100a5d1c31f0636 0x12ca1d0c4010742) (w 0x12e25d2c3cd08d6 0x38a5d3c3b70776 0x151c4a04ba98246 0xe6c1cc84068a8f)) (q (w 0xedc1de857e9757 0x98414a8276975b 0x8c01080e6852b 0x2ec623084b4975f) (w 0x3a209fc13f0975 0x2ad25d9c0370286 0x5bc2694bb58c2a 0x2ee63ae86de976f))) (q (q (w 0x2eee18583090c71 0x2ef642a853910a1 0x237a2a0c5410a8d 0x2c4229cc70d0a72) (w 0xf1c25f45478aa6 0x2b1656283d6897f 0x186c1f380990805 0x146c28684cf0dca)) (q (w 0x22428d87089623 0x2e140de40899726 0x6860d081bc970b 0x2efe0df81610379) (w 0x2a2a5e0c1430c75 0x15542744a8b8066 0x2f16114881a9787 0x242446a87bd13d5))))) (q (q (q (q (w 0x1e4442189ea978f 0x2e8c4f54bc99092 0x13145db4bcb9706 0xedc1de8578976f) (w 0xc7c18d83fe979b 0xedc1dd84b2979f 0x11dc28f85da97a3 0x2f5601e836c97a7)) (q (w 0x8e223ec6e108f9 0x213a370c3171666 0xc525ebc80d05ca 0x2f6e1168bd98286) (w 0x2f763dc88d113d5 0x2f7e3e288dd13d5 0x2f863e888e913d5 0xe2629683890e89))) (q (q (w 0x25e419b817f1539 0xf419d452d942e 0x2a763848bba8e8b 0x2f8e36f84c50c29) (w 0x13b25f2c18b0515 0x170c4d44be78b1a 0x2fae2618b7097d3 0x29ea5f6c3e70805)) (q (w 0x241c5ee4bef8442 0x1dbc37983fe97bb 0x2fce4b985dc97e3 0x177a4fdc9fb0edd) (w 0x170c0a3822f13c6 0x2fde369876e97eb 0x11b41e785db06de 0x2fe628c803d065e)))) (q (q (q (w 0x27b25fac46d17e9 0x16042bd83d5079a 0xf540a28a4e93db 0x26ee11789ba949f) (w 0xdb25fdc2e516c1 0xedc1dc8bad16a6 0x2ffe130827897fb 0x27ee23689fb0bb5)) (q (w 0x2d525b1c5a916c5 0x11145b14c018b4e 0x14841128ace9807 0x119c5f885de980b) (w 0x16341ff4bf187ca 0x13da603c32f09a2 0x2dc20d3c5a5034e 0x265c51d4b718a4e))) (q (q (w 0x186a59ecb3d1813 0x2c943728b9d02fe 0x1494289859107ce 0x2a646038bf107fe) (w 0x1ca43798769065e 0x2c9623685df0ede 0x2dfe37d89c316fd 0x2e762ee899704d5)) (q (w 0x15e2603c51902fa 0x17b2605c5dd13a6 0x1dc42ee4c0d8926 0x2dc42938c0f92fe) (w 0x304e328871a9823 0x29ac60ac9d30af5 0x17b44e88578982f 0x13445ba836e9833)))))) (q (q (q (q (q (w 0x14645fc832f0b0e 0x1ff25bac3cf007a 0x278c2f147fd85be 0x2fe637f8b4493c7) (w 0x306e12e825f0015 0x5e4112851d14f9 0x314060861694fb 0xfa41f58974818b)) (q (w 0x98414c828e87d7 0x2fae28a8bea983b 0x27e019809f01d1 0x1aaa60fc347081d) (w 0x19041a746ab8dc6 0x64e27584e90326 0x18e2320c17d170d 0x44408f80510c62))) (q (q (w 0x292c1374b87821e 0x5f4320858f0b1a 0x3086132828c8c83 0x308e4b6897914c5) (w 0x9d2612c3630afd 0x30a61318c2785a2 0x9ba11fc24d047d 0x83c0ef424d830a)) (q (w 0xc5400987669857 0x13623b3c0a5148a 0xcbc54c82918522 0x30be1578c28985b) (w 0x30c62d384311361 0x1604619c6ed0d79 0x30de2c9876e986b 0x1d7a55fcabf0629)))) (q (q (q (w 0x13b23afc0bd091a 0x26140de4c398e62 0x27564ea84dc930b 0xd1e20883b1068d) (w 0x1c721d8c22f0445 0x1d5c2c0471d8daa 0x2e2c60647578976 0x30ee38187389717)) (q (w 0x168261ec13b01c5 0x2dac0714c3f87de 0x17ac25c4c41883a 0x1944376871b0afe) (w 0xf41e780e90ca6 0x1d5a621c147045e 0x1d5e23783cf0282 0x4e42008ab101c5))) (q (q (w 0x190605486409563 0x100420d89790df9 0x16246064c4587c6 0x1cd4381877d0836) (w 0x13b2623c4e90e72 0x1b8c26a836b0362 0x1bf43808a170daa 0x312e4bc84009893)) (q (w 0x15ea626c2551331 0xf3c2bf4c4f8a3a 0x31262608c4898a3 0x2d76230846b16b9) (w 0x662629c34b0841 0x28454a4c5582fa 0x315e2c684d6952b 0x17b2467c3d5119d))))) (q (q (q (q (w 0x16342744c598b8e 0x1e9c196836698b7 0x27aa3d3c49315f2 0xfbc2074c5d8b8e) (w 0x2e6e2868b9a98bf 0x106a367c7310d9d 0x171462e4c6187c6 0x31764ed83fe8b8b)) (q (w 0xcae235832b174a 0x2e9631b862f009d 0x12e24edc9db0969 0x4b406849e193c2) (w 0xfbc2148c3101a3 0x3196360831498c7 0x3442114c678e46 0xf3c25c40d18852))) (q (q (w 0x30ee61d842098d3 0x31ae249849514ed 0x16e2636c2b11559 0xf5a637c5a9054e) (w 0x31c618a85810286 0x12ca564c5591591 0xa32639c5db13ba 0x31d60668aaf0b3e)) (q (w 0x31de38f835f07fd 0x15fa63cc34d06d9 0xec1e98c7916a6 0x31ee22385b896a7) (w 0xec2528ca5114d5 0x146456743b1943a 0x312e6258718943b 0x267a63ec4310b71)))) (q (q (q (w 0xf3c52b4c7f8276 0x320e352826a9903 0x2bb24efc9df0bbd 0x9b2576c3e308da) (w 0x27aa642c273167e 0x16e2643c55d0aae 0x16fc2ee4c89887e 0x87c3b089eb1917)) (q (w 0x322e2878c8a991b 0x27aa2adc55b0afd 0x26da647c2ff0602 0xfa424c8559069a) (w 0x292e52582729923 0x303a649c17d036d 0x32560be84d914c2 0x2c02320c32f0c81))) (q (q (w 0x297c2ef8a310b12 0x1bcc56a4b018152 0x2c043ba876f0d4a 0x2b342f14b018152) (w 0x325e28c8c54959b 0x9b24d3c9a704d5 0x2c64cc75d012e 0x1d7264dc6390c76)) (q (w 0x9cc1358c9d814a 0x328622f8410993f 0x28409c8acb04e5 0x328e1808c9a9597) (w 0x27aa652c2251599 0x1bf2653c495091e 0x52418a4ca9931a 0x5244f54cab845a))))))) (q (q (q (q (q (q (w 0xc5417d82f9195b 0x32c60978316995f 0x5f41978a611649 0x16fc3608cae94c3) (w 0x2b3c3ac846308e2 0x1b7a566c581159a 0x177c2ee83a708c6 0x2c962e085de874f)) (q (w 0x32a42ef4cb388c6 0xa12654c5c11422 0x2ba44f24cb59836 0x119c4f54ae9816e) (w 0x264053800a996f 0x32ee2d284f69973 0xf0a4f2c0b713c9 0x169c0684cbd88aa))) (q (q (w 0x33061f78cbf8862 0x51c661c46d0969 0xa142c784ec998b 0x1c1438086ad0dc6) (w 0xa1435584ec998f 0x331c20f85910b1a 0x342663c0c7069a 0xaac4b34cc987de)) (q (w 0x2d562d28b5492cf 0x1082665c1b101c9 0x63430b4ccd8df6 0x11c4384418d8322) (w 0x147c3b0461788c6 0x31f2667c2330ec3 0x157c4f54cd18b4e 0x11b451b8adc99a7)))) (q (q (q (w 0x16e251bc98d12f2 0x1cac5354cd5886a 0x336638884a099af 0xc5266dc3611349) (w 0x14ac11b4cdd828e 0x16fc2e0876113d6 0x18dc34c85df0bc6 0x16fc28b85dc8ec3)) (q (w 0x3234372823719bf 0x1a643b0846308e2 0xbe417d861d0c6e 0xfbc2188410846f) (w 0xa140c581c68ec3 0x2f9e5f3841a99c3 0x338e03e80790971 0x1602672c0150679))) (q (q (w 0x1362673c07b00fa 0x5cc30a4ce982fa 0x33b604d826c99d7 0x5cc0c2875d0016) (w 0x20c092863a99df 0x33c610184bb096a 0x24c1948a2504e5 0xce2679c411081e)) (q (w 0x177219cc60f0d8a 0x60c293826b0b16 0x2c962348b2499eb 0x2b8c51e4cf78dbe) (w 0x2f8e2618be299f3 0x12d267dc3cf0965 0x100a67ec4650922 0x2c462678b1107ca))))) (q (q (q (q (w 0x100c67fc58d09a1 0x16fc28985dc8807 0x96c04b826e9a03 0x2b6c2ed4d0382fa) (w 0x332e66582849a0b 0x311c2c3858d136d 0x17b2623c34d0926 0x27541094d078b12)) (q (w 0x317425949d58b4a 0x17362e685e698bb 0x26e2529c26314a5 0x16f457d4d09864a) (w 0x342e23a89de95f7 0x21e0e18087038d 0x3a2686c4791641 0x34a687c0a5006a))) (q (q (w 0x51c54941298252 0x228c17b88ba9a23 0x140a170c2d505c2 0x2d22451c8cf0aea) (w 0x2d262ac87690e62 0x176a689c2e51089 0x181446f4d159692 0x254a68cc8a91a2f)) (q (w 0x345268dc5f70c0a 0x12ca68ac5190b7a 0x263438f85db0aee 0x31ca68ec77b0f02) (w 0x347460685750ae6 0x12d22b9c5bd0926 0xe6426b45759896 0x347628c81989897)))) (q (q (q (w 0x2992572c18b15c9 0xc8c2074d1f8df6 0x22e42fe88bc9a43 0x181430089509a47) (w 0x335c68e4d239a46 0x17f448e4cd78a32 0x17f449b4d259242 0xb4c5b04d279276)) (q (w 0x34ae17b889c9a53 0x2d844464d2d85aa 0x142c28c8a669a5f 0x28c23c889e94cf) (w 0x11e437b84009a63 0x17d44654d338146 0x34de16982769a6b 0x212a69cc26304f1))) (q (q (w 0x146460b4d3b97f6 0x34fe614889c9a7b 0x176c25985711819 0x16f43b7871b0efa) (w 0x15d22b8c46d0926 0x2e2a2bac14108de 0x274c2ed4b8b8ab2 0x35062908a6a93a7)) (q (w 0x303e28c8c0f1a39 0x1c0c2ee8589083d 0x13b43998739131a 0x33926a1c5190982) (w 0x31e41b3851f0d8e 0x1b5c2ee8c8b074e 0xf3c3998739131a 0x17cc46f4739869a)))))) (q (q (q (q (q (w 0x12ec4ee85e298f3 0x339609d847513bb 0xa3e015802d051d 0x178a1a3c3470825) (w 0xca422f84d10e56 0x2c626a2c4130822 0x277258cc979131a 0x33924eec4750282)) (q (w 0x30ec2744ce5879e 0x6626a3c34d018e 0x28ae28e81831456 0x17b26a4c98709d1) (w 0x1240e34d4b8b7a 0xcb419989749a9b 0x35464b98a6a9a9f 0x9126a9cd01074d))) (q (q (w 0x52425d42458982 0x21c6a64d5587a2 0x35364c685e2810f 0x1db26abc2631139) (w 0x28c5504d5987ee 0x281e09d846f140e 0x2a7a550c559188d 0x167c2114a9f8306)) (q (w 0x99444e4d5b8516 0x357e2d48d089abb 0x1b258fc265163d 0xbc1ab406d9666) (w 0x35866af893e86af 0x2c426b1c02d0759 0x5143d34b1182e6 0x15e425d85570aba)))) (q (q (q (w 0x125c36986ed0e3e 0x31cc3b787710ee6 0xf3c2de85190bb6 0x147410c857a8f4f) (w 0x35962da81288433 0x107a6b3c2650515 0x316e37d873118b6 0x35a6040807f0af9)) (q (w 0x24b262dc34d18b5 0x32526b5c91f07de 0x11b45804d6d8a32 0x15de2bb88a29adf) (w 0x228e47a8aa1124d 0x35c64338aa110d9 0x21a2d1c5a311d5 0x2bcc0714d738316))) (q (q (w 0x35362908d4c95e7 0x35d6199818509a9 0xd9a6bbc195198d 0x31c61e4367879e) (w 0xdb446d80e6987b 0x2ac26bcc3d1028a 0xd3c5e14ab188f2 0xf9c30d86cd0dca)) (q (w 0x52431d46cd87ca 0xd625e1c31505e6 0xbc1ad4359805e 0xf0601783c086b7) (w 0x1f7a2a0c5411779 0x2dc3d94bbd8162 0x35f62d28b989af7 0x29c2557c5b5155d))))) (q (q (q (q (w 0xa9457f4a718572 0x24612f80909aff 0x156a12fc5c117e1 0x16d4067455b843a) (w 0x2f7e4868bde819f 0xfaa5f0c91317c1 0x171c64843eb863e 0xce618d83388b8f)) (q (w 0x2be21dfc3bf07bd 0xeec24d43df8776 0x31601180c48937 0x329a0c6c0250319) (w 0xedc4674af98776 0x2fc61de8c86919f 0x2d62635c3bb18d5 0xc6c6a74b598776))) (q (q (w 0x318e2d38c62990f 0x27b2648cba719e1 0xedc2bb49ed975a 0x2cee5e68b3a8aef) (w 0x323254ecba11539 0x2e8431e4c8d8466 0x15341c785508c7b 0x1b9c2ac83d88a9b)) (q (w 0x1b2c1a883990c6e 0x12d425980810c76 0x299409183bd0046 0x1dcc38f835f0416) (w 0x106c3b786f307fe 0x303437d83e30926 0x16f42ef87691386 0x174c44e435188da)))) (q (q (q (w 0x15462d98d0886bf 0x35e2048c0990121 0x5e450a4ca78072 0x2d4e1188b52942b) (w 0x220a558c0a31561 0x41422e4cf184c2 0x2b41f18b0288bb 0x15242714d4f88de)) (q (w 0x19a6334814c89c7 0x35e60bd816d0c29 0x31ea69bc0b11a6d 0xf8c44f4d818b52) (w 0x32746a94d8388f2 0x25b44c6827304d6 0x149423189ea9b0b 0x16f46808a6b0bbe))) (q (q (w 0x362623885e29b0f 0x175c4d94d8b8a4a 0x16d41f780cf1b1b 0xbf44474d8f84ca) (w 0x3226c9c9471b23 0x220a325c2c90c96 0x5f40c34d9585fa 0xb4c13189a29b2f)) (q (w 0x141e2838b349b33 0x6fa59ac97915ad 0x82c2f64d9b8d0e 0x149c0bc8a1a9b3b) (w 0x307e1f78c1e9b3f 0x1d8259ec46d1679 0xcbc50a4da18126 0x368e2ac8b68942b))))))))) (q (q (q (q (q (q (q (q (w 0x876118821d07bd 0x9ba52dc09914b5 0x2c46054824d1622 0xe52055c0ab0eb9) (w 0x98c13b4395871e 0x263452f826c9b4b 0x2a8441d4da792da 0xec5774da9906a)) (q (w 0x24e42fc894e9b57 0x22326d7c9571b5b 0x1ee26d8c8990bea 0x216a6d9c7d10bea) (w 0x38a6dac8570bea 0x11241ab4db7818a 0x4e45224db98876 0xbfc6c34dbb8142))) (q (q (w 0x1e143f187f30fd2 0x5240a3876f0fba 0x9cc5228971026e 0x20b46d488329b7b) (w 0x24c26d4c82f104e 0x24ac493892919ae 0x8bc49b4dbf925e 0xf3c50e4dc1905e)) (q (w 0x21d4117881c9b87 0x371e17e88929b8b 0x20d441d8cd71065 0x21d26e4c8311072) (w 0x2ad2595c8351656 0x2a43f74b97972e 0x2f3c04e800a9b97 0x16a41508d669b9b)))) (q (q (q (w 0x373e1978d6c9acf 0x37462c7872909a5 0x26bc0714dd38ede 0x1a943798ad69bab) (w 0x11b42ed87750ede 0x11141bd4ad78152 0x25fc3b78a7e9baf 0x3926ecc6a112e2)) (q (w 0x2ace01e81bd1566 0x66206dc0db0379 0x11b44f14da39b46 0x1d441e785789bb7) (w 0xd5a6eecaa90e52 0xd5a6efc445086a 0x2a7a6f0ccd11912 0x26025b4c51d16d2))) (q (q (w 0x24ca4c0ca9f0306 0x2da2451c93f1146 0xf3c5094b698452 0x36de5d98db69427) (w 0x29aa6f1c2ab04e9 0xa940e14de5931e 0x270614b89c08387 0x1c2410b82270c71)) (q (w 0x37a611389ea9bcf 0x6ea154c2a913fd 0x32c425a49ff82fa 0x35e41d34cb18926) (w 0x37b60a4861c9bd7 0x2a5a6f7c22119b9 0xa6413b4a978b6a 0xa6413a4df184c2))))) (q (q (q (q (w 0x5d41394df384c2 0x37de059878a9beb 0x261259fcb3f14f1 0xb445b049858316) (w 0x37ee05e84209bf3 0x26342f6844d0bbd 0x16f43a6874f1386 0x3944d786f09bfb)) (q (w 0x37fe2628642935f 0xffc700ca390bb5 0x31a2701c32f0a32 0x51c702c22f18ce) (w 0x38262c48b949c0f 0x41a055c0ab04e5 0x359414441078212 0x14842ee4d658516))) (q (q (w 0x383623d85e29c17 0x178a707c1610509 0x10ec2124e118a3e 0x12602481c09c27) (w 0x7061148521182d 0x4fa70ac8cf0971 0x8cc18a413f87aa 0x326a70cc1491c2f)) (q (w 0x19e455a4e1b82e6 0x173c50c85789c3b 0x388615289ca9c3f 0x388e2d282b91389) (w 0x15ea712c32f151d 0xe6c25c45318a62 0x2e2418a4e27896a 0x38a62fe88129713)))) (q (q (q (w 0x150442c853d12a1 0x150613289bc8a7b 0xc946c74e2b913a 0x11546904d8f9106) (w 0xd544ea4e2d819e 0x38c65cb81bc9c5f 0x250a719c32318bd 0x4bc071494389ba)) (q (w 0x275c14384f69c6b 0x38de31181ba850f 0x256a71cc58309b9 0xd54143495b885e) (w 0x1a7e34f826a850f 0x334271dc2a51911 0x380456e4e3d854a 0x38fe6f084f69c03))) (q (q (w 0x31a2720c97f09a1 0x2a92586c0e3161a 0x5cc0c34e438152 0x17c44754e459a02) (w 0x39261cb8b569c8f 0x23aa725c1a70e41 0x260c1354e4d8ba6 0x1cf6389873c9307)) (q (w 0x8ea584c7131611 0x1c4c526423b8e26 0x8e63898238949b 0x8fa370c7130dc1) (w 0x1c4c2e6423f8e26 0x1b6389806c8b9b 0x256a11ec7130479 0x256e241871387de)))))) (q (q (q (q (q (w 0x393e58d8b271035 0x24ea728c22919b9 0x2562729c5f10bea 0xa2255dce531576) (w 0x10f42dc4e538316 0x1c840d28e3e9cab 0x395e09180e69c7f 0x24ca72ccc010ed9)) (q (w 0xa2272dc9470bea 0x10a272ec02b005a 0x380272fc02b005e 0x9942d04e0188da) (w 0x2f40734e618ba6 0x2e42094e638c4e 0x3764135495b92b6 0x138e1a184e29ccb))) (q (q (w 0xd0e1a183970645 0x37aa733c3d90965 0xd0c2704deb9916 0x10b419289b09cd3) (w 0x39ae16d82c69363 0x32736c1a30ce5 0x49453b4e6f9ade 0x13e62b484f89ce3)) (q (w 0x1f7a2b4c34112b5 0x38e4278495b854e 0x39d60be89269ce7 0x34aa73bc44715fd) (w 0x36e427b4e7985b6 0x39f62238e209cf7 0x31d2628c22f18a1 0x293263ac43b054e)))) (q (q (q (w 0x30043f04a4d851e 0x2d0e5a1857c9cff 0xd0a11fc23f0391 0x17d449b4e818902) (w 0xae45564e838be6 0x3a16675863a955b 0x1772743c0cd1841 0x2b42ba4e8995c6)) (q (w 0x3a2e0ed81a88aeb 0x2ed2746c43b11c5 0x9cc0468259015e 0x1dd4352826b011b) (w 0x2ed62de846d0bbe 0x3a3e17b82d71139 0x35545da817510ae 0x16f42ef87730e3e))) (q (q (w 0x1f24470890f08da 0x3a4473c89549d23 0x165c2c8889e9d23 0x2df2749c0ad0b7a) (w 0xb6442b8b7d8442 0xbdc44e8e9312aa 0x20540a080ad08de 0x163c7324e919d22)) (q (w 0x3a4e0ba8c110a4e 0x5d434d808d1339 0x3a561f18574811b 0x275274bc5bd1a15) (w 0x29844938e999ce6 0x241446688f1122a 0x3a6448c4e9b8f6a 0x1eca74ec5b31d26))))) (q (q (q (q (w 0x16cc74d844306a2 0x3a7e2218db90892 0xa3404680bd1a3d 0x88424983150292) (w 0x1adc37d8b64811b 0x1f344888921011a 0x2d5a046c49311ca 0x2d9613285b30ba2)) (q (w 0x9941478e9f001a 0x347e69582a70b66 0x16cc132828f16c9 0x20e274fc2a71a56) (w 0x20b44158e9f06a2 0x2cea68fc4431a3e 0x1d445328c690236 0x1cb439486fb0e3e))) (q (q (w 0x3774554855d0e4a 0x117c23085cd0a16 0x22d40be832f18ba 0x22e41e7832b13aa) (w 0x22ac3cf88a70bfa 0x46e45783e30926 0x1e044bc870318ed 0x352a195c3e30ef6)) (q (w 0x22f4236832b163a 0x22bc45584930236 0x16cc68f88b11042 0x46e2218db90892) (w 0x117c2e685370425 0xcbc50a8c5d107a 0x21d44ea83cf10e2 0x219c40e88790bfa)))) (q (q (q (w 0x124c1f1835110d6 0x16cc08d886d10d6 0x46e2218db90892 0x275449b8dcf1265) (w 0x24ca109c91711e6 0x20bc4378e931ce6 0x367436e85ec8657 0x46e08d88ca88c3)) (q (w 0x1bb40db818b1505 0x1a8c35086d70c46 0xcbc5b2889d14de 0x8bc1e7894702fa) (w 0x16cc2fe895313aa 0x14de49188ff0fa6 0x25645308e99128d 0x23fc49185370b9b))) (q (q (w 0x244c49e88bf1076 0x46c43d87d111d2 0x110c6dc84490b66 0x14de73c88388237) (w 0xb5c497808d10b1 0x14dc695826505b6 0xd4441545378b66 0x3a3c42546dd905a)) (q (w 0x1b7474d83511d3a 0x14de2d985370b7a 0x84c1958e8f109d 0x20bc73c893b0b7a) (w 0x251a109c5b30a6e 0x216c4a989d5142a 0x248c47f82e90bfa 0x20ec47f89230b9a))))))) (q (q (q (q (q (q (w 0x1f444748913127a 0x22d2109c5b30426 0x210445c89d5142a 0xd4445e82e90bfa) (w 0x208445988af1156 0x21c2195c8bf1162 0x20f443a89d5142a 0xd4443c82e90bfa)) (q (w 0x2074436886710d6 0xcac109886f10f6 0x36e422482a70236 0x124c74a411b8886) (w 0x20b441587f50427 0x23c4109880485d3 0x14de10988168657 0x38122e6ce9f125e))) (q (q (w 0x202448e84930282 0x11242e6891511de 0x24822e6c44305d2 0x173229bc92f0a6e) (w 0x14de22185370bfa 0x20242e6c1411d2d 0x14dc74d849306a2 0x36e422485b305d2)) (q (w 0xcbc52542e98886 0x16f46c1453782fa 0x24cc4ea85fd1276 0x20341f180ad0a6e) (w 0x249441788f3122e 0x110c6dc844905d2 0x17f42ef895885d3 0x251c37989d50ede)))) (q (q (q (w 0x353c29b84010b16 0x20641f180ad08de 0x20ec49888ff1246 0x36e422482e9127a) (w 0xd4445e42e98886 0x1c6c67d88b90bfa 0x2b423784010de6 0x22ac3ff849307c6)) (q (w 0x22fc45888b3115e 0x46c221844905d2 0x2f4610885e85d3 0x1c5c37d8a6505ee) (w 0x124c0a0846f096a 0x21ec436886b0ff2 0x46c174886f10c2 0x3a3447182a70886))) (q (q (w 0x16cc73d411b8b66 0x46c47182e9834a 0x14de05889e88237 0x1e7e4f480eb0ad5) (w 0x238a410c4930b99 0x12d208dc11b0f3e 0x2ca454c4841826e 0x217e1978a1712f2)) (q (w 0x2d3426184c516b9 0x25e40be84d510be 0x9aa261c32f142e 0x2c543da40ab8156) (w 0x318242fc023004e 0x1bac1ec48618926 0x244e6bc80aa916b 0x4c6098813d0c75))))) (q (q (q (q (w 0x2c824a3c22d1569 0x20e2525c46f015a 0xa644df46dd8dba 0x88418a49bf819a) (w 0x2aa60a08d0a9533 0xb140d4c20f0351 0x50454c420f8526 0x108258ec80b109a)) (q (w 0x2012594c023004e 0x333259dc811069a 0x32b454c4b4d869a 0x2334249841a96bb) (w 0x83a5b2c31d063e 0x6a41454c5d84ca 0xb6c630c265058a 0x112c2d482a70ba2))) (q (q (w 0x46c4018d2b07ee 0x110c48a48039d1a 0x2a846924c77925a 0x110c656c91b11de) (w 0x31dc22085d911c6 0x200e08d8e8d1006 0x2b564b6897915a9 0x16d40668e91041d)) (q (w 0x9941fb844b11f6 0x83c2498438841f 0x174456a8719096a 0x11bc05682f7113a) (w 0x3182107c8150282 0x2b5435c8b1d05b2 0x1744405846f015a 0x20445508e288897)))) (q (q (q (w 0x15d624983e30aea 0xcac2ba844b1a55 0xa9c21d85a90892 0x110c404420f841e) (w 0x32b463b432b902a 0x1104471843b0886 0x176408d8803041e 0x11242fe8da8841f)) (q (w 0x46c10788370876 0xf9c56e420f91d6 0x5b40bd8d791b9a 0x35545da86390c76) (w 0x1bcc38f82ff0602 0x23ec220c76f0ee6 0xd44236843914ea 0x23843e4883712aa))) (q (q (w 0x110453a4439921e 0x2334478892f08da 0x2c3a220c7b5120a 0x2d6c4a283ff0a7a) (w 0x23943e6861d0986 0x36ac1a8808d0602 0x157c2b089790daa 0x311c37e8701077a)) (q (w 0xfdc1a68aa110c2 0x11041f185a9054e 0x236132843b0892 0x23f2225c3511295) (w 0x112c695808d06a2 0x10e4224843b0882 0xfdc21c843b0dba 0x27ac1e484b2811b)))))) (q (q (q (q (q (w 0x1dcc09b81490e3e 0x124c53a89df1952 0x110c3d944398b7a 0x23ac04688e30883) (w 0x21e2046c11b041e 0x21ac43a85fd06a2 0x1124221886d1ae2 0x21dc43d88730876)) (q (w 0x236465811b011a 0x22bc55083511a45 0x112422188b11156 0x22cc45b820f8876) (w 0x46c04688bb117e 0x112e14c89ce811b 0xa641308a971259 0x98417082748a7b))) (q (q (w 0x26fa2b0c08d0532 0x14f404645758b6a 0x14f41a889548a7b 0x10cc48f453d8ac2) (w 0xb846f84433925a 0x10ca170c91f016a 0xb4c44e44338a7a 0x2aa4195456185ee)) (q (w 0x16f405a8df10ac2 0x10cc2498955123e 0xb86046853d05c2 0x13aa195c44b1a55) (w 0x2d64263855f17ca 0x202c0a0899f0976 0x1cc438f82ff0a6e 0x11b453a87690ee6)))) (q (q (q (w 0x1ed4466892911e2 0x10ec14c8261125e 0x10ce19584490b52 0xa641308d371a55) (w 0x11bc37f88608897 0x23f440b834d0282 0x124c22583511296 0xcae224832b0866)) (q (w 0x16f42258aa91011 0x37cc2498d2d1242 0x10ec221832b18ee 0x232c046811b05c2) (w 0x22dc10788ba85c3 0x83e08d82e11166 0x9845ab42e192ae 0xcae2d48a8d0fa6))) (q (q (w 0x161c377818b1871 0x3ac44f8add183a 0x256423689e90126 0x248c1f1834d0656) (w 0x1124221893111fe 0x2534170843b0b52 0x46c046820f127a 0x39747368288811b)) (q (w 0x1040a980ee81d7 0x83e19384148083 0x30aa170c34d17cd 0x165416582d70726) (w 0x3ac146810311a6 0xa8c0208e5d0512 0x394c276404184ca 0x1bec398841b0b1a))))) (q (q (q (q (w 0x2340208d2a81d7 0x1ecc109878a8083 0x10ec02088650e6e 0x21d2020c8e30886) (w 0x104454432b9ae2 0x105621d87368083 0x230c550823f11bd 0x32c01584490546)) (q (w 0x238c046841501da 0x10608d87210082 0x31142fe846d0019 0x230c550834d11be) (w 0x105424980930f66 0x10439084430892 0x238c3cf88e30236 0xdaa020c8eb1196))) (q (q (w 0xc94557408d8d9e 0x12445d8411b8b3e 0x105604184b8847f 0x11c42318b5d0711) (w 0xbfc2de8a750bba 0x1d8c39e44338602 0x33408d828c8897 0x389c4ae89ea8a6f)) (q (w 0x4c44a383148a7b 0x96c676413185fe 0x1b5609886cf9226 0x1b7613283ef1379) (w 0x24143da88cd0da9 0x1d8e16888588e7b 0x1b5636086a50da9 0xfd23cfcafb0eea)))) (q (q (q (w 0x48c20e43f588b6 0x211c550885488b7 0x1cf44054803909a 0x16e239ec6a50d82) (w 0x238c2d482a70082 0x21ee1178dc28083 0x20444098aa11009 0x22de16c883c9167)) (q (w 0x22fe122834d1875 0x1ef446a879f101d 0x3aa469c9451212 0x3042075c6fb1bf6) (w 0x249c42688ff8982 0x16f4497882d1252 0x62c45f4913925e 0x16a42b5828b017a))) (q (q (w 0x2c14277493184c2 0x162c2c3898289df 0x200e4018852928f 0x14da195c32b10e5) (w 0xa407945378546 0x25362ac8b6881e7 0x17363fc85cd10f1 0x10724acc3510019)) (q (w 0x60c13949839c12 0x185e30b8638937b 0x21f617e82f710f9 0x22124dfc2fd103d) (w 0xbf444549cf85fa 0x2a5e17e8890951b 0x1052020c0411b29 0x161c720407f80fe)))))))) (q (q (q (q (q (q (q (w 0x10445444158dea 0x1bd609b8dec8083 0x2732557c0ad12f5 0xbf44464b0584c6) (w 0x2c7603e84ba961f 0x9f2581c3e71605 0x263453a4b5d8562 0x2ec62498cfa96d3)) (q (w 0x30c4214812d1979 0x1d84209834106b2 0x1cac6744bb58b4e 0x9aa5f3c5190bb6) (w 0x239a60ec75d02e2 0x239e28e82291426 0x932509c09d17d9 0x2745814bed815e))) (q (q (w 0x2fb44d584069607 0x21024d5c0af066e 0x5840ce4841892e 0x14741e78778833b) (w 0x2fb6058878a8ef3 0x9542cb4c3984fa 0x1bcc62b83fe8b2f 0x30bc4324c3b8e52)) (q (w 0x24bc60088fc988b 0x30ee61d876e98af 0x2aa63bc1710015 0x32b631c863b19de) (w 0x217265ec8b30e6d 0x1044754ccd85fa 0x28965128ad88083 0x33b64c689730bc5)))) (q (q (q (w 0x33be17d8de7195d 0x8c3d88e430f09 0x232454787dc99f7 0x1f7a685c31f0636) (w 0x21845bc4d1f8082 0xcec1b283610972 0x2c30786470d8a 0x96412d8a8f002a)) (q (w 0x96c58140158b22 0x124c324833b8192 0x25b459a46479922 0x121c2a585e68d8b) (w 0x152e2c58270890f 0x70a581c6f516b5 0x41472441c3834a 0x16a41328b2d1cd6))) (q (q (w 0x220c243c5d1090e 0x19b62ab866c965b 0xbf459acb2d1089 0x2d6e47182f7113a) (w 0x2b7c05e8aa70fe9 0x28d256fc5a9154a 0x13ec01b8bc9119e 0xb141528c2b1036)) (q (w 0x16a4132828d0526 0x32251acb2d107e 0x1e18e800710c2 0x33ec552801501d1) (w 0x1afc37d86510e3e 0x39440c186b70d76 0x28c453c8d0b08d6 0x25b44bc8ad516b6))))) (q (q (q (q (w 0x347c0a380a90082 0x1c51a401585fa 0x2e9c55a80bd0c92 0x33ec55280e9047e) (w 0x193c38c8e191ca2 0x10400a86b90dfa 0xbdc44e85d10152 0xbf44718d1f028e)) (q (w 0x1b7a003c2ff0602 0x72c00e875d0cda 0x201c1628a8f0a16 0x163c2c885e70f12) (w 0x11bc23582530b16 0x29e46858b8f08be 0x25b44bc8ad51462 0xcea00ac5d10152))) (q (q (w 0x2a9a109c21308de 0x1fec3fa85a904ca 0x2ad405e86490426 0x33ec5528ba7045e) (w 0x193c38c8cdd1c32 0x10400380150d72 0x51c17b889d0152 0xc0417e88e31a3e)) (q (w 0x60c29c85e6800f 0x25b456a8a7908be 0x20d200ac5d10152 0x99414682a50bfa) (w 0x2a9405e88830b52 0x2cd45be80150c9e 0x38a200ac1470152 0x191c25a423f88de)))) (q (q (q (w 0x1c6418a8cfb154a 0x8fc56a86b90c9e 0x1040038015047f 0x51c17b889d0152) (w 0xc0417e88e31a3e 0x326c3288ade800f 0x1fdc72881810d76 0x9643c488070ff6)) (q (w 0x29e4685846f04a6 0x25b44bc8ad51462 0x192410940158152 0x2a945d38ab50fee) (w 0x1c6470c8e5119f6 0x2a400a86b90c9e 0xbfc18082fd028e 0x1c16c82db047e))) (q (q (w 0xbdc44e82fd0602 0x10468f80a9028e 0x1e3d988cb11c6 0x32da00ac6e30ca5) (w 0x1dbc53a8bd31916 0x29e452289710286 0x2ee2109c5bd0152 0x25b46d3826d08ce)) (q (w 0x25c42338248847f 0x1ae45ed8c9b13d6 0x2a428f850f047e 0x1a945ed8c9a8493) (w 0x92453587750d82 0xcee109816d02f6 0x347a019c03301d1 0x193a003c0071cde)))))) (q (q (q (q (q (w 0x1c465446b9b4e 0x5f40ba8388800f 0xe9c64c8d788713 0x1ae4287896d131a) (w 0x8bc0bd8cdd14f6 0x17b425680848a73 0x11c466f84fd00a6 0x270c4c68a75074e)) (q (w 0x1adc35c86bd14f6 0x2945ed822d006e 0x327c1398633156a 0x91a029c5bd028e) (w 0x39a042c75d07da 0x337c6f443ed99c6 0x19b60158c5c8c8f 0x1e45480070f65))) (q (q (w 0x399a430c20909d5 0x28d630e83df0dd6 0x1c640a28b1d0d39 0x1a76054846d0d8a) (w 0x2274130829b1399 0x2a9e0038864939b 0x213256ac0111349 0x135c46a4adf9336)) (q (w 0x2e9258ec3210636 0x2d844414b2d801e 0x2a9c5bcc2fd16b7 0x6943904bb991c6) (w 0x281e1e78a069793 0x2ee65538d2d1771 0xca5e9cc3b0bb5 0x30a44224033814e)))) (q (q (q (w 0x177c4c78cdc9877 0x32de14d8d949933 0x2da62368b690e31 0xbdc671cc3b1139) (w 0x145c0e781f299f7 0xfc1e48b59165a 0x39c05180a71972 0x18ac32480c9154a)) (q (w 0x296c1108ab50c72 0x1bcc66e8baf179e 0x1dbc36086270d2e 0x16f467d85df0eea) (w 0x2e9c18082ff05fa 0x124c23681470976 0x20c64c40c9998a 0x32dc5b484bb0192))) (q (q (w 0x16f40038865028e 0xc441fb88e308da 0xc4402087df0bd2 0x8c32540c98bd2) (w 0x2ee4064800c839f 0x3262f4831107ee 0x40432d82ff0591 0x2b743ea83e70eca)) (q (w 0x9e413a809305a6 0x1f8c3c282bf04c6 0x1dbc37987750cce 0x29d43b9871f1082) (w 0x24c5c78d2b08da 0x355417e87db13d2 0x3004379871f0fc2 0x29d43f3876f0ee6))))) (q (q (q (q (w 0x17a4188804106a2 0x20c0e7462b88da 0x193c1f38cdd154a 0x124c51b889f0d72) (w 0x2e9c66284bb0126 0x22741318b6904f2 0xbdc17e82ff0602 0x19260a3846d0b7a)) (q (w 0x1043f7462b8c56 0x192431583110bd2 0x192617e87da8c57 0xc442f480410536) (w 0xc4402087ef0c56 0x73c073464b8bd2 0x2f6c66e8a5b0366 0x1dbc36086270de6))) (q (q (w 0x11b41a88a750eea 0x243c14b8837028e 0xbfc17e8cb7112a 0x192c31580c90602) (w 0xc441fb800710ca 0x79c18a462b8bd2 0x194433086bb0222 0x11bc05e8aa50c9e)) (q (w 0x21645b688170ad6 0xb4416987f1112e 0x9e413a809305aa 0xb545ad41e784c6) (w 0x22740f3829b112e 0x2e9a0f3c2fd05ee 0x79c47142758e3e 0x32431583110082)))) (q (q (q (w 0xfdc55340c98bd2 0x232c06485e90622 0x79e21b837a8193 0x225a315c1430c71) (w 0x192e17e887d160a 0x40232dc2d50ec5 0x2b0a228c45107ce 0x14746d147638b66)) (q (w 0x156469e484182f2 0x123422f84be954f 0x131c4f544bf8afe 0x15ec274839d07a6) (w 0xd342ac85c70afe 0x2c1623385de9587 0x2d667108ddf0e7d 0x2da618e832109d1))) (q (q (w 0x313a5dcc4770e11 0x1ca42e74c998452 0x33ee51e85270ede 0xde40fc83db049d) (w 0x1144f9820d12c6 0x29c426e85990782 0x180c22385b90eda 0x1141e0834883f3)) (q (w 0x33fc202420d92ca 0x27546ef8afe849f 0x1bcc394840286f3 0x146419785dd0ede) (w 0x26a21edc2790126 0x10162de86d50eea 0x1f7a4b1ce1d0335 0x27ce2d480c918f6))))))) (q (q (q (q (q (q (w 0x35040ba8d9b0ee9 0xc043344c7b845e 0x33fe11782ff062a 0x342e4dd898f1351) (w 0x9946138d290fed 0x5ec0b682489a3f 0x23043d482498426 0x2f40c58ab311da)) (q (w 0xbfc180828d0516 0x2e6443280a9182e 0x16f468581c11a3e 0x156411785a90192) (w 0xbdc44e800d04ca 0x23fc4a04ab393e6 0x26a469488129a4b 0x23e401e8b6f0eea))) (q (q (w 0x37e442a82211806 0x2dbe2de8d2b0b52 0x9b41988bdb16f5 0x19444b68c230d76) (w 0x308405e80e50c9e 0x24343e288dd0152 0x2e6447c8d2b007a 0x2acc4a88b6f10ea)) (q (w 0x2ace4f985a90192 0x2dbe408856116c1 0x8fe4c68c8b047d 0x1a0417f8bdb1c61) (w 0x5b423b823f0d72 0xf41d88b0102f6 0x21cc0548b9911ee 0x16f41178d0b16de)))) (q (q (q (w 0x242c46c894b1292 0x9fc0648ab30f82 0x206a1d8c9f30b52 0xbdc44e8c270382) (w 0x2ace41a855904c2 0x87c3ba86a51945 0x29ac0c281730466 0x1d4c4188dc9182e)) (q (w 0x20a4411878d0bd2 0x20cc41a85591072 0xe457b4753903a 0x143c6478b6f8286) (w 0x38a5bdc559182e 0xc4c64686558caa 0xcc411f4c278602 0x2c0423b80a91846))) (q (q (w 0x2f46138b7a8663 0xbdc44e8265051a 0x209c580847708ce 0x2acc40e80a91732) (w 0x20a441c88351066 0x27cc1d8878d1046 0x34fa1d8c0c90b52 0x15640e0883f05ee)) (q (w 0x27ce6e3872105fa 0x5ec6bc809d047d 0x1a1c36f81bf1567 0x15fc3ac874f1bfa) (w 0xc5467f808100f2 0x143c20280c90956 0x2dee1178c170a3e 0x1bb45ca84bf0bbd))))) (q (q (q (q (w 0x1ae435e89c3131a 0x111c0ab8b7b0d6e 0x8bc2de80c90fb6 0x220420287fb0ab2) (w 0x92417e88870f32 0x217460b82ff0602 0x15643cc88871102 0x55e54b822f05fa)) (q (w 0x20941d889f31b8e 0x12fe17e8896880b 0x2afa1d8c3b1080a 0x1b7c040807d1566) (w 0x177c2bf8467191e 0x1ae435e898d0dda 0x1e143ee87e316f6 0x147c28785bd0fb2))) (q (q (w 0x1f61178559182e 0x156460b824910c9 0x92618082ff045e 0x8401284ef0379) (w 0x308c3994405804e 0x92418d886316d2 0x9261178559080a 0x13be5d089d11759)) (q (w 0x8bc277824900f9 0xdc562407d8b7a 0x1d3c11181bf0afe 0xf456242498d02) (w 0xa9c03e47e3806e 0x1f61d88cb702ae 0x8bc17f83010675 0x242c46c88730fd6)))) (q (q (q (w 0x55c153807d0f82 0x1f646f83b1196e 0x28c452c801d0eb9 0x1dd43b786a50de6) (w 0x7605484670bbe 0x305a0abc3d70af9 0x2ad400e8c8f0a1e 0xbfc10985590b7a)) (q (w 0x1d9c11f42138602 0x84c0a183150d72 0x11dc58042138152 0x2cc2109c213047f) (w 0x760548467003a 0x1a940e982591461 0x1da43ba84c70a06 0x1a241148c8d0e12))) (q (q (w 0x8fc66782330c72 0x84c1198ab5003a 0x16f417b82ff0602 0x1f4412401d8ab2) (w 0x9cc4b6824880fb 0x1bb4263853083a7 0xf9c34d86a1048e 0x1c1c6bc875d1936)) (q (w 0x5f40ba8ab50c72 0xc040e9816d02f6 0x8bc2ac80a905fe 0x37a0e9c0c90956) (w 0x1aec3288683170a 0x37e0a18bdb006e 0x74a109cb3f1461 0x15ec2bf839d0b8a)))))) (q (q (q (q (q (w 0x2ad410986a10dda 0x8bc17f830101be 0x227413280a90ab2 0x16a415387f105ee) (w 0x21e43e688e51222 0x252c17e88970536 0x1f41d889511072 0x74e01e81bc80fb)) (q (w 0x84e18d8d6d11a9 0x3244ad8e770fbd 0x8fe17e888300fa 0x8406e8bab0fc5) (w 0x6f40128b9681bb 0xbf45db8acf01ba 0x1bcc343830105fe 0xc545ed876f0e52))) (q (q (w 0x16f42ee87750d82 0x13ca124c519045e 0x2b3c2a980dd15a2 0x1bcc3ba8687182e) (w 0xc542de85dd0ede 0x16942ee87750d82 0x12ac18082ff045e 0x1c344b980c90b7a)) (q (w 0x32425584e70492 0xcee14d88648493 0x1f611f824900f9 0x8fe18d832109a1) (w 0x1bb40de80dd0b01 0x1dbc3b886870de6 0x1dd46a840dd8eea 0x8bc277807c8493)))) (q (q (q (w 0x3446f88250b7a 0x5e42a38c9880fb 0x1bb435d8683045e 0x2efc0d043b18d7a) (w 0x13ce0998bc08343 0x1f4298c6030191 0x28c32a89a880fb 0x3a2c61545478272)) (q (w 0xa2c63082c30baa 0x2345a8465584ca 0x13b40d884d4811b 0x1adc35c8731142e) (w 0xeec4db47e38982 0x13524adc3b9077a 0x177c2c7876f0e52 0x61a4e8c5bd0d3e))) (q (q (w 0x340412c825b030a 0x28c453c8a6b147a 0x1be437986a50ede 0x27ce16c8846830f) (w 0x1f606485ff00f9 0xabc00681c11875 0x2d644e74a598ab2 0xabc2de83db11ee)) (q (w 0x2a5a1edc00d04c6 0xf6c2228d7d16c6 0x34ac38682af14b2 0x371a1edc07d0192) (w 0x296647c84451c42 0x2ace03e80c919f6 0x258a1edc3db11bd 0x2d2c012816105fa))))) (q (q (q (q (w 0x8cc10f83b70e62 0x335c5538c0b0ed2 0x156428c85bd14d6 0x2242562c1ad12c7) (w 0x1fac22382fd1c42 0x1922568c07d0192 0x2b4457f84471abe 0x1f4562807d0192)) (q (w 0xa943244ad1801a 0x1f456886498572 0x2b16562807c95a3 0x1d7464d84f31c2d) (w 0x29e4518818502e6 0x1f0446c887314f3 0x22141978a629663 0x2cc46be8d5f10ba))) (q (q (w 0x2e8417e82ff0602 0x270c36086a50de6 0x29ac3b487750ede 0x14642de807d0192) (w 0x29e2562cad1158a 0xc0442e87991102 0x1a945d082fd05fe 0x1da43ba89c30d82)) (q (w 0x29e628c85bd14d6 0x29e2315c1330c55 0x2b4403e8ac5054a 0x2b162228e2094f3) (w 0x38942e785911621 0x25e450b8ac511fa 0x2d2c39d87330d4a 0xa2c0c581a51296)))) (q (q (q (w 0x225c2d482a504ca 0x1f3403e80c905fa 0x29e443c891111ca 0x38846c941a595a2) (w 0x1f406484470bd2 0x746b04a798fd2 0x23543de85e91b26 0x25144388a791212)) (q (w 0x34ac1ed807d034a 0x32473e87ec834b 0x29e617e889300fa 0x173c6ba8e4509a9) (w 0x1a844b8897f0ede 0x97c0c38a631426 0x2b1455988f9065e 0x1f1403e81ad0192))) (q (q (w 0x371c26088dd121a 0x25246af8dc6830f 0x250443a8a79030e 0x1f41ed81a512a2) (w 0x2640538be2830f 0x696197840309a2 0x3220c3c531030d 0xabc3ec425f8bfe)) (q (w 0x61e12f818687b7 0x227212fc2b907b5 0xb5443e43db8606 0xd746ac81868a63) (w 0x1f662d38cd48b9f 0x230a509c2af010d 0x7e442e4a63958a 0xc4417e825f0fb6)))))))))) (q (q (q (q (q (q (w 0x1fea0fcca6307ee 0xabc5cc8d3115c2 0x225c42e88850b7a 0xf8c53182fd10fa) (w 0x173c53181f9151a 0x7e6064807d030e 0x16e4531c2af10c9 0x3240fc85a7086a)) (q (w 0x7e606485ff00fa 0x221c3cc88810039 0x36043f04a79912e 0x32403e8d95158a) (w 0x192603e86490b9e 0x23b43d488c10039 0xbf453c401d91fa 0x296400e84451c42))) (q (q (w 0x173c0fc807d0192 0x7606485ff0c92 0xca45358a39151d 0x7e626e84e10a16) (w 0x7606486030039 0xa946c083790fd5 0x1f6c15c83788b9f 0x7417e85cf1122)) (q (w 0x17a4064807d030e 0x17a41bc87208b9f 0x3240c3801d14c6 0x17ac612437980fa) (w 0x2c5420e80e5184e 0x35741f1828d017a 0x1d3c23b846705ee 0xcc458086fd0c9e)))) (q (q (q (w 0x1f0446c89491252 0x357c3ec88f71216 0x3242d482a5158a 0x173c054801d00fa) (w 0x16440fc401d86f2 0x29ac3ba86a51462 0x7417e889314ce 0x342e78379030e)) (q (w 0x32430180c90bfe 0x34f41178962803b 0x74471407d8ab2 0x61e2d9828a8193) (w 0x9ec13189a10fed 0x43400c875c83f3 0x1a9433380ab04da 0x8cc09e83148157))) (q (q (w 0x15fc1ce83d6827b 0x1b9c2ac8ac30af6 0x96c136427b8c6e 0x1c8204ec09d0663) (w 0xe7615183798ec6 0x37821ebc2d5116d 0x16ac27c43c18782 0x16ae2d78c2089f3)) (q (w 0x3a1a2e7c5af1cc1 0x1664684429f853e 0x19262e88e6a8b33 0x29323ecc26514b9) (w 0xb6c24347eb8546 0x22de1908be2890f 0x2cd2038c0711659 0x112410649a185b6))))) (q (q (q (q (w 0x1b8672e86e0841b 0x32a229bc5b50a6d 0x10bc1434a3188c6 0x28e62188d8e850f) (w 0x14f2526ccdd18e1 0x2f4451a453d974e 0xa7e2da829e946b 0x2102038c02100e1)) (q (w 0x16cc1434841844a 0x16ce10b8646850f 0x1fda323c3e30d99 0x93a366c2db05b2) (w 0x1912127c3350a36 0xba4710464587ca 0x273617b89cc85d3 0xc5252cc2970ec5))) (q (q (w 0x297609c89bb178a 0x298e49780cd0fe1 0x299e013802509d9 0x177a53cc0b717fd) (w 0x2a3e26084d50e56 0x323c6d58ab91955 0xd346238a310abe 0x157c23884389567)) (q (w 0xbfc1a68c471566 0x163c5718a6a8873 0x2ace2de8c070a32 0xb5c2cd866d064d) (w 0x286c1e580709573 0x14840ba8c0518f6 0x1021e5c22f0b7a 0x5f45594a1b888e)))) (q (q (q (w 0x2b4615389c49587 0x31ba570c79b064d 0x36542f483111436 0x17fc44b4a1b8fbe) (w 0xf4c24d4ae385fa 0x15fc5ca850f0a3e 0x1cd43a6877d0af6 0x1cd62ac85bd0e62)) (q (w 0x17542eb8343081d 0x286c471440f8b36 0x2cb62f584e89437 0x2cc65b082d11a55) (w 0x2fba59ac52719f1 0x35ec13e4b3f8a4e 0x21aa5acc2e516a3 0x149464a4b7b803a))) (q (q (w 0x113c23e4b85865a 0x1644732869f0a26 0x29ac3958c54889f 0x1bec24c841a972f) (w 0x96412d8769190e 0x5f44e8869f14ea 0x2f6c64f8ab48d3f 0x106c38286c10d4a)) (q (w 0xd3434f847d089a 0x2b2c2278b970a26 0x113e0be8b85007a 0x2e0234fc01d0f65) (w 0x91409880e7031e 0x1dd439886c10c4e 0x2a3c53a83330ed2 0xcce09c803d0b7a)))))) (q (q (q (w 0x1cc4274855f191d 0x6ec0c780c49703 0x193433f809f01ce 0xccc234847b1702) (w 0x4e455f821b045a 0x63e1a6803d0982 0xcce22683e90835 0x34045928525191d)) (q (w 0x285c4c681990837 0x2afc073822d0c9e 0x1d825c0c03d0272 0x16e25ccc45f0172) (w 0x16a421e833b8676 0x2eb605e856a9757 0x2e060c78b8110da 0x2e045338015175d))) (q (w 0x241a00ac1390982 0x2e061de8905188e 0xc6c4688475151d 0x565c085bd002a) (w 0xa6c547c2e5158d 0x21b4489880b04c2 0x98414d8ac6977f 0x2f06437880d17ae)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,9371954912322101698613),(5,14499438098204019703812),(6,2064508),(10,1526533194951832599889502338848691547014097127301596815385),(14,136897721180225),(25,10330559509787811454981),(31,9740205152083120300036),(32,139653010686105),(35,7969898772232433631384),(36,60453080175277038141374608),(37,90673421170501635002310673),(41,28135322786097289802099921201561095216909733011462),(43,8707786544080424902813),(50,14942214005766452543494),(54,64986552030362043277246598),(56,23576857594766550171230217),(62,4686036006804967432257),(63,1585320401456996369),(66,4605644272167958963723432663503527904781844484),(67,900821091886612632),(68,7971868421698958719153862389284900),(69,72845197015620544632070284),(70,255046176163273530138478059528),(72,15237393441090730926099),(78,169330495365139),(79,10330361346456203501573),(85,8783266302721597408151757046054918),(95,10920657160113913798661),(97,1582191373794443236556237485244420),(98,1764762774112797123438590556241924),(100,8523522113),(103,628941247846624910751009652919),(104,74356907868128918665347224),(105,117658348617879),(109,89462281723582112703127575),(110,34803267878063777689925526519119195990438868926489),(111,4989925902352286639247541191999505),(117,124828380101244950369984582),(121,7969822186296669536391),(131,119857371897885),(141,972895729294401689),(148,117658147291287),(152,980545229865414659284123492358),(158,1441214007527841809),(159,12987016787981905403921),(165,1582186419313723367543556622385158),(171,61151302975540655438302022750599249936),(173,9187491964736656031880),(180,129358678485806842428817443),(195,1040432681274720422),(198,1582191373794258791636246970105860),(199,95044101595972145289824682647868235486519614486290438),(201,487302628405056773691409991461559163027462),(203,17115392637104586048600636859390935044),(204,1603340847884836900),(205,10846928735012546469922),(206,10847144907794660253733),(207,10847144912193109426215),(208,732949363068065809792615391240),(210,3969995447304090084824900767981379097775513606),(211,1121523314097307816),(212,126455314186407),(213,126456052408487),(224,4686036006805436899373),(225,1121523313090625705),(231,212949262803023434589264822288),(233,10920801280799883444249),(243,9187446936989941137544),(246,6085460710890110692861538700902412),(252,842272646053068828),(262,75264044941181911750221977),(263,120960574455942),(265,8412278309691880546345),(268,13577312605488040763437),(270,21103786607843360405955800021114101766),(273,10920801280799883427865),(283,517249968874847473924858423823256049025030),(284,869292046472691846),(285,1085464828586475654),(286,869292046204256390),(287,195720318328899),(289,1085468676877262984),(290,13208332683068834390054),(291,1860053722890649650),(292,237509880569981),(294,11363649242107861958661),(295,881516070835277074011989319700),(303,1121498023382646808),(308,250081721547025668301748600840),(314,235851754364960),(317,275402995014725828041360895040092512222070843512061958),(323,8523364153085176258743),(324,101167352037526),(327,1107986675685277831),(328,1535786853339791396),(330,869298094457921684),(335,968380035307593881),(340,106115422920873),(353,103366643761306),(356,14794640053176776130566),(368,108211478892378172974243878),(372,1121523313090568345),(396,67),(401,1613958),(402,199),(403,1728646),(405,594280739987717655566857543732),(408,169328347611155),(409,1540282205959020614),(412,207996898847158477818741964804),(413,1121531561642483764),(414,11953940565911115702276),(417,1053968221517553861),(418,116561924391109),(419,8412688192243150422164),(420,8412688191692790612104),(423,179226167279687),(424,572025878663061589),(425,179227241136199),(427,14362935495),(428,15436677319),(429,15436792007),(431,17114816570),(435,12101573072442572193860),(444,828762948696875110),(452,18611402986106112290205841887171256357),(453,1679494),(456,1794182),(457,1925254),(458,1135036313747824796),(459,128657491853447),(462,824256599686324326),(464,1531270608053706772),(467,980563363679120083354257047618),(470,1876102),(472,794831862682025160520887541801),(479,72543814291110806080848008),(480,136903493476536),(481,1144037465621479582),(482,1080995317913796782),(485,1416267480067082687889164068472549448991621148),(491,1139514622123343916),(492,12396716465226405969936),(493,12483289143),(494,1148520721598988442),(495,2576128492272046993798200480104454),(501,262469585527588075253608267780),(502,871594416043372443829702672401),(506,117661972979867),(513,107606942218116409841975316),(514,495452587081146375),(518,125908645748885),(519,9261296970277639069883),(522,1535795100147032132),(525,517250301749830651917089701744900883742726),(530,999917878962077846),(533,208922041376893),(537,34714232178724923062203388365883866148783446630406),(540,172884213672599254590666437493296728449030),(544,136903761535060),(549,36558151411978556035592787819758747782),(551,778601280274203826465904614036597920029402172903739564038),(552,10404346509174138716187),(553,124826092304153396034289690),(555,9076793500193768792262),(557,1540282755446358047),(558,8191345281055680061597),(560,63473212966840620113051787593081520194),(565,1265580220942295060),(574,2150173130585465956269840052797468),(579,9335174000420867907741),(589,2576128491667288936085706539925510),(590,12913288357932669026334),(591,12913288357932668993566),(592,12913288357382577635358),(593,9408965512754617917655),(595,1008928926708973726),(596,7),(607,1135007170179334209),(609,69288058043844768866875220448814374918),(623,132506520682669),(625,125908377247917),(631,572024230469296176),(633,119686534126683053747281926),(636,1148547113099509926),(639,65289853292827638014066824),(641,124826092376219787239112746),(643,1067482316921069746),(662,15385039467768126275589),(664,9334903781694312013889),(665,16980467941),(666,15772459181),(667,972895729294319769),(668,1393962651480534391648239238504754077455556614),(670,3925075450783760361635158911722570020099850246),(672,1139545959749345463),(675,37783433251352851240919062),(677,1387176308752285716),(678,1135039063399366828),(680,15503646889),(685,13577312601638340780073),(688,851279845912469569),(689,13503521126143666995246),(690,13503584177088541573166),(692,4645228937543838266731478532915352),(693,136901480063126),(694,1144046262788374702),(696,126941897095542867908812885),(697,38388006967742994066366513),(698,118209782390937),(699,37726371512884956802973384372658518878577282498566),(713,1896082519909613618),(715,4612235504314862706717),(716,127005875396777),(721,16712130686),(725,1148520721666203798),(729,517249968732870609721648218416342255255558),(738,2576170576490284032236265043787782),(739,4685981958111075426377),(742,623976187217670478344699256884),(743,140201826934967),(752,4612172462718655553572),(775,14351864145614343290884),(776,14352044320389790793794),(777,7121289989798959063200),(778,14647012050793696116740),(779,20771337609745775615846075549136060422),(780,14794766178158820032578),(781,15089733908562725355524),(782,15089787958356128956422),(783,2398342471100536193044),(784,11400650846886330859556),(785,3481897),(786,37782510914150816641482772),(787,3547417),(789,118477608307068424572575750),(790,3350793),(792,3219725),(794,3350797),(795,14351918195407746891782),(796,14462598659850004201478),(797,14610172612439680614406),(798,4259943249667425808316423586957961873439662086),(799,127243058301481241373081635),(800,3726625148993387438105),(801,124825206662251983023669283),(802,129661795582611912733138970),(803,32702359267595289713600295000233718136685224574980),(804,1139513522008596634),(805,6789221573771622580289),(808,3449113),(810,609136019499852982440376467610),(811,1711436586065731685),(812,3219739),(813,851283146057941036),(814,3350811),(816,3416349),(818,3514653),(819,3547421),(820,1947304454500553425822304321011718),(822,619044377066945490596765433991),(823,128452869835063674763231274),(824,1878068121400131634),(825,95668115996806),(826,3252517),(828,3252519),(830,3350823),(833,3449129),(834,1391638675888324644),(835,3547433),(836,3219755),(840,3416365),(842,3481901),(843,3547437),(846,37782510914142569163333649),(847,136903425777729),(850,3547445),(851,3383607),(853,2941239),(854,3547447),(855,3383611),(857,3350847),(858,79),(864,3547457),(865,3187039),(866,15384998935372285378580),(867,3252549),(869,3252551),(870,1139514622123278364),(871,119997251088368065889673222),(873,3449161),(874,8782597818727640525625098340900870),(875,3514697),(877,2292174757820739162940198795452420),(878,9335160505017161965751),(879,14610298737421724516418),(880,532372554500314458727791304864),(881,3481959),(882,15053020595190753755202),(886,3481969),(888,11363649243207575085076),(889,3449173),(890,123616244075262640916799494),(891,187475122028636),(893,3383639),(895,1544788004811014176),(897,3514711),(899,3219821),(900,14499618272979467206722),(902,1867876),(905,1031445275377049801),(910,2892105),(911,3514721),(912,1884262),(915,1878069771338817572),(916,3449189),(917,3121509),(920,3383655),(922,488666582928481725111275500489221328977926),(923,1753174),(924,4003153924592726426188447635123972493644734530),(926,1072120757308444856156907020329),(927,127006882062505),(928,8412471988114417819676),(929,119697676230353639839383581),(930,802215371406632653983806726148),(932,2150158272584468679683760567369732),(937,41875550215051059881949171151882485785),(938,135802304028826),(939,279807093454676733519435530269),(941,4612235511464171552818),(942,14647012061241271173124),(943,65289927305007552445276183),(944,1121517267924459668),(945,1040432681274720425),(946,85838345315541998721253396),(947,2398315446752919101445),(949,99136086609449551411879961),(950,15369666760),(955,3137845),(956,111225344823623436009480237),(965,1277980),(974,837765198806908986),(975,21104029974469940051260169932947824646),(977,13134590743870720811049),(979,1416267480067569535053966754091104943032442886),(983,1337631218984419376),(985,1736788),(1004,9224218816401340883101),(1007,1245208),(1009,97020097508255225272934409),(1013,9076622340864785719440),(1022,7121294495048188510236),(1025,594280739987717651168811032620),(1040,4686035998007800373277),(1042,1376296),(1056,4685981958111746170921),(1058,1409068),(1071,188030850342919),(1072,1612349146651181103),(1074,1474612),(1085,309521886228262392466546106409),(1086,102266796236865),(1089,1490998),(1102,1523770),(1103,4612235508165166907412),(1105,569521335108098185618378334308),(1108,1572928),(1113,594280739471010633980314312732),(1114,15053047611840581402640),(1115,250093812170447533423001124868),(1119,31133566520765789206003734),(1121,1638472),(1122,13577312604387119833129),(1123,12482781239),(1125,1835104),(1127,2292174757820739162940200003551238),(1129,5111731767930927968618614777880617),(1131,1914069978505052168),(1133,2695449),(1135,1966192),(1137,248),(1139,279804977834492407918379769892),(1141,2080894),(1151,4612235514213554298921),(1153,954858789118541908),(1161,623991301447138662227792355414),(1176,5050775608558757388154289313734729),(1185,16644931684),(1187,554002134572900388),(1190,38387564200851425974460461),(1196,1134976931596001365),(1197,572024228724490319),(1198,12986944727088997072925),(1199,12987016787980898795549),(1200,13208377720165357772847),(1201,38388006967746293205049384),(1202,1121531561642467497),(1203,1121502422235496621),(1204,1582186420220897410657437207363590),(1205,2271823009066154195719340926566406),(1206,3416373),(1207,208915598770235),(1208,3449141),(1209,1876077),(1210,2150158270771006118228631549427716),(1211,103366241173525),(1212,3416405),(1213,169328482099220),(1214,92912021200905),(1215,3481957),(1216,4169428086948872208429),(1217,945889557857589538928645038102),(1218,1445747292828409864),(1219,2941285),(1220,959367887847833753),(1221,117110270763161),(1222,3416445),(1223,3121473),(1224,176480005865564),(1225,169328750534676),(1226,3514709),(1227,3121461),(1228,1387164214124494889),(1229,16175112365),(1230,1387137825644060713),(1231,12987070831177568092189),(1232,9335174000419122102316),(1233,959370086871089309),(1234,193140408490553001469529890820),(1235,13135468948546837192740),(1236,1711436586065502237),(1237,3726656680787848871941),(1238,250079907973828805620891025416),(1239,250080512621206049824081870856),(1240,1108009218291196117),(1241,1126035161471426738),(1242,3449175),(1243,38387896273766103323918406),(1244,1108012515215204521),(1245,11806425149668885504025),(1246,1387164214124453908),(1247,819747499681521704),(1248,103366375415977),(1249,3383679),(1250,1121531561441165465),(1251,136903694934200),(1252,116010826244244),(1253,136903694680247),(1254,9335173998221710057537),(1255,900819989555642433),(1256,38388006913697048147959844),(1257,1661896990164615260),(1258,9372067517708566831302),(1259,9076770979996407218326),(1260,228702781046816),(1261,1535780805556273184),(1262,4612172460518827106333),(1263,4612235510914550038560),(1264,1445708813008764960),(1265,4612172457769041264672),(1266,8302007727800892956829),(1267,125908645748947),(1268,136901480063124),(1269,2150158270771006118235229424582662),(1270,61146779985817524696903957444972232710),(1271,1337599329254555670),(1272,3137889),(1273,9334953325138905989164),(1274,101716973527080),(1275,119307279974472),(1276,116556689047636),(1277,37783433354953238614933524),(1278,959370087072440473),(1279,10920927384338228887560),(1280,15369674953),(1281,2629941),(1282,7121258459103539544200),(1283,34155881083312061513179161),(1284,9408852906269715611798),(1285,1711436585125978141),(1286,1531271707766587412),(1287,85838345315523856779345932),(1288,1540284404982276166),(1289,9187379368149975875736),(1290,34155881083312061513310249),(1291,3416421),(1292,3023205),(1293,8523358232),(1294,4612235519711112724528),(1295,101166412267655),(1296,136905171460262),(1297,1387138925357015081),(1298,3726683693039898501156),(1299,255045572327589054522597621764),(1300,1387138925356941332),(1301,34155954888285161131450388),(1302,1715930838434857028),(1303,1873550777608962080),(1304,563003285842878534),(1305,1387141124380196884),(1306,32154452271064085514196671098464081357266514739206),(1307,1878069770600488980),(1308,76775977033002188277243958),(1309,208915598639163),(1310,1711437685778587693),(1311,8523368657784919367830),(1312,1481701871268823048),(1313,959366238378991769),(1314,2398315446753187594260),(1315,1148519072331612310),(1316,1535756613347213332),(1317,12544222867120810532893),(1318,61151303488048738396724093338677280793),(1319,106390084321065884673318929),(1320,210565000568940),(1321,1126002723327942810),(1322,16980582464),(1323,13577375657532561612880),(1324,1040432131384688809),(1325,1531274456545304595),(1326,96720412005798554229776409),(1327,208915598639155),(1328,20771236197695339505886262748581797894),(1329,9297983254902872915992),(1330,1540282755446382614),(1331,196819494387719),(1332,169882936098924),(1333,208915733127276),(1334,13577312604388260847633),(1335,169328750534692),(1336,1121506819946389657),(1337,130857387614409),(1338,208915733127260),(1339,311984466093463846764452904966),(1340,959367887982076061),(1341,37783433354953237272592409),(1342,4169428086949006385193),(1343,14021128846213328445476),(1344,1387141124380270633),(1345,61151141045592448820792002771354681392),(1346,114861087508179586625798180),(1347,2629913),(1348,3514649),(1349,10920688689159931633669),(1350,963870384338944065),(1351,7859141737249454268573),(1352,154485746171936),(1353,10330505466592283009044),(1354,84628386370166254490329113),(1355,1035927978377003073),(1356,1441187617906696224),(1357,1441214007527940128),(1358,63473212966838806133909446304790085638),(1359,13134590743870720876589),(1360,4685981958111478079561),(1361,102762421346442267177951261),(1362,10330613566177009647636),(1363,4686036006804967432240),(1364,4612235510914549817373),(1365,93393098625440303915671572),(1366,1121531560635736217),(1367,1387155418165714973),(1368,37782068178780597851987990),(1369,38388006967745190471999524),(1370,14610393306415956623366),(1371,12987016787981905764384),(1372,609136020348403209280588939421),(1373,136897654390880),(1374,30528955996465789566951449),(1375,2398292924906760044552),(1376,1531305793096949842),(1377,4686036006804832821289),(1378,1121520015763759273),(1379,7859159753297432559773),(1380,13208440776058035019846),(1381,2398315440155648008200),(1382,170159960996650115411788221191639544496134),(1383,4612235519711582486576),(1384,1121531561441157273),(1385,100617260425342),(1386,193140408490553001469865492489),(1387,309521886043776930732528926745),(1388,169328482099236),(1389,1531291499445788692),(1390,12544348973407935283220),(1391,1085493418639671340),(1392,14161461302),(1393,9187491958687597035585),(1394,828759099801133065),(1395,869295895300251796),(1396,8302007727799416561821),(1397,7969952814327913685140),(1398,4612235510914080219156),(1399,12101501001654192971784),(1400,1396146124611698710),(1401,1955580069388444942356),(1402,1955580069388444925960),(1403,2398292919958219440136),(1404,2150175607069896720337866078683142),(1405,1711437685778554909),(1406,1711436584387567645),(1407,136904701575352),(1408,563000536660877337),(1409,17614238568164229386743457244600606726),(1410,1711436586065551445),(1411,1121499673456353428),(1412,628947897159993720095179522198),(1413,16040427691),(1414,3925312312070483527227606915794411110178955284),(1415,1008906380612730945),(1416,3791545930403809003446374208012030985399115782),(1417,13577312604388260913200),(1418,1540278907021344790),(1419,905324691513983129),(1420,1878069770264944708),(1421,1026913077574344741),(1422,1603406818917769252),(1423,9076640358562769789097),(1424,1531274456680013844),(1425,107765025243200),(1426,208915598630941),(1427,1026915276597567525),(1428,188022797295623),(1429,8855464075062946955301),(1430,13208440770560141287494),(1431,209460522156052),(1432,9187302806956578693185),(1433,968375087236792479),(1434,4686036000207561662500),(1435,52177918776150750376049100243536674834),(1436,1148555360443678815),(1437,8486403079599613861916),(1438,4612122914324446879769),(1439,309521885785522502704942096409),(1440,1148548761762881719),(1441,7464558159130790783812622476771376),(1442,12617996332616766644249),(1443,14021056788618216644628),(1444,14056991003448674394150),(1445,13208440776058035019814),(1446,15237474527328594370582),(1447,1612345298226036774),(1448,846777897163399252),(1449,34156213151728085561057297),(1450,1121523315238314168),(1451,137455463710854),(1452,828761848849604692),(1453,136901815607350),(1454,1121499673456222356),(1455,1603389776018030628),(1456,136901815623861),(1457,136903694672053),(1458,1540348728828502083),(1459,12544222866021097381913),(1460,196819964190787),(1461,2810137),(1462,1008892082800304153),(1463,2693517395127330586641),(1464,13134644785966536302633),(1465,2271892346101135253292025345753104),(1466,309519165702428380786294333465),(1467,11806208963692498034720),(1468,1121499673456009281),(1469,9187433410792929108020),(1470,2398315445104255696916),(1471,1022612829910598193043928178770),(1472,8265105185168037634121),(1473,153933305774087),(1474,4612140924325849374761),(1475,3166831055063889927389216783328923367818444804),(1476,2398315447853504561184),(1477,314473646385435442063679873072),(1478,13577375657532494487600),(1479,1531277205727518740),(1480,1261090910939324436),(1481,1603343596932341796),(1482,14093884496544566927454),(1483,38388006945228295068098601),(1484,75263565330328048379297885),(1485,119687825596956837415600194),(1486,4612235516959112183844),(1487,227057338966066),(1488,210015244730447),(1489,186922681524244),(1490,1582216129874555527191914881269764),(1491,193520556695584),(1492,1261025489930362900),(1493,1121520016569065524),(1494,136901480062999),(1495,153933775577095),(1496,106390158108042179981795401),(1497,10330469437794794242065),(1498,42208039755684025570193541756507275412),(1499,1603340847750127651),(1500,973058653721300481107919749186),(1501,14462819353825609121798),(1502,99516339626008),(1503,2810232854472241568651792816606050747477819420),(1504,616561847269154983045673353244),(1505,8032626513990533241755717719015430),(1507,564532698138107373520033136656),(1508,100616656707686),(1509,3791507817615253956627998588333557120564887568),(1510,202317723697231),(1511,186923151433795),(1513,309521886043794948981476851748),(1514,12101424440460527869977),(1516,1441187618107891729),(1517,1441187617638129681),(1518,554629177676250378731163729936),(1519,594245072691046850945888796688),(1520,628911625031406149845175746576),(1522,1107986675685277735),(1523,309521886228262389717431394345),(1524,1711436583582261277),(1525,1603340297994346537),(1526,99516071190556),(1528,2576145827663652890332513010057222),(1529,208922578231418),(1530,309519165554800374005033672729),(1531,3121481),(1532,240188780772717486579109855257),(1533,1121496924677316765),(1534,508950193501503496),(1536,136903627710648),(1537,1121520015763759285),(1538,4612235519709703151657),(1539,37783433377473433627410473),(1540,169882935853115),(1541,4612235519711716933712),(1542,14093884496544365551703),(1543,4612235519711247114276),(1544,4612235513113841344553),(1545,2892057),(1546,1715933587817988144),(1547,4686036006805437251632),(1548,38387896287285699708436560),(1549,14499438109751106387972),(1550,983017480915911197967628943364),(1551,68916889258322026468835528),(1552,1107988325019869334),(1556,102816686710957),(1557,128654404575399),(1558,32644723786275776908001300),(1559,1121499123700572329),(1560,1121518367436087494),(1561,3023169),(1562,1445717610041311280),(1563,1715938534814793778),(1564,846777897163366428),(1566,84628386433217747979804692),(1567,1126035161202991282),(1568,28412966863725374375903252),(1569,314470925711887851907893633044),(1570,1121499123163668532),(1571,4685968447312595968073),(1572,103669189516137335135698985),(1573,107598382897339361682628644),(1574,1387164214258737193),(1575,13577312605488040771629),(1576,111225344864155832655814697),(1577,1540340480276619286),(1578,13134568225872584024105),(1579,9298280510620221227080),(1580,1720444884026638427),(1581,15237506057473788289046),(1582,619044377066945490596765434006),(1583,990910679707459780),(1584,619044377066945490596832665768),(1585,75263602232841539813818520),(1586,238048629882912),(1587,194068164771872),(1588,12987016787982039982112),(1589,240189082819574328067079929862),(1590,1121531560635834521),(1593,37783433354953239219109968),(1594,9187586552426478887065),(1595,973040820109890091590711558148),(1596,17114800240),(1598,1121531561575620792),(1599,12987070831177568067609),(1600,111225861386506744732852297),(1601,238047824592932),(1602,119997251088368065889599494),(1603,2150185509078721673959301611405318),(1604,1121531561441304760),(1605,208915598811243),(1606,517249969199395741771411336494911381028870),(1607,2576128490155799620174094574682118),(1608,119696643086575924498661382),(1609,10920927384338698674214),(1611,107599010140683813456879657),(1612,13577312605488040910893),(1613,419240837358325359305714266051415610802180),(1614,119988322805688494725439494),(1615,119997251088368065554096134),(1616,972894631594459229),(1618,37783101313557162728202281),(1619,3578997151557035933713),(1621,1441205211434917905),(1622,51177326554227825285614408649511403526),(1623,435579043897361967706576557386363226685446),(1624,7139886082166854862425599756697687),(1625,208915598680155),(1626,973114565064546966433114931204),(1628,118780098020886115820675078),(1629,136904701427878),(1630,594280739987717642372718010396),(1631,75263565330344543872532632),(1632,9187446939738518765720),(1633,12987070831177568526368),(1634,106390084249006641368277017),(1635,3800421132487614578713),(1636,74356907868130567932788888),(1637,6288240240178592523154040880807956),(1638,819754096751288372),(1639,20771479616322655426023469252228661254),(1640,136903627808952),(1641,172881887523589297107181947861687311925254),(1643,4686036006804967432228),(1644,14757962764753532796958),(1645,1582203757426076486034534661431300),(1646,1441205211434975257),(1647,208915598762029),(1648,93698540183135993662423062),(1649,101167216934956),(1650,37783101313559911037378585),(1651,1657386792527208457),(1652,13134568224770857803817),(1653,982954919004746136508650536964),(1654,229263543345244),(1655,435579043897361967706576557386363226660870),(1656,12148170806),(1657,544758907139085297784979890212),(1658,14020912673430744506413),(1659,980563363679048010365646946333),(1662,12987079838376621506589),(1664,208915598762085),(1665,11363649242107258019859),(1666,114860497212369227316109332),(1667,1720444884026638419),(1669,309521886228190317278174355481),(1670,12544348967910376710164),(1671,10330505473189352775685),(1672,84628386370172851560062996),(1673,103915996815404),(1674,38388006967746293205270566),(1675,16711688304),(1676,16711024704),(1677,136902150701168),(1678,13134644792563942072356),(1679,75262532182057182394941468),(1680,990910679573217414),(1681,136897520074816),(1682,594280132240936084976028721193),(1683,1121519460839981152),(1684,1121499123834855581),(1685,12483289153),(1686,1139514621721305153),(1687,9187487458390128197686),(1689,4612172453921891262489),(1690,17114800224),(1692,102816686710932),(1693,75263454514756167123238956),(1696,1711437685778685997),(1697,309519165776233372578952298518),(1698,534854480019477870189562601570),(1699,272377942098623961824756162585),(1700,1607845547023810630),(1701,1720444885033402462),(1702,1878069771674288173),(1705,980563363679120080605477978178),(1707,12148170810),(1709,609133602681357529795976945830),(1711,136904701305001),(1713,1876135),(1714,6789226075724600008856),(1715,1121502422638190758),(1716,13577312605488510410769),(1717,136353602519124),(1719,563003285439946777),(1721,900821091886497831),(1723,3800421132487614603289),(1724,119988322805682997972582406),(1725,99516339626068),(1726,1121523315909402808),(1727,1121523315305275561),(1730,567611759686263561220191520715571594469382),(1731,517250301749810843667535316035428029693958),(1732,1711436585126076493),(1733,1711436584656314445),(1734,1108005919152103602),(1736,1026920779122245697),(1737,1144039661892304961),(1738,12214853697),(1739,93546062451159088094922321490890741448934485527674884),(1740,117110539198621),(1742,1720444884831944751),(1743,37783433323401100503883788),(1744,1121517267924459541),(1746,846779546632364180),(1747,1878069770264682516),(1748,628946083992661255283329531944),(1750,140204376457312),(1751,136347898478688),(1752,1121496371229884470),(1753,136897654161415),(1754,123706601881644),(1755,3122222759019287485283165850405414220266110980),(1757,2398315446753187569689),(1758,42207613631932265999132208283949236244),(1759,628949711139082009940329152548),(1760,8855446054062535483441),(1762,8855247895676850700337),(1763,1080963974650789953),(1765,1116976276176281621),(1768,1896074823529291812),(1769,1715930838434471972),(1770,1391629878721429524),(1771,9187491972986214842504),(1772,1391681011582804004),(1773,37782916796572980434305056),(1777,1121502422705283250),(1778,176480140107884),(1781,4237311749177297954312641969703057930632445958),(1783,11806353092075116109849),(1786,1387137825308483604),(1787,117108257234972),(1791,124825317342716425280978979),(1792,37783433354953238615048212),(1793,309521886228262389718572482633),(1795,34155733495842075348115481),(1797,1711436586065731629),(1798,1711436585125912605),(1799,11437229051169701388310),(1800,1711436585461579853),(1801,9187478466035421749398),(1802,479136350120297425260912114390314814521350),(1804,1441214009675620369),(1805,3434452247611263752108058764759410025710010372),(1807,279807698323495990643430916169),(1808,136903694672041),(1809,1121523315103834265),(1811,1585320401457225760),(1813,1139545959749312570),(1814,42207532678108844387468964806379626630),(1815,76775977105068579482165449),(1817,990910679707459718),(1818,1261096408027676692),(1819,1914052384171261960),(1820,16175194341),(1821,9187586551327168585897),(1822,1121514519010926761),(1823,75264709028462819206832230),(1827,16980582526),(1828,9224480051020600803506),(1829,1121505171081592934),(1830,16845856894),(1831,1026915284315185189),(1832,11806425167262682292249),(1834,1121531562246709432),(1835,1261025489930362888),(1836,1121522215726776504),(1837,1121521659997356128),(1838,12349530247),(1839,1108004270019068039),(1841,1950141653927010312),(1842,4612172462716038299684),(1844,128658230165717),(1848,311989604766084990684457205766),(1850,8412679115214369923109),(1855,9187446923792512253976),(1856,8634107672321068671133),(1857,140204443566176),(1858,137487037547788311558150771558505498329092),(1860,4612235516962333802532),(1862,14564384921),(1863,851275447865958465),(1867,4686035998008269864989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fe0118025117d 0xc6c5e2cc4916c9 0x22fc1168c8f17a3 0x2afc4ef855f08e2) (w 0x51c2498c471462 0x545df834d1782 0x23fc27381ad1702 0x307a00ac03d0b7a)) (q (w 0x30c4067838d08aa 0x2012067c43107de 0xa6c2498aa9151e 0x211c47988f104c2) (w 0x2eac067801510ce 0xd642de88ff0bd2 0x2ddc122401589ce 0x1da43ba87310d82))) (q (q (w 0x1854060841e819f 0x149436f83eb1892 0x17746808b25099e 0x5bc0bf8139019e) (w 0x180c43a4455869a 0x10f42dc829b099f 0x244a547c5a900fa 0x244e0d6886d1662)) (q (w 0x2bec3dc88d108a9 0x16f409c8913019e 0x33e5c08a1b09ce 0x124c45f8bd10871) (w 0x33c5df8bc1069a 0x139c0d68a8f1702 0x1a7c00a85bd11fe 0x106c2ee40159436)))) (q (q (q (w 0x39c116864f131a 0x33e09c85bd15ee 0x106e3ba8b990bbd 0x16a400a84310675) (w 0x2cc442340158d3e 0x16f447f801510ce 0x1e640c7888a802b 0x63e17e88871102)) (q (w 0x2a346bb879908a9 0x221a0c7c18f0b7a 0xef41dd89051a8e 0xc6c04688808677) (w 0x2ba2046c03d063a 0x10e4172888d087a 0x21743cc883f0ff6 0x2340c787371aee))) (q (q (w 0x16f447f84c10676 0x5466089cf1436 0x1a7c06a84e706b2 0x2eb406740159436) (w 0x2363da8905007a 0x63e28c8de51375 0x1732046c08d10d9 0x21d4301886f0926)) (q (w 0x9471b86528677 0x15ac05e80cf01ce 0x21121dec139007a 0x2f7222ac1791662) (w 0xe144868aa90c06 0xeec031837d0706 0x2afc1de821b045a 0x16f4046833b08aa))))) (q (q (q (q (w 0x63c09c8109007a 0x124c55440639436 0x2374466860311a2 0x16f450d818f00c6) (w 0x23605b89e880c7 0xcee14d85a91ca9 0x1e2a1bec561158d 0x21944f48383816e)) (q (w 0x2d8a031c69f00c6 0x1d7c06743858862 0x180c43785cd019f 0x1e54431886910ea) (w 0xf4084818f070a 0x10c42d483ef1cbe 0xef61c2869e8777 0x115617b8a391139))) (q (q (w 0x158643a86030bd2 0xfbc72f84831c65 0x21bc43d85608ebf 0xeec1de87f90ebe) (w 0x9fc2d480630862 0x18e50d85bd0d3e 0xeee466882111a1 0xd5c54b81ad034d)) (q (w 0x15860c78dc6877b 0xbf442e89e50ff5 0x10c41f786030ac2 0x22340678aa88ac3) (w 0x16f444388810f32 0xd1a067c2fd007a 0x33c17e87fb016e 0xd642b08aff0576)))) (q (q (q (w 0xfbc2d38cc11cbe 0xc4403183bd0862 0x286c0d6869f01aa 0x2344024015802a) (w 0x18e30188f9031e 0x2084067c37d1009 0x286c478806311e6 0x1a7c1c2829b04c2)) (q (w 0x5600a8867139e 0x3aa031c33b099d 0x28f43b48731165a 0x2cc4427437d8982) (w 0xa6c492834d06fa 0xef62f584ea86fb 0x1da4398828b0316 0xa6c1be8afb1552))) (q (q (w 0x13042d485bd04c2 0x21b4410886e86fb 0x234406437d86fa 0x1d7e046880a8ac3) (w 0x15843af84931261 0x1fc66e45618536 0x11c435b8717191e 0x28c44ef80eb0abe)) (q (w 0x124c6238147054a 0x21b4437881d069a 0xdf42b0879510c6 0x286c4b180631702) (w 0x357c41240638b7a 0x5434f80630e42 0xe14710881c80c7 0x2aa406740eb8862)))))) (q (q (q (q (q (w 0x16f419d88f30926 0x98441382a511e2 0x1a7c075806310ce 0xabc6664063802a) (w 0x3ae3018dc6819f 0x2084587433b92c6 0xb4c563437d951a 0x21f43fd8263070b)) (q (w 0xdf61be82af05fa 0xcec2b0c9bf199a 0xabc57f8a968677 0x1da432b475f887a) (w 0x26fc3af8ccc90f7 0x5434f833b0ac2 0x33c57f433b80c6 0x33041ac8431137e))) (q (q (w 0x35400a80630676 0x348200ac69f1436 0x1fe4031c3270906 0x12e438e836c819f) (w 0x284423186fe8677 0xf241e88c8f0ac3 0xd34623855f0676 0xf424981470dff)) (q (w 0x1d7e22f8d208e3b 0x1c32489c2af19a1 0x88455f4015802a 0x5600a800c9263) (w 0x5f4559860311bd 0x323a508c01513cb 0x1b541168775164a 0x113c49a4a8f9b76)))) (q (q (q (w 0x1ee44688907124a 0x14c4cb8d86889f 0x241446687b5152f 0x2aa617f830102fa) (w 0x1c7624988bf0e39 0x2b1e02985131bb1 0x2e1438e87c113d6 0x2afc11682ff0602)) (q (w 0x1c760be803d028e 0xc7418d8bc511b1 0x1c745c0890a95d3 0x124c4ef846315d2) (w 0x51c55f822d1552 0x5f456585bd089e 0x2b1c647444f807a 0xee419d471d82fa))) (q (q (w 0x2dac59443b7876e 0x158c4db43b9975e 0xc7418f83870e96 0xedc1dc871d00ca) (w 0x2aa424989df08c6 0x232c0a38abf045a 0xc0417f844f09ce 0x2e1455985bd07ee)) (q (w 0x286c01e817d1596 0xbfc1808a96863f 0x36143cf86b917b6 0x23b446087a911e6) (w 0x1a7c0be8a11063e 0xc7e00a85bd1436 0x2b2c1c3c063101d 0xede21e803d0f7e))))) (q (q (q (q (w 0x19443ae86bb0261 0x2840748af5089f 0x5ec031880f0272 0x242446a87bd076e) (w 0x10f450d803d0f7e 0x13f453543b791ea 0x1dbc4dbcc0d08c2 0x16f434d89711386)) (q (w 0xf444f04a118926 0x5ec0b68c9b1956 0x11c42318a1100a6 0x381c4ef830105fe) (w 0x51c3cf84390926 0x23d449383b71266 0xc7c3de88d51212 0x542de8a1b0d3e))) (q (q (w 0x1e3c03187f4863f 0x29ac6e98e64876f 0x126c2f649e18a32 0x29ac68085250ac6) (w 0x1a6c4b889c30ede 0x2ad40328c9f0e96 0x126e17f83010b7a 0x180c2b1ce211069)) (q (w 0x2a5e4f0874b887a 0xf4e11983d31439 0x326c3e08d7f0f19 0x1ca45d0823f07a6) (w 0x1dd43b789c30d4a 0x14644b18a6b0ed2 0x287617f83010b7a 0x31455a875d15e5)))) (q (q (q (w 0x28743a54ab385fe 0x61450d843d0e97 0x841b64a1d82e6 0x287454b4ac7804e) (w 0x2ba67108826943b 0x5434f843d143a 0x2cd44b54a1d863e 0x337407384c10072)) (q (w 0x1ae432780bd1252 0x51c6c2828d0ec6 0x20b43da8925054a 0x2ca64f085a90b7a) (w 0x12e42af83d1191d 0x311c51887191c4e 0x16f40a38d850926 0x2ca44658b2d869a))) (q (q (w 0x2cc618082ff04ca 0x2cc43dc8493117d 0xc0417f82651652 0x124c1e88a2e917f) (w 0x28be0a185bd1b0a 0x20bc49a82a50ec5 0xee4517849a9663 0x22fc59881470926)) (q (w 0xbfc18089e11652 0x164464148bf84ca 0x2e84482895b0f06 0x62c12288d892b7) (w 0x1c0414587630dc6 0x208c4688b65054a 0x99445f88cd048b 0x256c2d482f7113a))))))) (q (q (q (q (q (q (w 0x1fa45fca1b0b7a 0x25ac398871b077a 0x39c57b864d0ca2 0x130449582430062) (w 0x24a40c580bd12c6 0x1d8c0a3828b051a 0x1ed4492884d054a 0xc042d4882d120a)) (q (w 0x25c57a424385fe 0x323c3ae86150072 0x11c41dc83bd8dbe 0x28c462389df0abe) (w 0xd3446581470926 0x1fc64d495b8b7a 0x1dcc53d86a50e3e 0xef468085130eea))) (q (q (w 0x277c2388463077b 0x2cc40a384930772 0xbfc18085bd12b6 0x51c13a495b84ca) (w 0x16f45d089070f02 0x90c122895a84eb 0x16a417b889d04ca 0x6140b98a1b04ea)) (q (w 0x2b52121c8bf0306 0x337407380e300fe 0x51c35c864f0e32 0x1d741f58670848b) (w 0x354c680818502e6 0x1304122898d1b0a 0x1d8c14688f7017a 0xbfc238889d04ca)))) (q (q (q (w 0x124c4ef82f70602 0x23c447982a5028e 0x209c47688c10f52 0x286c2d48a1d0486) (w 0x90e18f80150b7a 0x32b2122cb9f0d35 0x14641e98a6b132e 0x18c3fd86031126)) (q (w 0x221c44087990f36 0x16f417e830105fe 0x126a45fc9cf087a 0x256e4f08a2f165a) (w 0x256c0c281730779 0x124c4ef847108c6 0x1e64445888d028e 0xbf418082ff1102))) (q (q (w 0x22fc4e782750b7a 0x5434f8a1b0486 0xef621e8e208487 0x16cc03fc07f12d5) (w 0x263438b88bf99ba 0x1c1437e86fb0d82 0x228c05e834d0842 0x9943b1828d127e)) (q (w 0xbfc2388463113a 0x124c4ef82f70602 0xa941de8933028e 0x23543de85bd0b52) (w 0x286c49388311212 0xc7c1218d9311ea 0x33ca121c69f0bd2 0xc6c19089d108be))))) (q (q (q (q (w 0xbf42f48a38863f 0xbdc44e89e50643 0x5cc0c2874a877b 0x10c45748431152e) (w 0x18ec3528c9e8e97 0x228e51e82270eea 0xbdc44e874b0641 0x90c00a83bd1436)) (q (w 0xbfc64d43218d3e 0x5cc3ba86a50602 0x27841e98a6b030a 0x16f430188930a32) (w 0xef63cc8881110e 0xbf42f48a3910f9 0xbf41908885077a 0x1a7c12180151436))) (q (q (w 0x203c36a841a8643 0x16f413380d500c6 0x1ef42d383ef1cbe 0x286c218890911aa) (w 0x5434f82430642 0x2f6c04b81ce802b 0x2a2435d8d1101ce 0x51c01e86a312e2)) (q (w 0x17a400a8454877b 0x5634f824305fa 0x223c00a8e211061 0x90c21882fd0642) (w 0x1f3c03140158d3e 0x540064243902e 0xc860c58b4a802b 0x113a20dc1290ca9)))) (q (q (q (w 0x2b2c57a80e902f6 0x3212227c1390142 0x115664f8d79012e 0x1b043528bdb156a) (w 0x1d2e3b680148cab 0x1db65b082d31019 0x21ba4adc29b1a3d 0xd5c4ea476d8eda)) (q (w 0x27465d5874a939f 0x36524f0c2fd107d 0x169c4eb49d193a2 0x29d42268b9493cb) (w 0x195464787750f06 0x305c400851f0a1e 0x26ec5ed840509de 0x10162ac85bd045e))) (q (q (w 0x316c05580c10201 0x333c53587690eea 0x28409c85590b8e 0x2c9423d8c8c8157) (w 0x2e543bd898d1b4e 0x2ac4168c31091a 0x8cc55a86390cb2 0x1fd409c80a1062a)) (q (w 0x20a43c68823104e 0xbfc18085bd080a 0x299c367819a8157 0x9b42c7825909d6) (w 0x1b7c23e86790142 0x29d4645851f089a 0x2da45d08b9514d6 0x1cc44e1896d131a)))))) (q (q (q (q (q (w 0x156405586b70d72 0x2ae17f83f70b7a 0x1ae455a896d0d9d 0x8bc05089bb01be) (w 0x242c46c87c11022 0x16a413f80ab1066 0x2d4c13d419b86b2 0x8bc32a87350eb2)) (q (w 0x210c3c88849109a 0x15640e0881b108e 0x19b20e0c2ff0602 0x214a13dc06305ae) (w 0x20cc47b890b0796 0x103c13d8c3f0382 0xbfc0cd81090906 0x10f42558a1b0602))) (q (q (w 0x237c13285a9057e 0x12f44d8419b8c06 0xfbc2d0840f0383 0x994301819b139e) (w 0x66e21e85e90b52 0x1e6c44880630155 0xd6415f84ab05fa 0x99c0cd82bb15fe)) (q (w 0xc4450d80d513a2 0x371c3a5843d002a 0x1d2c00a819b0c06 0x318a031cd2b13a2) (w 0x38846ca40ab887a 0x18e3a58063087a 0x2db457b803d1185 0x213c13dc2210337)))) (q (q (q (w 0xa6c2b58c29017a 0x15aa1e5c86f105e 0x21b43ba803d1cc6 0x208457d882d11e2) (w 0x62c24982e0880b 0x1cc4433886d10e6 0x1adc2b582930df6 0x16a40cd8315017a)) (q (w 0x10141e5419b96da 0x8840cd42e196da 0x1db43fc87f512b6 0x66e132843105c2) (w 0xe16132829b0709 0x21cc01e84930dfd 0x218c433881d10da 0x1db40a383850f2a))) (q (q (w 0x10c413a819b0212 0x30344f88c7e8337 0x9ea202c5bd0926 0x15ac426827b817a) (w 0x20b4436829b1852 0xf2e08483cb080a 0x30a42b5827b0fed 0x9ee3fc87f50536)) (q (w 0xf2c13d838510c9 0x66c27885530862 0x66e2d4843106ae 0x20bc13dc03d089d) (w 0x1dd21e5c7b911e6 0x208457d882d0e7a 0x9d408483bb0796 0x13f426384e88777))))) (q (q (q (q (w 0x29d41d1833308fa 0x1cec3ba836b14d6 0xf41a686d90e0a 0x23cc49289350caa) (w 0xcce13a87b911a2 0x14e4426899b1255 0x1ed41de805302ea 0x9fc2de88f1119a)) (q (w 0x26da1e5c2ff0602 0x195421c87750f06 0x10162498e070b7a 0xc6c5b288d70e01) (w 0xee401e8405063a 0x124c4ef846308e2 0x14a202c5bd028e 0x157c1c484331406))) (q (q (w 0x1e0c5358c0d172a 0x230447b86550eea 0x277c2388463080a 0x51c1e584930772) (w 0x9d42de84cd0666 0xcf41b443338776 0x1c6c31386d31a1e 0xe41e884b90e46)) (q (w 0xda636f89eb0d8e 0x1c7c66e8cdf00fd 0x1dec3c086c1131a 0xda42af85ed0f06) (w 0xd344ef8a3108e2 0x20cc0a384930ade 0x209c417882d1b52 0x17a4199878d1046)))) (q (q (q (w 0xc0413a85bd099a 0x11741a1407f85fe 0x117c24684db0812 0x29ac53a85ed0a16) (w 0x203432a87750f06 0x9d42de87b911a2 0x14c0ba8ade8667 0x23c446687b5077a)) (q (w 0xda617f830104fe 0x1e0432a870316c9 0x124c1dc8c0d0f06 0x16f4199814706d2) (w 0x13c42b3855304ea 0x10c41ab85e913aa 0x1c7c45f43338b52 0x11c423186c1131a))) (q (q (w 0x277c3c1877b0f02 0x20b40a38493181a 0xccc3c68823105e 0x13c44ea85530ade) (w 0x17a418082ff00fe 0x16a41ab83f70b7a 0x66c21883bb04ea 0xf241e88cd28337)) (q (w 0xd342b0833b188e 0x175c1a143338926 0x279c27085050b42 0x22442d284f109ba) (w 0x98c01e81470666 0x22043cc888b111a 0xbfc40f885d110a 0x9d41ab82fd0602)))))))) (q (q (q (q (q (q (q (w 0x35dc49a433b8862 0xda64798925111a 0x221219dc19b0675 0x2a341b482fd080a) (w 0x9d40d3833b137e 0x34ac21883570336 0x18c3a580151436 0x1db41c282e08337)) (q (w 0x424170433b90de 0x21b41c2880a85c3 0x21cc01e833286d3 0xee45b1886310ce) (w 0x9d417083690926 0xbfc180833b028e 0xd0a170c3f700fe 0x160c2b384db1b1a))) (q (q (w 0x9942d484f10c16 0x2d8c03f881c8677 0xc441ab833b05c2 0x39a203fc3f70bd2) (w 0xb862d085d50bae 0x16a4132807f07de 0xf40a3833280ff 0x1e64445888d1122)) (q (w 0xbfc40f88851102 0xcce13a82fd0602 0x16942788e390c15 0x17a418883570666) (w 0x98c170433380fe 0x33041ac8aff0576 0x1fc19983ef0b4e 0x30c203fc0d50622)))) (q (q (q (w 0x16a41f78e5f1c5a 0x66c03f8d2a85c3 0x18c3a580151436 0x388420689e880ff) (w 0x1c845a688c28337 0x29ac39b87690926 0x175c1a184db0a16 0xa3405e8b570baa)) (q (w 0x1cfc4658e5d04ca 0x16a41528cd10782 0xc9466043339b2a 0x1fc1998d2a8677) (w 0x3400a874b00c6 0x13b42648614802b 0x343c01c8097156a 0x189c37180e701c6))) (q (q (w 0x2f421087050e02 0x51c145828d0316 0xa32031c34d0926 0x238a03fc2650836) (w 0x2fdc2ee4015802a 0xcb6196852506d6 0x1152199c1791261 0x327c279436992da)) (q (w 0x228c36086a5062a 0xc0451e81830eea 0xf9444f436b85fe 0x145c372438588ce) (w 0xeee23183898a56 0xef617e89cd1105 0xccc0a385ff1249 0xf26493882d007a))))) (q (q (q (q (w 0x21ac1e5c5ff000d 0xf4600e85e90622 0xa4a202c5ff10dd 0xb1409485071856) (w 0x121416d86490bce 0xcca204c2650ba2 0x24cc417803d16da 0xef41e884090bfe)) (q (w 0x103606a81e10b52 0x2074438803d0665 0x106e01e8930881f 0x22dc1b2851509ad) (w 0x12e467e853d0182 0x1c7c4bf80e31c4e 0xd435186a11512 0x36ec5658273044e))) (q (q (w 0x20a441187f50142 0x103c58d841b1062 0x10340a384930772 0xf4420482ff0602) (w 0x7842d483bd0792 0x36ec40243c981aa 0x8845938409081b 0xf24413886711de)) (q (w 0xef400e80d50b52 0x17fc44643c983c2 0x221401e8333028e 0xbf41e4888f103e) (w 0x26ec4c282928793 0x1fe443a8dc50252 0xf424385fd058e 0x20f41eb85a904ca)))) (q (q (q (w 0x174406a885d103a 0x2354484844e881f 0x106e565817d0f7a 0x121c2044433807a) (w 0x10cc3c544098b52 0x38646564433904a 0x31a439186c10d4a 0x103c4d084328873)) (q (w 0x23e41178dba881f 0x5f420485fd100a 0x219c47788f5110a 0x741e4840f104e) (w 0xf2617e80d5077a 0xf2c064c0c910d5 0x150442e43cb8622 0x10ce2428d20881f))) (q (q (w 0x194449980a11a21 0x2afc35d817d0e82 0x8bc01e8b6d062a 0x169c2a0881e889f) (w 0x2b2c409445d87de 0xf422785fd1656 0x10ca227c5ff08ba 0x103a219c3ef1cbe)) (q (w 0x10c421983ef089e 0xef417e85a707a2 0x8bc206440f8792 0x10c42fe88f90866) (w 0x23d40be801d11de 0xef4207882710ce 0x192a1e4c3c90b4e 0x10362ec82af139a)))))) (q (q (q (q (q (w 0x10121e5c5e90796 0x9942fe87630656 0x249a195c85d054a 0xe446a8909018a) (w 0x3a4071818302e2 0x22ca202c0a11b76 0x202c3fd880d0aa2 0x1aec3288404881f)) (q (w 0x101611483150ece 0xb1c16c8803109d 0x9942a8828d0252 0x17f42ff85d1054a) (w 0x223424984388867 0x221c44087991116 0x16a42194439911e 0x2db406a84050872))) (q (q (w 0x10162ff85fd081e 0x9942a880631291 0x1f1448685a9054a 0x24ac693889311ba) (w 0x17642ff85fd080a 0x103419582ff0602 0x220a031c2fd0792 0xf2c06a80630812)) (q (w 0xb1a031c2fd0792 0x23e4094894d13e6 0x15442fe828d11ee 0x22142d482a504ca) (w 0x354195806311ea 0xf2420685d105fa 0x8a40c18dba80c7 0xf2e1928cc88657)))) (q (q (q (w 0xf442188cd1054a 0xf2420680630b4e 0x2845be406381aa 0x1d9c0b68ab28793) (w 0x2846dd855916a6 0x1ee4468880d126a 0x10161178b6d124a 0x101465e80a11885)) (q (w 0x1016117803d17fa 0x1aec062865101c5 0x26ec3b380df02da 0x23c440280a11b76) (w 0x8bc20288ed1182 0x17a46d48b6d05fe 0x204c486827a81bf 0x37c47c88dd0f8a))) (q (q (w 0xd5c2f489d51b52 0x17fc2fe82650b52 0xf4443280d50812 0x22746ca8063077a) (w 0x37e50d801505ee 0x9ee1f785a70a81 0xaec57f83591981 0xef41e8843104f6)) (q (w 0x227406a831101be 0x37e50d801505ee 0x784165853303bd 0x2c7c14684330252) (w 0x3542d482a504ca 0xcea0efc8830ba2 0x10340ef83d104f6 0xbf444e806301be))))) (q (q (q (q (w 0x5450d80d505ee 0x18e00e891c802b 0x21aa06fc17d14dd 0x33020efc5e9000e) (w 0xbf4444427b8696 0xef66bd8b068597 0x202200ac01511c5 0xf465bd82d3003a)) (q (w 0x300c202c01d0595 0x54188810905de 0x1fda1e8c3d103c2 0x20f2206c2d305a2) (w 0x103e20687f905ae 0x324168801d1095 0xb545bd40c987a2 0x263432b40c98192))) (q (q (w 0x3260648d2a85ab 0xc41e383291bad 0x5e4199858109b2 0x35044a288390a3a) (w 0x1bb435c898d142e 0x5411483150d7a 0x17a451e8d9287a3 0xf441578ac50c96)) (q (w 0x8a418a86b9131a 0x34944a443d1802a 0xa6c5628d7d106a 0x25442de82fd1126) (w 0xf4600a860307a2 0xbf440d8ac5107d 0x196c4288855031e 0x54301813907a2)))) (q (q (q (w 0x1fea0c7c2d11436 0xb4c0c782fd16c6 0x28046958015088a 0x26ec067418f802a) (w 0x1b043cb8a1b103a 0x16f443886570eea 0x33c5628ccc819f 0x133c43c8015088a)) (q (w 0xf465008014819f 0x17fc064818f019e 0x246c6af82ca8193 0x1dd432a882b12c6) (w 0x232448087b10cae 0x1b7a0c7c5bd003a 0x26ec59286b906d2 0x3a3c40443699916))) (q (q (w 0x350428f884b06d2 0x286c32a877514d6 0x10ce46489010f62 0x10cc4158ac50595) (w 0xb2e064801d002a 0x2472219c525151d 0x7449082cb0c06 0xda416b880e8597)) (q (w 0x29ac6a0851f10a2 0x1ef448486550eea 0x32b221cc2131586 0xc5417f83010466) (w 0x1dd435286c10272 0x206a227c5bd0cae 0x113c3fa82d706d6 0x20a43c688231062))))))) (q (q (q (q (q (q (w 0x10e650d8d2b0872 0x9ac54582590015 0x5f435286871a06 0x16041cc8a4c88bb) (w 0x1174397875919d2 0xc0431c861d0dd6 0x16a41d88bdb05fe 0x14744208ae31296)) (q (w 0x227440b82d710b2 0x5f411782f71b76 0x23943e689451072 0x3241ae84391222) (w 0x180c46f80151436 0xec600a82cb1402 0xdac3fd82d7107d 0x221c3cc8881089e))) (q (q (w 0x10e62f482fd1b26 0x2e8448482d50ef5 0x10e443e445d8b7a 0xec45628a1b0192) (w 0x2b1407540c9802a 0x3406480150762 0x32600a82cb1402 0x1b34407894d1021)) (q (w 0x322075c22f1b76 0x1f444840c98bfe 0x17a417e8d93112e 0xb2e2de865680fb) (w 0x324188856f0c15 0x103444e43b18bd2 0x245459f82f71042 0x7448c89171056)))) (q (q (q (w 0x10e60648a1b0b7a 0x21aa23dc01d1241 0x10dc23d801d0872 0x2d8c2024439802a) (w 0x1c5bd8439090b 0x10e606485e90622 0xb442de8b3f13c1 0x26fc5878d9110fa)) (q (w 0x10e421f8b631436 0x103a243c0150192 0x12f617b889d1042 0xf640d785251895) (w 0x1bac1a784b709da 0x64c30e86cb0bd6 0x1c7c66e8bdb0262 0x1dcc39886c10e52))) (q (q (w 0x11d43b487750ede 0xbfc44e840f15f6 0x541ae82f70602 0x16f459f84bd028e) (w 0xa1c43984c11436 0x21a400a85a91912 0x2cfc25e886d0f2a 0x3244378a1b0b7a)) (q (w 0x4c415d8c008263 0x21bc59f84bd10da 0x16f42438871103a 0x5421c83b101aa) (w 0x4c606483111436 0x4c443c8b63097d 0x4c600a8439087e 0x29ac68084331019))))) (q (q (q (q (w 0x2274427877505ae 0x286c17b836b0caa 0x5f448388d10f72 0x202a0d7c82f1266) (w 0x1ed4426879f05ae 0x32aa207c905119a 0x361438e84338d72 0x5f42de8801090f)) (q (w 0xb5c4218486897b 0x5f42de8b3f097a 0x20845088052890f 0x277c23184710772) (w 0x131e2de81470926 0x132640082d71085 0x277c2388463090d 0x124c13a88210772))) (q (q (w 0x2cfc17b889d081e 0x103e50d81470b7a 0x21440298a031531 0xbdc44e82d71c9e) (w 0x235448488d30f3e 0x6bc0a3840f0f7a 0xb5c3fa40539436 0xdac44e88211036)) (q (w 0x208c418882d05ee 0x6bc02988290f1a 0x28459740539436 0x1dd4215440f95f6) (w 0x1e24260865519e6 0x361a215c17d1022 0x195435c877517b6 0x10ac16b87911b0a)))) (q (q (q (w 0x2cfc0be840f0992 0x10ae17f83010b7a 0x10ac42482d7100d 0x5f417b889d081e) (w 0x10ae50d85bd167e 0x214422f8da116f9 0x22743ba82d714ea 0x1ef450d82f70caa)) (q (w 0x10ac469890911aa 0x51c1f78015087e 0x1d4507442b9436 0x1a943338c9b19ba) (w 0x1dd40c281730d82 0x1d657d80a1081e 0x227440d82d70fea 0xbdc18082ff06d6))) (q (q (w 0x1e344148a1b028e 0x6bc21588311046 0x32421c813100a6 0x300414382ba835f) (w 0x3541888053035e 0x286c00a80c90872 0xdda029c13104ce 0xc450b81af96be)) (q (w 0x5f454c83330d72 0xc439781ae8857 0xb5c40b841b0daa 0x252c260842b10b2) (w 0x244400a8a1b06b6 0xbdc44e87cd11ca 0x2dfa0d7c94502fa 0x25b4135858b0b22)))))) (q (q (q (q (q (w 0x124c54c86b70d72 0x12e471388b4890f 0x1b5401b87230c3a 0xb5c40b841b0993) (w 0xbfc0d7848710b2 0xd7449784930602 0x1f344728911002a 0x51c0be82f7113a)) (q (w 0x1f8a0d7c9451436 0x24c1a584130652 0x2df454c842b0666 0x157c29743338982) (w 0x13540c987070746 0x1cec116863918aa 0x36ec18082ff0e5e 0x216416b88170daa))) (q (q (w 0xa1c4a584c10666 0x32240d7841907de 0xbdc44b889d0b52 0x20e40a3817d05fa) (w 0x23943e6893b128a 0x10fc09880531222 0x541ae8a1b0872 0x1a7c1e883b10192)) (q (w 0x1ee4468865480a7 0x270c5d08775105e 0xbba098c5bd0ed2 0x2c3a08ac11509be) (w 0x3241be41938192 0x14c34f843f1c42 0xb5c43e41af802a 0x22041b587fb107e)))) (q (q (q (w 0xbf413a83b91d2e 0x51c6c88a8d0926 0x3240d78ccd161e 0x1a7c21f8e211436) (w 0x1a7c500801500a6 0x1d43fd41af802a 0xbfc1b5883f05ae 0x1e6444381470602)) (q (w 0xbf44478d2b1102 0x169c4b28b0f199a 0x32400a843f1c42 0x4545da40759436) (w 0xd5403a83410e26 0xfbc66089650c16 0x10fc71081af0b4e 0x3542f483110d3e))) (q (q (w 0x5402980c91436 0x10fc71084be80eb 0x54029807508f6 0xc440038b7a80a7) (w 0x1d669680078bd2 0x2d8a08ac0530192 0x6be00a8115087e 0x36ec44e82db1019)) (q (w 0x5f42fe8dc105ee 0x286c417893310de 0x1362143c0530192 0x21d428e8b8d0e92) (w 0x27c4ae8e270bfa 0x285c32886ed0e3e 0x1ae435d86bd0d7e 0x1fe40bc8221062a))))) (q (q (q (q (w 0x124c44e82db07ae 0x21c4434886305ee 0x14c1ae881d10da 0xa1c50d814707ee) (w 0x27e00a8115035e 0xbbe42683c91015 0xcce42a83c91025 0xb6416d8e4f01d6)) (q (w 0x3ae50d81471a56 0x8bc6dd84870d99 0xb6c72782ef0666 0x3ac695814705b2) (w 0xcac3fa40eb9436 0x227416c82db1036 0x3ac418883505ee 0x6bc143809f0bfa))) (q (q (w 0x27e0298a1b0b52 0x1fea075c53100a5 0xb6c17e883f0792 0x286c695814705b2) (w 0x3ac6668193137e 0x4545008053013e 0x10fc03a409f802a 0x27c02980c91c42)) (q (w 0xbc44464075802a 0x456696805281d7 0x19644ae81010219 0x199438f8001009a) (w 0x1ec35189a50c72 0x2845658dbb04e6 0x1fec0c1830105fe 0x221c16c82db107e)))) (q (q (q (w 0xbf444e83b9111e 0x51c54682f70926 0x1c6668a01161e 0x27c0d68075022a) (w 0x32400a835d1436 0x1b74695407580a6 0xc44064801d03be 0x14c03a85a7022a)) (q (w 0x27c15d8cd0813f 0xc4408a801d03be 0x1d40648a1b01aa 0x34ac16d80b8813f) (w 0x742f281df0ec2 0x169c21b809f12ca 0xc44064805300ea 0x14e00a8a1b01aa))) (q (q (w 0x1f446f407596c2 0x27e1a0804680fb 0x3482064c05316f1 0x277c22f810d864e) (w 0x246208ac1470926 0x18c0c786550492 0x23243d8882b0c06 0x11ec00e8a1b1202)) (q (w 0x36fa031c0c916f6 0xda423e41939cea 0x29d428f8499035f 0x1e0c60b85ed1916) (w 0x24fc32a85590eea 0x2b0c22e822f0f7a 0x64c46f85bd0426 0x32400e80cf0ea6))))))))) (q (q (q (q (q (q (q (q (w 0x18c30184ab0bd2 0xda41c341939436 0x19543ba8a6b0a3e 0x2b0c22e87bd0f7e) (w 0x77e46f8a1b0426 0x20c42b1844f076d 0x77c414878d1046 0x180c22280c9019e)) (q (w 0x280400a8a1b00c6 0x90a109c01500c6 0x111450d817d1b76 0x2512121c22f002a) (w 0x32443c82431402 0x54031860312a2 0x27a109c2131072 0xd6c25f8193088a))) (q (q (w 0x18c10982bb1afa 0x32400a80d50622 0x2ae469040639436 0x22742e689df08be) (w 0x2cfc17b8493107a 0x1e5c4378871028e 0x27e2de8a1b10da 0x1e7c6c284331551)) (q (w 0x241446687b5124a 0x20320c9c17d0b7a 0x117c5478cf31572 0x340453a884f0a4a) (w 0x4c41b58b970982 0x1ee44688907126a 0x1f64069421382fa 0x90e2cd8c5d01a7)))) (q (q (q (w 0x36f4116831f0e39 0x12f412184110126 0x277c22f847108c6 0x124c20782750772) (w 0x22740c98213028e 0x286c06a85e905ee 0x1d7a109c17d0b7a 0x22744ef82438486)) (q (w 0x51c46982f70926 0x84c49989270f7e 0x286c02980d5013e 0x540318007087e) (w 0x27e2d480c90b7a 0x3a5c4ef82430fe9 0x51c17b8493113a 0x27c3c7882f105a))) (q (q (w 0x10fc50d805301aa 0x16f400a8063000e 0x21ba04fc5a90192 0x286c4368797022a) (w 0x1c00a85bd087e 0x24c225880c8427 0x213c22f8a451b76 0x29d4037822d0286)) (q (w 0x1eec098849b06d6 0x5f43dc88d1120e 0x1e94086406f8326 0x9d44ef84c708be) (w 0x227403781470926 0x16f450d82f70326 0x1efc08a406f82fa 0x84c0378933124e))))) (q (q (q (q (w 0x139c2de843f1436 0x5404f860b0ade 0x18c18880c9000e 0x28046ca88250bd2) (w 0x540648063000e 0xd742648aca80c7 0x1be50d8147002a 0x2222031c0630019)) (q (w 0x7400a82fd1806 0x169c0e08712813f 0x45403a807c822b 0x543018063013e) (w 0xd545b180aa80eb 0x286c06a809f00ea 0x1d600a8063086e 0x2e5428f844d035d))) (q (q (w 0x1e0c60b8a751916 0x195411785590eea 0x16f450d8603123a 0x23243d889010956) (w 0x38bc48c407d803a 0x246c301891d031e 0x2dec00e882b00fa 0x1d400a80630bd2)) (q (w 0x77c3a9401d9436 0x18c03a8437019e 0x5450d801d0c06 0xfbc21b856880fb) (w 0xd541918046813f 0x10dc2d383ef1cbe 0x1d400e809f00fa 0x540318a1b01aa)))) (q (q (q (w 0x18c21b8484803b 0x3545b1833b002a 0x5403184371436 0x10dc19282e0808f) (w 0x17a40038c010576 0x11c00a8063003a 0x341888a1b01aa 0x1012023c5ff003b)) (q (w 0x11c029800716c2 0x2e344ae8e1480c7 0x1af435f86ed0e3e 0x280449940758926) (w 0x21bc4068dbb02fa 0x284522407d9b82 0x21b4493880b02fa 0x324c03a87f8813f))) (q (q (w 0x1aec37d868316ca 0xbfc1808cdd0d6e 0x1d624983b9045e 0x5b435d86511b6d) (w 0x2846dd89bb0ece 0x23544848871101e 0xbfc117809f00ea 0x204c249806e80eb)) (q (w 0x23743e2890d1656 0xc0403a892b10ea 0xa4c0c58b6d05fe 0x14c2e882c70252) (w 0x2274204807d04ca 0x16a42fe80d505ee 0x11c03180c9003a 0x18c5008a1b002a)))))) (q (q (q (q (q (w 0x11e6ca8825002a 0xfbc2d382f71c55 0x365400e804700c6 0x2b145b08006803b) (w 0x16a41528c8900a6 0xbf44418015003a 0xb5c02b400791c6 0x760568272802b)) (q (w 0x9ca023cc1d0c29 0x11c029c0af0302 0x18e03d896a80af 0x2c12037c09303f1) (w 0x11dc70840758b82 0x213c2fc885480fb 0xe8c30c409f90b6 0x178c58c8bcf0b7e))) (q (q (w 0x263403a89790bbe 0x3266d987c88157 0x238447485f311b9 0x25d208acc1b019f) (w 0x4c603a8a5f0c86 0x5b65d98a8717b5 0x63e4718c2f1089 0x37fc5db851303ad)) (q (w 0x1f45e541938366 0x263432880751916 0xc5435c86bb12f2 0xf620d7c16d045e) (w 0x12ec06384a10702 0x1c640718a93198a 0x1c2368a370c9e 0x2fcc38641c182da)))) (q (q (q (w 0x5a20efcd010b7e 0x177c2c38adb132a 0x77c0eb89eb08ee 0xcc0d980cf0186) (w 0x1d4032868d01d2 0x27ac23b8b46819f 0x5a64bc8ba303be 0xa0406781d78c9e)) (q (w 0x63c41282bf0506 0x75c07140cf80ea 0x1ae2067c075019e 0x1d4067831502d2) (w 0x63c41281af02da 0x254a067c06f000e 0x72c162899b0ba6 0x27aa0b4c2630c7e))) (q (q (w 0x163426583850742 0x64c38681690b0e 0xa040d980c3013e 0x3a40198ba30506) (w 0x1bcc394831501c6 0x1dd43b786c10c4e 0x1b9c0e080cf0ed2 0x19431b87110d1a)) (q (w 0x5b420682bf0592 0x1c0c78825035e 0x17cc3e2403380de 0x6bc01987c90fa2) (w 0x1bc003818f104a 0xcc2548a768067 0x209403782bf02da 0x1912019c007031e))))) (q (q (q (q (w 0x330a037c5c108ce 0x2d6a04fca370e32 0xbec067c8e3081a 0x136c38640338066) (w 0xcc17c80ce82d3 0x151c2c48ab08067 0x3c1d58b86819f 0x199c074811100f6)) (q (w 0x178c56d86f90c4e 0x8c23c80a31352 0xe945c3416d819e 0x444203807b001e) (w 0x189c33386f301d2 0x28c0b687750ede 0x1ee067802308f2 0x25e44c68adb1351))) (q (q (w 0x1ec0b6c3150d72 0x213a03dc4790146 0x3e42dd8a531b6a 0x19844c6810f1352) (w 0x1ec019418f88f2 0x1c51b818e80f7 0x80c18a418f8146 0xcc0c786b900f6)) (q (w 0x204c2fc880c8067 0x237203dc2d31032 0x63e46888e90bf2 0x23820c9c5f31259) (w 0x17cc3e441af8be6 0x2f845ef81af0b66 0x6be113822919be 0x32e408a84cb0b25)))) (q (q (q (w 0x238a08ac0a707f6 0x70646581b38bea 0x70441d8a1312ad 0x7cc00989a506ba) (w 0x72c06a80e900e2 0x13ec2df8c2b022a 0x63c16286e50712 0x11b40f0826300f6)) (q (w 0x187431c847708ce 0x254c301895680f7 0x63e2e98115927a 0x11b40c780c900f5) (w 0x1dd43b786270d2e 0x1c2338477035e 0x88410182270452 0x45203dc2fb0066))) (q (q (w 0x59c14241158382 0x16b40c9892a82cf 0x16144a9418f8bde 0x20520c7c50b031e) (w 0xb4c40c88130be6 0x1d6c0b281f28327 0x2e9460d8b0b031e 0x17041f280a71972)) (q (w 0x1c542508381171e 0x187431c848d078e 0x2ebc5e78cc30976 0x189c34b86f30e3e) (w 0x7843ba876f0ee6 0x14ac2f1418f8396 0x6be03a81af03af 0x64c131818f0589))))))) (q (q (q (q (q (q (w 0xabc4ab418f822a 0x63c2e982771076 0x1c542508b8f0126 0x4545d78cc30c3a) (w 0x1dd4313819304c6 0x1dcc38f876f0de6 0x39c0538cda831f 0x31c590841f07fe)) (q (w 0x189c379818f07c6 0x1da43ba876f0df6 0x1c17d807b035e 0x80c1138229042a) (w 0x24e203dc0330442 0x11b408a418f9a5e 0x2ebc7388cc283bf 0x1dd43b986270e3e))) (q (q (w 0x7940cf813083e7 0xfc2b2836109d2 0x1c24316867d0e8e 0x2c640738bcf0712) (w 0x29c398862712f2 0x1c5c39187190132 0x48c0928cc5013e 0x161c29581e900be)) (q (w 0x337c2ef85e3035e 0x77c08a81f300ea 0x89c11482bf000e 0x1ec01982210406) (w 0x22645b0895680bf 0x4c60c981c100f7 0x33620cfc0070229 0x67c2368cc30156)))) (q (q (q (w 0x1afc38f800705f6 0xc5435c898d00ea 0x49466c419f80be 0x4c42368cc30156) (w 0x1afc38f8007033e 0xc5435c898d00ea 0x11dc055419f80be 0x1c3c388831d0e12)) (q (w 0x2d14063849d162a 0x1d4003813105f6 0x25dc51b40ab931a 0x1c0c9819f0156) (w 0x337c35b86fb04c6 0x17c18a86b9131a 0x3a0c44a40ab8066 0x64c5b08dae8327))) (q (q (w 0x23842b58880833f 0x17402d830e83bf 0x11dc29589e280b7 0x1c44bb80e883cb) (w 0x98c16281cb03e2 0x7e62fa881483e7 0x84e1698819101a 0x24e449685ad0945)) (q (w 0xbe417d81f28487 0x1a4410986bb0ca2 0x23820f9c3150d72 0x16c02742498bea) (w 0x1b9402dc6350d66 0x7cc0c7807b0492 0x7c40f78019057e 0x98c10982c50396))))) (q (q (q (q (w 0x63e18a86b90d22 0x238446885f511d1 0x63e003818e83e7 0x7bc372801900b5) (w 0x4a40e581df03e2 0x98c15f82c7058a 0x17742dd818e80b7 0x79405585211bb6)) (q (w 0x1ae44c6807519be 0x17e019805f062a 0x18e432c84511a65 0x43c088811f03d6) (w 0x11e405187750cce 0x48c06740ab8406 0x1c06480ab035e 0x89c02f8479057e))) (q (q (w 0x28c0b680330406 0x6ba0b6c05f08f2 0xc5411382030156 0x33c35c81250046) (w 0x1c0b68a37013e 0x11e40518033057e 0x82c2bd403380be 0x174105815680bf)) (q (w 0x2ae7418242813f 0x7ba0abc5091855 0x1a5c30a81f10032 0x2463b487750122) (w 0x1d466f8bb90bc5 0x35c20340918122 0x58423b83a5050a 0x1bcc0f881ef174a)))) (q (q (q (w 0x1dd43b786a70d2e 0x97400185210ed2 0x337c03e870881af 0x72c04880d700ea) (w 0x7cc16382c501f2 0x45429082630426 0x324279862b0192 0x39340a381430266)) (q (w 0xc4c17c80070272 0x132c28140918066 0x69430881890b7e 0x1ba424f809f00de) (w 0x18bc31886750d86 0x641cf804f0c66 0x1bb40f881ef0afa 0x1dcc34b86f30e52))) (q (q (w 0x1da43ba876f0ee2 0x1be103820b0a42 0x7c40f78019009d 0x1a443a7805e8033) (w 0x27e308862f0032 0x1bc03a8cdf00fa 0x29dc163820701f2 0x99c064821303e6)) (q (w 0x4c42908263057e 0x168c5ab406f9c9a 0x98c00f87c901af 0x148460a40f99c9a) (w 0x1d3c2bd41158416 0x1b9431a80190d22 0x27e103809e82c3 0x22040ef82d301a5)))))) (q (q (q (q (q (w 0x337c03e809f1002 0x3e453b811500ea 0x4c4290806f0832 0x1c06a8e4d0122) (w 0x50c0998139057e 0x1be0198313028e 0x1dc4376857b033d 0x35940ab80aa813f)) (q (w 0x2ae0c98daf0536 0x1d466f807d02c1 0x1ec0558521013e 0x84c0f982c7058a) (w 0x81c10581e104c6 0x2064694895680f7 0x29da04fc5d31132 0x27c15f80c900f6))) (q (q (w 0x28343a280e480f7 0x1b1c30a80990182 0xffa027c04f0c66 0x5ac0278477074a) (w 0x7c40f7817902ee 0x1dbc31386970de6 0x1072027c3e30eea 0x127437d868301b6)) (q (w 0x16c387868f0d26 0x337c2f184770e12 0x8241f1804f00ea 0xafc0648a77040e) (w 0x27c163812903be 0x13e06a841904c6 0x149c4a1856b1b61 0xb1c094804f0a16)))) (q (q (q (w 0x1ec20c809f04c6 0x7e45b6404f81aa 0x24402782d31032 0x4cc09c800700de) (w 0xcc18981470286 0x17d43dd8b56809f 0x238c39b82630b5a 0x168c2d0405b91d6)) (q (w 0x16c20c83f511c6 0x1c0a38e4d058e 0xcc09c804f081a 0x75a019c3f704c6) (w 0xb4c3c5404f88ee 0xce35a803280b7 0x220a037c26316ad 0x2b4c06b407b85e2))) (q (q (w 0x1cda048c00704c2 0x244471409995da 0x11b44c88dee8123 0x27e2e1893710aa) (w 0x1dd436080dd0629 0x241c42785210bba 0x170c04f8bf5045e 0x30606788128157)) (q (w 0xcc44e809100f5 0x27ac6468bd88123 0x98452c87208193 0x34e00388ea819f) (w 0x1ee019807b1139 0x183206dcc7911c5 0x2a9206ec5d90622 0x24c4658a370c9e))))) (q (q (q (q (w 0x36c2b780dd13d2 0x165414b828d017a 0x24403d81b30b3a 0x3e62f9883481bb) (w 0x17cc04f8bfb0181 0x238c2b580bd01f2 0x37403d8033113a 0x2fd441b409f8366)) (q (w 0x2fec05540c19272 0x20945fa8d0b101a 0x30414d828b0316 0x3740d9809f0ade) (w 0x16ec2ca859d00f6 0x227417a82f30122 0x142c0b440338066 0xce01980d280f7))) (q (q (w 0x19c2048c0c71ba9 0x27e65c8c1b02ce 0x2ae2e085bf0191 0x2192060cd6f1195) (w 0x4745d440338066 0x6cc06080328193 0x3060e88b368067 0x34003803311d5)) (q (w 0x376237810e8067 0xcc08ac5f111c5 0x4c60bc81b68067 0x55e28482110789) (w 0x2ce20b0c2f1112d 0x59e2bf84b90aa6 0x12d2075c0eb1141 0xcc06941698e32)))) (q (q (q (w 0x1f403a8c8c8067 0x22742e9806e82d7 0x98414b827880df 0x5de063873682db) (w 0x278a0c4c0a31a19 0xf1c2bc418f8a32 0xfcc25284268327 0x6960c28cea833f)) (q (w 0x24b46b5842d1411 0x6be48f80bd018e 0x36b407182291521 0xcc49c81af10ae) (w 0xa1457280e683a3 0x1a6c35186a71512 0x95447087c9008e 0x1f2410a82270c76))) (q (q (w 0x1a9c67041d7921e 0xc5457b86b70062 0x29417c82fb03ae 0x21dc15e8255012e) (w 0x247c18880d51b32 0xcc49c81af10ae 0x6be41b889503a2 0x1eca048c09112f5)) (q (w 0x3a0c0d741d18066 0x77e16983bc83af 0x17044ba839b0b01 0x177404b80a502e2) (w 0x1bb44bd8ad91916 0x1ae435e896d131a 0x1484114831513c6 0x234448387b9109e)))))))) (q (q (q (q (q (w 0x7962fa893b10de 0x17a401981df1b62 0x7ce2fa882e83d7 0x6be0d781d703d6) (w 0x3aa0ebc2f11129 0x6bc44e81d70bea 0x2b640c08c9a835f 0x7620f5cad902e2)) (q (w 0xea40f881f502c6 0x14842f185dd0156 0x1aec3b78e8319be 0x7ac35089710d2a) (w 0xbe418986390d12 0x241c46881430266 0xafc2fa886f0f72 0x213a055c03303be))) (q (q (w 0x36c405581338bea 0x2ae2f48abb0bd2 0x2ac44e82f11b61 0x6bc47181f30bd2) (w 0x8dc4cb81ea8157 0x50e17d82f9044e 0xe244ba847113c5 0x185430d83a70b82)) (q (w 0x337c0b88181012e 0x25b44c68ad912f6 0x6be0a38cdd0d72 0xb4c13189a31055) (w 0xcc178889d03be 0x6be0a181ae83bf 0x24043d888c910d6 0x1f140a141eb8066)))) (q (q (q (w 0x337443a88dd121a 0x1f140d741439ca2 0x7e643a88dd121a 0x50c0fc8d4d0d71) (w 0x17cc719845f0423 0x168c21883ef1cbe 0x1ed40d742138bd2 0x6be48288cd10da)) (q (w 0x107424684ad1685 0x263437685dd0b12 0x1af429082290df6 0x7e410886b70d72) (w 0x17a42d185f30286 0x31c178889d0ba6 0x50e0f58213035e 0xc54073897d0509))) (q (q (w 0x95436086270d5a 0x77c0a1800c835f 0x8da055c0ab11c6 0x21120a1ccdd1c32) (w 0x29470d40ab8156 0x1dd4352897b15b2 0xbec17c8e190286 0x1704238897483bf)) (q (w 0x25c02341eb82e6 0x84636f81f984da 0x11c4231858b0b7e 0x278c53d876712da) (w 0x11c410842138d72 0x337c2ee85e30b16 0x220a11bc5c10423 0x60c56c40ab8156))))) (q (w 0x2ae08a80aa8487 0x263413680a50421 0x1ae42c585c112da 0x14841148e5114f6) (w 0x423 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1040449),(5,14499438098204019703812),(6,2064508),(10,8707786543530669088925),(12,6085386449600359341903236829511696),(14,1387155418031357981),(25,5704785945),(31,9740205152083120300036),(32,139653010686105),(35,983017480915911197966488092676),(36,60453080175277038141374608),(37,90673421170501635002310673),(39,1711436583582408749),(41,1387155418031431685),(43,983017481616946023962465419270),(45,103916399665180),(47,1657386792527462447),(49,2271823009066154195719340926509062),(50,14942214005766452543494),(54,64986552030362043277246598),(55,1148553157057495098),(56,23576857594766550171230217),(58,208915598630997),(61,13154230372),(62,1711436585461522509),(63,4990042279600850366646150722027672),(66,4605644272167958963723432663503527904781844484),(67,900821091886612632),(68,7971868421698958719153862389284900),(69,72845197015620544632070284),(70,1121513417486016669),(72,3209981195944173182996),(76,7895769480577828954132),(78,169330495365139),(79,38094768941338576006238120809095064368056495030276),(85,77075736389980892097216537),(95,10920657160113913798661),(96,427441510614269046411437111562647818698770),(97,1582191373794443236556237485244420),(98,1764762774112797123438590556241924),(100,153933708468244),(103,100617462030438),(104,74356907868128918665347224),(105,2080833),(107,1126036807986757758),(109,2089072),(110,85837312243812533516058644),(111,1387164214527172649),(117,1008908583326974017),(121,7969822186296669536391),(124,1148554805452341288),(131,119857371897885),(134,120960776315014),(138,2089213),(141,972895729294401689),(148,117658147291287),(152,10920927381589718278182),(153,1148554805720645676),(158,1441214007527841809),(159,12987016787981905403921),(161,4237577169921956784733486854289833249753735174),(165,1582186419313723367543556622385158),(171,131957436235947),(173,9187491964736656031880),(176,1135007169977524283),(179,61151627845711602517141253081996328992),(180,1873550777609060384),(181,63140865380784101851885930578404687878),(182,100617462030484),(187,117651435364375),(195,1040432681274720422),(196,12544348967910376710169),(198,1582191373794258791636246970105860),(199,37783101282031964330000416),(201,1657439569421647980),(203,17115392637104586048600636859390935044),(204,1603340847884836900),(205,9187509990132295311529),(206,10847144907794660253733),(207,9408947483511224983702),(208,732949363068065809792615391240),(210,119989614136321549866778630),(211,1121523314097307816),(212,126455314186407),(213,126456052408487),(215,1072107153535342492846225825814),(217,2089185),(224,2089056),(225,1121523313090625705),(231,212949262803023434589264822288),(232,14227611673),(233,10920801280799883444249),(235,136351656190011),(239,29231426697017379847317882835073332582858556121094),(242,347129889991990159294026881935646579228697),(243,9187446936989941137544),(245,11419353181773895727338197251643776348635954987012),(246,6085460710890110692861538700902412),(249,1148554805452210216),(252,8052879203663144556274313274114052),(262,75264044941181911750221977),(263,120960574455942),(264,20771479586608467262989130801130708998),(265,29322770542544248941893458076915360746803896197126),(268,13577312605488040763437),(270,21103786607843360405955800021114101766),(273,10920801280799883427865),(283,34714098371531140554946157229349370292089311510532),(284,869292046472691846),(285,1085464828586475654),(286,869292046204256390),(287,195720318328899),(289,1387164214258737197),(290,169882734321714),(291,1860053722890649650),(294,11363649242107861958661),(295,881516070835277074011989319700),(303,1121498023382646808),(308,250081721547025668301748600840),(317,9187446939737444778055),(324,101167352037526),(327,1107986675685277831),(328,1535786853339791396),(330,869298094457921684),(335,968380035307593881),(340,106115422920873),(353,103366643761306),(357,1711437685778686053),(362,1878069772278440037),(372,1121523313090568345),(396,67),(400,13208620927740382339173),(401,1613958),(402,199),(403,1728646),(405,34155880939179279372230681),(406,37783433323417045301772296),(408,169328347611155),(412,207996898847158477818741964804),(414,11953940565911115702276),(417,1053968221517553861),(418,116561924391109),(419,8412688192243150422164),(420,8412688191692790612104),(423,179226167279687),(424,572025878663061589),(425,179227241136199),(427,14362935495),(428,15436677319),(429,15436792007),(431,17114816570),(435,12101573072442572193860),(444,828762948696875110),(449,117110136283164),(452,123315045777652445849600045),(453,1679494),(456,1794182),(457,1925254),(458,1135036313747824796),(459,128657491853447),(462,824256599686324326),(464,1531270608053706772),(467,980563363679120083354257047618),(470,1876102),(477,1010196855010560369844457848877),(479,72543814291110806080848008),(480,136903493476536),(481,1144037465621479582),(482,1080995317913796782),(485,9076770979996407087256),(489,37783433377473434969710609),(492,12396716465226405969936),(493,12483289143),(494,1148520721598988442),(495,2576128492272046993798200480104454),(501,262469585527588075253608267780),(502,871594416043372443829702672401),(513,107606942218116409841975316),(519,38388006895661207014055961),(522,1535795100147032132),(530,999917878962077846),(544,136903761535060),(553,124826092304153396034289690),(554,119997251088368065889640454),(555,9076793500193768792262),(557,1540282755446358047),(560,63473212966840620113051787593081520194),(565,1265580220942295060),(592,12913288357382577635358),(595,1008928926708973726),(596,7),(609,69288058043844768866875220448814374918),(625,125908377247917),(636,1148547113099509926),(639,65289853292827638014066824),(641,124826092376219787239112746),(662,15385039467768126275589),(666,15772459181),(667,972895729294319769),(677,1387176308752285716),(678,1135039063399366828),(680,15503646889),(685,13577312601638340780073),(694,1144046262788374702),(696,126941897095542867908812885),(697,38388006967742994066366513),(698,118209782390937),(699,37726371512884956802973384372658518878577282498566),(715,4612235504314862706717),(716,127005875396777),(721,16712130686),(725,1148520721666203798),(738,2576170576490284032236265043787782),(743,140201826934967),(752,4612172462718655553572),(775,14351864145614343290884),(776,14352044320389790793794),(777,7121289989798959063200),(778,14647012050793696116740),(779,20771337609745775615846075549136060422),(780,14794766178158820032578),(783,2398342471100536193044),(784,11400650846886330859556),(785,3481897),(786,37782510914150816641482772),(787,3547417),(792,3219725),(794,3350797),(796,14462598659850004201478),(797,14610172612439680614406),(798,4259943249667425808316423586957961873439662086),(800,3726625148993387438105),(803,32702359267595289713600295000233718136685224574980),(808,3449113),(811,1711436586065731685),(812,3219739),(814,3350811),(818,3514653),(819,3547421),(820,1947304454500553425822304321011718),(823,128452869835063674763231274),(824,1878068121400131634),(825,95668115996806),(833,3449129),(834,1391638675888324644),(835,3547433),(836,3219755),(840,3416365),(842,3481901),(843,3547437),(846,37782510914142569163333649),(850,3547445),(851,3383607),(853,2941239),(854,3547447),(855,3383611),(858,79),(864,3547457),(866,15384998935372285378580),(867,3252549),(869,3252551),(871,119997251088368065889673222),(873,3449161),(875,3514697),(877,2292174757820739162940198795452420),(879,14610298737421724516418),(880,532372554500314458727791304864),(881,3481959),(882,15053020595190753755202),(886,3481969),(888,11363649243207575085076),(889,3449173),(890,123616244075262640916799494),(891,187475122028636),(893,3383639),(900,14499618272979467206722),(902,1867876),(905,1031445275377049801),(911,3514721),(912,1884262),(915,1878069771338817572),(916,3449189),(917,3121509),(920,3383655),(923,1753174),(924,4003153924592726426188447635123972493644734530),(929,119697676230353639839383581),(938,135802304028826),(939,279807093454676733519435530269),(942,14647012061241271173124),(944,1121517267924459668),(945,1040432681274720425),(946,85838345315541998721253396),(949,99136086609449551411879961),(955,3137845),(956,111225344823623436009480237),(965,1277980),(974,837765198806908986),(977,13134590743870720811049),(979,1416267480067569535053966754091104943032442886),(983,1337631218984419376),(985,1736788),(1007,1245208),(1013,9076622340864785719440),(1022,7121294495048188510236),(1042,1376296),(1056,4685981958111746170921),(1058,1409068),(1071,188030850342919),(1072,1612349146651181103),(1074,1474612),(1085,1855551774141587557),(1089,1490998),(1102,1523770),(1108,1572928),(1115,250093812170447533423001124868),(1121,1638472),(1122,13577312604387119833129),(1123,12482781239),(1125,1835104),(1127,2292174757820739162940200003551238),(1133,2695449),(1135,1966192),(1137,248),(1139,279804977834492407918379769892),(1141,2080894),(1151,4612235514213554298921),(1153,954858789118541908),(1161,1121514519010910377),(1187,554002134572900388),(1196,1134976931596001365),(1198,12986944727088997072925),(1199,12987016787980898795549),(1200,13208377720165357772847),(1203,1121502422235496621),(1204,1582186420220897410657437207363590),(1205,2271823009066154195719340926566406),(1206,3416373),(1207,208915598770235),(1208,3449141),(1209,1876077),(1210,2150158270771006118228631549427716),(1212,3416405),(1213,169328482099220),(1215,3481957),(1216,4169428086948872208429),(1217,945889557857589538928645038102),(1219,2941285),(1220,959367887847833753),(1221,117110270763161),(1222,3416445),(1223,3121473),(1225,169328750534676),(1226,3514709),(1227,3121461),(1228,1387164214124494889),(1229,16175112365),(1230,1387137825644060713),(1231,12987070831177568092189),(1234,193140408490553001469529890820),(1235,13135468948546837192740),(1237,3726656680787848871941),(1238,250079907973828805620891025416),(1239,250080512621206049824081870856),(1241,1126035161471426738),(1242,3449175),(1244,1108012515215204521),(1245,11806425149668885504025),(1246,1387164214124453908),(1248,103366375415977),(1249,3383679),(1250,1121531561441165465),(1251,136903694934200),(1252,116010826244244),(1253,136903694680247),(1257,1661896990164615260),(1258,9372067517708566831302),(1259,9076770979996407218326),(1260,228702781046816),(1261,1535780805556273184),(1262,4612172460518827106333),(1263,4612235510914550038560),(1265,4612172457769041264672),(1266,9187451444438664528022),(1268,136901480063124),(1269,2150158270771006118235229424582662),(1270,61146779985817524696903957444972232710),(1271,1337599329254555670),(1274,101716973527080),(1275,119307279974472),(1276,116556689047636),(1277,37783433354953238614933524),(1278,959370087072440473),(1279,10920927384338228887560),(1280,15369674953),(1281,2629941),(1282,7121258459103539544200),(1283,34155881083312061513179161),(1285,1711436585125978141),(1287,85838345315523856779345932),(1289,9187379368149975875736),(1290,34155881083312061513310249),(1291,3416421),(1292,3023205),(1295,101166412267655),(1296,136905171460262),(1297,1387138925357015081),(1298,3726683693039898501156),(1299,255045572327589054522597621764),(1300,1387138925356941332),(1301,34155954888285161131450388),(1302,1715930838434857028),(1304,563003285842878534),(1305,1387141124380196884),(1306,32154452271064085514196671098464081357266514739206),(1309,208915598639163),(1311,8523368657784919367830),(1312,1481701871268823048),(1313,959366238378991769),(1314,2398315446753187594260),(1315,1148519072331612310),(1316,1535756613347213332),(1317,12544222867120810532893),(1319,106390084321065884673318929),(1320,210565000568940),(1322,16980582464),(1323,13577375657532561612880),(1325,1531274456545304595),(1326,96720412005798554229776409),(1327,208915598639155),(1328,20771236197695339505886262748581797894),(1329,9297983254902872915992),(1330,1540282755446382614),(1331,196819494387719),(1332,169882936098924),(1333,208915733127276),(1334,13577312604388260847633),(1335,169328750534692),(1336,1121506819946389657),(1337,130857387614409),(1339,311984466093463846764452904966),(1340,959367887982076061),(1341,37783433354953237272592409),(1342,4169428086949006385193),(1343,14021128846213328445476),(1344,1387141124380270633),(1345,61151141045592448820792002771354681392),(1346,114861087508179586625798180),(1348,3514649),(1353,10330505466592283009044),(1354,84628386370166254490329113),(1357,1441214007527940128),(1358,63473212966838806133909446304790085638),(1359,13134590743870720876589),(1360,4685981958111478079561),(1361,102762421346442267177951261),(1363,4686036006804967432240),(1365,93393098625440303915671572),(1366,1121531560635736217),(1367,1387155418165714973),(1371,12987016787981905764384),(1373,136897654390880),(1374,30528955996465789566951449),(1376,1531305793096949842),(1379,180325276262407),(1380,13208440776058035019846),(1382,170159960996650115411788221191639544496134),(1383,4612235519711582486576),(1384,1121531561441157273),(1387,309521886043776930732528926745),(1388,169328482099236),(1389,1531291499445788692),(1390,12544348973407935283220),(1392,14161461302),(1395,869295895300251796),(1397,7969952814327913685140),(1398,4612235510914080219156),(1399,12101501001654192971784),(1400,1396146124611698710),(1401,1955580069388444942356),(1402,1955580069388444925960),(1403,2398292919958219440136),(1404,2150175607069896720337866078683142),(1405,1711437685778554909),(1406,1711436584387567645),(1407,136904701575352),(1408,563000536660877337),(1409,17614238568164229386743457244600606726),(1411,1121499673456353428),(1412,628947897159993720095179522198),(1414,3925312312070483527227606915794411110178955284),(1416,3791545930403809003446374208012030985399115782),(1417,13577312604388260913200),(1418,1540278907021344790),(1419,905324691513983129),(1422,1603406818917769252),(1423,9076640358562769789097),(1425,107765025243200),(1426,208915598630941),(1431,209460522156052),(1433,968375087236792479),(1437,8486403079599613861916),(1438,4612122914324446879769),(1440,1148548761762881719),(1442,12617996332616766644249),(1443,14021056788618216644628),(1444,14056991003448674394150),(1445,13208440776058035019814),(1447,1612345298226036774),(1448,846777897163399252),(1450,1121523315238314168),(1451,137455463710854),(1452,828761848849604692),(1454,1121499673456222356),(1456,136901815623861),(1458,1540348728828502083),(1459,12544222866021097381913),(1460,196819964190787),(1462,1008892082800304153),(1463,2693517395127330586641),(1464,13134644785966536302633),(1465,2271892346101135253292025345753104),(1466,309519165702428380786294333465),(1471,1022612829910598193043928178770),(1473,153933305774087),(1475,3166831055063889927389216783328923367818444804),(1476,2398315447853504561184),(1477,314473646385435442063679873072),(1479,1531277205727518740),(1480,1261090910939324436),(1481,1603343596932341796),(1482,14093884496544566927454),(1485,119687825596956837415600194),(1486,4612235516959112183844),(1487,227057338966066),(1490,1582216129874555527191914881269764),(1491,193520556695584),(1495,153933775577095),(1496,106390158108042179981795401),(1499,1603340847750127651),(1501,14462819353825609121798),(1502,99516339626008),(1505,8032626513990533241755717719015430),(1507,564532698138107373520033136656),(1508,100616656707686),(1510,202317723697231),(1513,309521886043794948981476851748),(1514,12101424440460527869977),(1517,1441187617638129681),(1522,1107986675685277735),(1523,309521886228262389717431394345),(1524,1711436583582261277),(1525,1603340297994346537),(1526,99516071190556),(1528,2576145827663652890332513010057222),(1532,240188780772717486579109855257),(1536,136903627710648),(1538,4612235519709703151657),(1539,37783433377473433627410473),(1540,169882935853115),(1541,4612235519711716933712),(1542,14093884496544365551703),(1543,4612235519711247114276),(1544,4612235513113841344553),(1545,2892057),(1547,4686036006805437251632),(1548,38387896287285699708436560),(1549,14499438109751106387972),(1551,68916889258322026468835528),(1552,1107988325019869334),(1558,32644723786275776908001300),(1560,1121518367436087494),(1561,3023169),(1562,1445717610041311280),(1563,1715938534814793778),(1564,846777897163366428),(1566,84628386433217747979804692),(1568,28412966863725374375903252),(1570,1121499123163668532),(1571,4685968447312595968073),(1574,1387164214258737193),(1575,13577312605488040771629),(1576,111225344864155832655814697),(1577,1540340480276619286),(1578,13134568225872584024105),(1579,9298280510620221227080),(1580,1720444884026638427),(1583,990910679707459780),(1584,619044377066945490596832665768),(1586,238048629882912),(1587,194068164771872),(1588,12987016787982039982112),(1589,240189082819574328067079929862),(1590,1121531560635834521),(1593,37783433354953239219109968),(1594,9187586552426478887065),(1595,973040820109890091590711558148),(1596,17114800240),(1598,1121531561575620792),(1600,111225861386506744732852297),(1603,2150185509078721673959301611405318),(1604,1121531561441304760),(1605,208915598811243),(1606,517249969199395741771411336494911381028870),(1608,119696643086575924498661382),(1609,10920927384338698674214),(1611,107599010140683813456879657),(1612,13577312605488040910893),(1613,419240837358325359305714266051415610802180),(1614,119988322805688494725439494),(1615,119997251088368065554096134),(1616,972894631594459229),(1618,37783101313557162728202281),(1619,3578997151557035933713),(1621,1441205211434917905),(1622,51177326554227825285614408649511403526),(1623,435579043897361967706576557386363226685446),(1624,7139886082166854862425599756697687),(1625,208915598680155),(1626,973114565064546966433114931204),(1629,136904701427878),(1631,75263565330344543872532632),(1632,9187446939738518765720),(1635,3800421132487614578713),(1637,6288240240178592523154040880807956),(1639,20771479616322655426023469252228661254),(1640,136903627808952),(1643,4686036006804967432228),(1646,1441205211434975257),(1647,208915598762029),(1649,101167216934956),(1650,37783101313559911037378585),(1651,1657386792527208457),(1652,13134568224770857803817),(1654,229263543345244),(1655,435579043897361967706576557386363226660870),(1656,12148170806),(1658,14020912673430744506413),(1659,980563363679048010365646946333),(1664,208915598762085),(1665,11363649242107258019859),(1666,114860497212369227316109332),(1667,1720444884026638419),(1671,10330505473189352775685),(1672,84628386370172851560062996),(1673,103915996815404),(1674,38388006967746293205270566),(1675,16711688304),(1676,16711024704),(1677,136902150701168),(1678,13134644792563942072356),(1680,990910679573217414),(1681,136897520074816),(1689,4612172453921891262489),(1690,17114800224),(1692,102816686710932),(1693,75263454514756167123238956),(1697,309519165776233372578952298518),(1698,534854480019477870189562601570),(1700,1607845547023810630),(1701,1720444885033402462),(1707,12148170810),(1709,609133602681357529795976945830),(1713,1876135),(1714,6789226075724600008856),(1715,1121502422638190758),(1716,13577312605488510410769),(1719,563003285439946777),(1721,900821091886497831),(1723,3800421132487614603289),(1725,99516339626068),(1730,567611759686263561220191520715571594469382),(1732,1711436585126076493),(1733,1711436584656314445),(1739,93546062451159088094922321490890741448934485527674884),(1742,1720444884831944751),(1743,37783433323401100503883788),(1746,846779546632364180),(1747,1878069770264682516),(1752,1121496371229884470),(1765,1116976276176281621),(1768,1896074823529291812),(1770,1391629878721429524),(1772,1391681011582804004),(1773,37782916796572980434305056),(1777,1121502422705283250),(1781,4237311749177297954312641969703057930632445958),(1783,11806353092075116109849),(1786,1387137825308483604),(1787,117108257234972),(1792,37783433354953238615048212),(1793,309521886228262389718572482633),(1797,1711436586065731629),(1798,1711436585125912605),(1799,11437229051169701388310),(1801,9187478466035421749398),(1804,1441214009675620369),(1807,279807698323495990643430916169),(1809,1121523315103834265),(1818,1261096408027676692),(1821,9187586551327168585897),(1822,1121514519010926761),(1823,75264709028462819206832230),(1827,16980582526),(1828,9224480051020600803506),(1829,1121505171081592934),(1830,16845856894),(1832,11806425167262682292249),(1835,1261025489930362888),(1836,1121522215726776504),(1837,1121521659997356128),(1838,12349530247),(1842,4612172462716038299684),(1855,9187446923792512253976),(1856,8634107672321068671133),(1857,140204443566176),(1858,137487037547788311558150771558505498329092),(1860,4612235516962333802532),(1862,14564384921),(1867,4686035998008269864989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e4052809718ed 0x1a9417a899314de 0x29ec3ba8227042e 0x173a124c5c30bba) (w 0xd8c01f425d87de 0x1c7c21080e70972 0x1dd43b986fb0c4e 0x8dc2ee403f8ed2)) (q (w 0x183c24a8629007e 0x25c0b880c51936 0xfe136826b014a 0x1bec635845b14ed) (w 0x162c2c885dd0ed2 0x29dc2c4845a846f 0x1bec3b785dd18d6 0x8dc01f869b12e2))) (q (q (w 0xfe0a38227042e 0x51c01f821319b9 0x1b7c23189de807f 0x51c1358c9f0b16) (w 0x8de1b183d88427 0x48c374842101ce 0x12d42318a770e12 0x1bec544871f0972)) (q (w 0x2be4109869b0d46 0x51c113821703d2 0x48e29585170422 0x27aa0f4c75d03f1) (w 0x2be44ef846305ea 0x145c2e18227042e 0x1c2c23f41f98a56 0x31a455b844d0c32)))) (q (q (q (w 0x27a2109c1470066 0x84443542179af6 0x17cc4fc891d042e 0x23243d889010bd2) (w 0x2ac47182178066 0x3942113c0331242 0x21d41e78229186a 0x92401f427590ce)) (q (w 0x24ac46e890d007f 0x2302124c9510f8a 0x9de18e831b06ce 0x844140cb1311f9) (w 0x1c7c5d78ba704ee 0x1afc32886d30dda 0x8a472886bb0d7a 0x9260a382750492))) (q (q (w 0x2ac1528a79044d 0x38f4124427591c6 0x9fc2f481c104ea 0xa942f985af1912) (w 0x70605588e3044e 0x85e01982171241 0x23f435f871f0425 0x1444291891111ca)) (q (w 0x232c46f85211ca2 0x17d410b8c890212 0x70415285af0be6 0x20720e0c8e30156) (w 0x17d44178211011a 0x208c41485f3106a 0x236019882b0f1a 0x48e0a381f90245))))) (q (q (q (q (w 0x2ac0e0808d1071 0x238c2f8884511c6 0x2c70781f4811b 0x25408586391836) (w 0x2bdc0718b6f006a 0x1ae434886b70d4e 0x4e418a86bb0ca2 0x2562fa880c806b)) (q (w 0x2ae2f4803313f1 0x31c17c82fb0069 0x241c3dc8cd1124a 0x32242fa88f311a2) (w 0x26342f185e90b46 0x4e411483150d72 0x79415780ab0a42 0x17a46d881330272))) (q (q (w 0xd62f480951576 0x1bb46448b131009 0x39443fc86bd055e 0x1fdc10885210452) (w 0x205c4008789100e 0x178a04ac0331012 0x2ae2908e51131e 0x142c28c84dd10a1)) (q (w 0xabc644884719ca 0x11d405580331096 0x4ce3b781428217 0x9b46d389710d72) (w 0x42c41e82550142 0x2ac42488430f22 0x11d4055883f08ea 0x24c12982788217)))) (q (q (q (w 0x24bc0638c3d050a 0x32245098cd10316 0x248444b80d5055e 0x194435b86a70066) (w 0x153a0a1ce510d76 0xd041ca84e5076a 0xfbc58688fd0e26 0x251461e892f0862)) (q (w 0x50c43c832b0142 0x1aec35f86510e3e 0x248442c88971ca2 0x12ac0a380950216) (w 0x168c06d856f006a 0x2342f4803311c6 0x36e0638af2806b 0x20da01ac1150069))) (q (q (w 0x11d40f940f981f2 0x297435c898d0bc6 0x206c41b80f90a42 0x3e604680350fea) (w 0x20dc07c85f11071 0x265c4c94035806a 0x2762085ca3b01f3 0x11d401f8da70246)) (q (w 0x1d0a01fc0a10272 0x11d4055412383d2 0x17cc4fc891d0157 0x212c47185e91242) (w 0x17c404680331012 0x254406413991c6 0x251428e8280812b 0x394435e86ed0156)))))) (q (q (q (q (q (w 0xcac43741438452 0x79628c8ce48383 0x2164428884f108e 0x50c0e08e5a83e7) (w 0x16bc1528c7c8383 0x1cc45f28b4e83f3 0x24d472d86b7069a 0x50c18a892511e6)) (q (w 0x17c42d785e90452 0x31e404a81f30bea 0x2db42f882610336 0x7e464485510bea) (w 0xa942d7808d0272 0x21d20a1c8e3006a 0x1f1446e890d007e 0x3a0c495881310aa))) (q (q (w 0x17cc2f885e912a2 0x14846878122807f 0x23cc468890710de 0xcf2091cbaf1576) (w 0x343c36f83670d8e 0x21e4288895d069a 0x257c497894b11fa 0x2ac1248277174e)) (q (w 0x1944369871f0246 0x1aec35f896d131a 0xcc11483150d72 0x2adc6d387188247) (w 0x211c41e84750142 0x48a0f9c859109e 0x2540f981c1099a 0x32240fc8143007e)))) (q (q (q (w 0x9fc2f482a50aa2 0x17c409c80350b5e 0x238c2fa8b6d0be6 0x2ac41a4035811a) (w 0x1fd440d8839105e 0x17c42fa85f3006a 0x1ba01ac08d11c6 0x1aec099403f85e2)) (q (w 0x1bb45368c9a80df 0x77c35c86bd12da 0x5cc0c282f905f6 0x3232046c2551cca) (w 0xc545928ccf1c1a 0xbec4b886bb0ede 0x2bd204ac0a112f6 0xbcc12b861f00c6))) (q (q (w 0x369c0b4406385ea 0x25ea055c0a108ea 0xfa407f41239baa 0x5940b182470582) (w 0x8cc31c8c9b0cb2 0x1b04352831504d6 0x95c3b487750d5e 0x87c1198a7681ff)) (q (w 0x238c62280348267 0x50e1578b588273 0x223a0b2c2f110b9 0x1fec449888503ca) (w 0x7064b98ce482d3 0x1fec449888502d2 0x50c64480eb05e2 0x17d40b282af0be6))))) (q (q (q (q (w 0xd40198139113a 0x238c0e885e90b46 0x225c01f887881d7 0x3ac2f485a30f9e) (w 0x794386403f91c6 0x34465878b1186 0x32240a1819b11be 0x17d42f98865054a)) (q (w 0x168c01a8033007e 0xfe47181d10bd2 0x17a42d184310795 0x24dc04a880c81d7) (w 0x223446889070f72 0x74204acb6d1576 0x3ae47180d501d6 0x24c39b80911105))) (q (q (w 0x23340374139828e 0x31c4b8892b120a 0x51c091897b0046 0x104c740841080df) (w 0x167c1f88e488247 0x17d446581390246 0x17a42d184e30a6a 0x146404641438ba6)) (q (w 0x12a446f808d8e1a 0xd1c57083190d6a 0x50c2fa88cb0272 0x3ac01a88e30be6) (w 0xefa0a1c1d1007e 0xc8c0b2c02900ce 0x5920b4c413064a 0x5a41938165864a)))) (q (q (q (w 0xc9c6508ab682d3 0x23f406381af0e46 0x1f3c44b8951125e 0x4e40a381690286) (w 0x238c2f985f51196 0x50e0e8803f01d6 0x2dba09cc1391195 0x10f446541698466)) (q (w 0x6be2f988e28337 0x57c2408105022d 0xeb40338069072e 0x57e16b84e30a6a) (w 0x1ad4254808d0019 0x57c46f88830632 0x10f409c819b035e 0xd418880d50286))) (q (q (w 0x3ac01f81d111c6 0x1bc06d892e811b 0x17a404a406f84aa 0x125409940db8be6) (w 0x11d428c80ab13c6 0x225c449888f1116 0x1bc3cc88870ff6 0x331c0b481968157)) (q (w 0x201440880c705f6 0x1e24403880b1026 0x28405280971002 0xe42037cb6d00de) (w 0x138427b8343005a 0x70444241338a6a 0x1bc3fd88971126 0x28041ab80950266))))))) (q (q (q (q (q (q (w 0x7ac2f1406f8b46 0x26341358c8b0cae 0x9540ef86b912da 0x204c40787fb0a32) (w 0x205c4008789100e 0x2ac05080a5012e 0x17d45b6806f01b6 0x74401a85e90be6)) (q (w 0x23415f80eb11c6 0xfaa037c8c7007e 0x36143388d0102e6 0x220a046c733131a) (w 0x26cc253406f80de 0x7741e28b41025a 0x1d8c12e812907ba 0x174c1328b1f0b56))) (q (q (w 0x168c2fa803501aa 0x1bc15285f30bd2 0x1ba04ac8e303a2 0x2ae47181d11c7a) (w 0x1a9417a82f31935 0x39943ba818502e6 0x24cc28c83d30cae 0x1ee449b88f3075a)) (q (w 0x32243dd88d1120e 0x170c12b85e90b46 0xa942f985f5113a 0x358c04340db91c6) (w 0x17a42d182a51912 0xbd46468062810f 0x2e7c38f876f174e 0x25c423884630042)))) (q (q (q (w 0x42c57a869b0d46 0x170c12b861f1326 0x361435c4063828e 0x25ac30a831502e6) (w 0xf4c74240eb8c76 0x23c44948927181e 0x4a63da8905119a 0xcb40c5808d169d)) (q (w 0x29405e80d90512 0x3aa046c4c1069a 0x23465340eb828e 0x3ac4dc8949069a) (w 0x23e44a082f305ea 0x1f1446e890d1256 0x2942e1835704ae 0x36c0438063012e))) (q (q (w 0x22742d18c8901aa 0x78447182a50be6 0xdb2046c5e9006a 0xd3401c86bb0da6) (w 0x23d45e388cf062a 0x11c42318ccf127e 0x28ec2ee86571916 0x3ae0a385c301fe)) (q (w 0x4ce46a8b9f10f5 0x943e08d430f79 0x1c6209cc023004e 0x50e5d3890905aa) (w 0x26e4094813901d5 0x4cc1ab82f305ea 0x170c0a3814304ae 0x424043808d01d7))))) (q (q (q (q (w 0x36c0318097014a 0x168c1528c8901aa 0x78444e85e911c6 0x35cc2764087806a) (w 0x28ec39c8471144e 0x3ac51880ff099a 0x204459d82f305ea 0x201c4058813100a)) (q (w 0x2842a888010f12 0x18c0528097010e 0xcc2e180db028e 0x22742f9803503c2) (w 0x168c1528c8901aa 0x2ac00685e911c6 0x74401f806f012a 0xfe08a8035904a))) (q (q (w 0x18e0f48181193d 0x238a037c11d1cad 0xa3a043c0b713d2 0x9844718b570536) (w 0x2560148a1e811b 0x3ca055c2f11151 0x149c53f40db8056 0x110c644834681d7)) (q (w 0x3fe66f83a681e7 0x4562f682030b89 0x62c1a5848d1ab5 0x270c5a58ac9172a) (w 0x89409841298e62 0x4ce2188c5e8263 0x152a09ccdd104e1 0x1fca0a1cc0f1bb2)))) (q (q (q (w 0x57e00389230066 0x9aa0b4c1410629 0x5d412a81950d0a 0x61e13281868303) (w 0x65e4bc898d168d 0x10dc455832f1645 0x169c19483e1084e 0x79c455419b9162)) (q (w 0x2f4070803106ca 0xf1c32780a30336 0x267c24684790976 0xca4458813b0e32) (w 0x65c5b381891176 0x66e0518479080e 0x38420f8521046d 0x1284000808f00a2))) (q (q (w 0x1974374870f0202 0x16fc37287090c6a 0x48403b839f0b12 0x2bec03a85e30bbe) (w 0x1dbc06e811117d2 0x66c37c86f30cce 0x193c38c84bb133e 0x22b445381970dfa)) (q (w 0x609d84790146 0x31b2047c5210bc5 0xac44c440dd8b4a 0x40651685da81c3) (w 0x1ffa090c13b1d2d 0x29c04f419785a6 0x18e4356897915ba 0xc240a287050dfa)))))) (q (q (q (q (q (w 0x31c5fc8b450616 0x11b42de849307c6 0x13046a48c54813f 0x66e0508c3c814f) (w 0x33615380cd0b55 0xec0d7c2310379 0x251c2c78e888077 0x270c4c141bd9cca)) (q (w 0x6c40ce41c18df6 0x7d41d284d8833b 0xe5c08641b18a52 0x7461738844821b) (w 0x672047c475011d 0x2694032834d0cf6 0x824665801300f2 0x9bc07280e30192))) (q (q (w 0x1a943138285162a 0x1bbc37c86a70df6 0x4e06380a904aa 0x337c02780750dbd) (w 0x1e604b8330809f 0x39650b898d1509 0x3aa0cec51909a1 0x3ae4c68a1702f2)) (q (w 0x7762ef83bb0bb9 0x77e0e4803106dd 0x176a0f2c5211189 0x32ba0f3c5c108c6) (w 0x7a6645807d00ea 0x25ac0f5c4550c75 0x1964060870883e7 0x73c062847108c6)))) (q (q (q (w 0xbcc51d82f10c72 0x1dbc0738cab05ea 0x25c43578a890d76 0x2942e1869b0d46) (w 0x95c0a38af5012e 0x18e03180fe8183 0x9ca062c2570581 0x17c402040ff993a)) (q (w 0xad460041cf8c02 0x8462908ca483f3 0x4565f881150af5 0x5a2109c1a51725) (w 0x185c51d4217845e 0x27aa113c2f505e6 0x3412109c63b0426 0x28ea11bc46d0a32))) (q (q (w 0x319c55b424788da 0xbec0b581e88493 0x29ba0b5c6bb0ede 0x25b44c680791bd6) (w 0x265456d425d8b86 0x1dcc3968a8484df 0xf54118858084eb 0x26343678cf684ef)) (q (w 0x147c10b86b912da 0x170c70542798a1e 0xa1639586568503 0xa4c3cd85a90f95) (w 0xb4015879d04ca 0x1e6c035806900ce 0x1f2c1508288850f 0x1e6c016802b051f))))) (q (q (q (q (w 0x1f2c15382888527 0xa5e3cd802d0056 0x1efa15dce5d0f35 0x37c3e388451336) (w 0x7c4b6825d00c6 0x18e2e187a50f5a 0x337411785f30f8d 0x1c47580630d72)) (q (w 0x1a945ed81ea80c7 0xbd403187750d82 0x1e943d6801f05e6 0x17d44754063850e) (w 0x18c3dd81eb800e 0xa6c01a87970fbe 0x1f7c3e7879b0576 0x1f2c00388eb052e))) (q (q (w 0x97626e87be80c7 0x18e03182930f41 0x1f2a149cc3319b9 0xbdc03188eb0be2) (w 0xb414782871152 0x1e2a031c79b0056 0x4143c5428782aa 0xa3e1718844820b)) (q (w 0xfb2126c0a50499 0x92c0e24297828a 0x231a0e2c02d0052 0x23aa14dc78b05a6) (w 0x17cc3e542bb8bf6 0x1e1c15c81c6857b 0x6b40e288a9007e 0xafe3e5802d0052)))) (q (q (q (w 0x18c3cb817d1449 0x33046bb87b68583 0x18c13f802f0fbe 0xcc3ef42c98f96) (w 0xb563d9844905a7 0x32ea16cccbb0f85 0xb6e3e5802f005a 0xaf43e980071a31)) (q (w 0x1f4a170c56f0f96 0x71415f88a9000e 0x1e5c6ab8de2838b 0x180416787cf192e) (w 0x4c418188450f3a 0x1f2c035806900ce 0x1ccc50b873b0d0e 0xafe03181951696))) (q (q (w 0xf0c5508e130f6d 0xa4015815b1196 0x1f4c3e58069005e 0x1c8415f825c85c7) (w 0x1f4c017802d09ea 0x1f1c035838f0ada 0x11d4639425d85c2 0x1f3c3c585bd0a32)) (q (w 0xadc07a81cf02aa 0xac014815b1196 0x17dc12e41558f96 0x259c422415b8f96) (w 0xafe2fb87ca84bb 0x1b443a78a830f85 0x1e5c16084c30982 0xb43d287ad003e)))))))) (q (q (q (q (q (q (q (w 0x1f2c00385a3045e 0xb0619783cf1152 0x23ac03185d3118d 0x23aa173c8a9000e) (w 0x1c2d182ef8bde 0x1a425387cb1152 0x111c0d383c505ce 0x9fc035802f0876)) (q (w 0xe3c1c687cb00c6 0x543c542e7835a 0x232c1e78acd04f2 0x2114178879d0bea) (w 0x1eb400f87cf0302 0x19c12880690f4a 0x23ac1178063035a 0x1c8403587cb000e))) (q (q (w 0x1f1c0ad88a90f2e 0x23ac3e585f105c2 0x560ad88a9000e 0x18c13f802f034d) (w 0x1eac00a81ad0f96 0x36c5de815c802b 0x542fa82b101ea 0xa4015878705ce)) (q (w 0xb843e5806900ce 0x56c454800711d6 0x1e742e98166802b 0x194417886ed0e36) (w 0xf3c0a380e70ca6 0x23ac035806900ce 0x31c3e580070b46 0x17d43dd415d80c6)))) (q (q (q (w 0xac4eb87b702ba 0x168c475822f005e 0xf417087c7000e 0x5401989030f56) (w 0x1ac034815b1152 0x1eda0b3c7cb00ce 0x10f421888cb02ba 0x1a401989030f96)) (q (w 0xf40b3806700d6 0x1f1c11787ab002a 0x560ad88a905c2 0x240c19f843f06ed) (w 0x19c01780290066 0x59e3e5806b00d2 0x59c3c3844902c9 0x540d987cb1152))) (q (q (w 0x56c454800711d6 0x7ac3e5401585c2 0x56c30387a082b7 0xad404a415b8f96) (w 0x59e3e580150f1e 0xa43e582b5038d 0x6ce3c78181805a 0xa41df843f05a9)) (q (w 0x71e3e58067005e 0x7ae003803f11d5 0x2563e582b90129 0x94645481eb0f0e) (w 0x5600a878f02ce 0x3a5a0b3c2e30e41 0x1f4c09787cf0926 0xadc2fb80f5039e))))) (q (q (q (q (w 0x110c46580290056 0x30d410b40f58f96 0xaf43e383cf045e 0x1e2c07a88a90082) (w 0xdec3db80b30f56 0xa42218133082e 0xecc1da850b0f96 0x1e3c4658015075e)) (q (w 0x152442240f5812a 0xb0412a899d0f7e 0x1d6435280630f2e 0x142c1e7822f0b02) (w 0x23ac15e87c7002a 0x36a10bc8a9000e 0x1e2c10b82b1177a 0x1f1c173822f0eae))) (q (q (w 0x5428587cb057a 0x22a400388eb0f0e 0xa4224837281b7 0xebc1d987cb005e) (w 0x5543df4217802a 0xf3c17187c313aa 0x1eac3e5802f0ade 0x124c68c82bf0fa6)) (q (w 0x1f4c1e184250f6e 0x1a4017802b057e 0x1eac06d8311071a 0x1e3c07a87b3042e) (w 0x1e1c3e588cb012a 0x5e414883fe82ab 0x1efc3c9846d065e 0x14fc29d85430f9e)))) (q (q (q (w 0xffa13cc0150a16 0xcbc2368e03082a 0xafc0d381668523 0x1edc1f182790f8e) (w 0x1eac06d81550876 0x1e3c07a87b3042e 0x9fc0178787012a 0x232c1c687cb00c6)) (q (w 0x65434381d2812b 0x8940f287210eb2 0x1e5c509878f034e 0x1f3c3c9846d1602) (w 0xbc01685450a92 0x543e5806304fe 0xf3c04a835d01aa 0x2a43cb40db9196))) (q (q (w 0x1e3c2c48a0513f6 0x17645ba82910a9a 0x1e84285802d0052 0x1efc197856f0066) (w 0xcc30087a081eb 0x36c07a87cf0f96 0x36e00a88cb012a 0x1e2c155809315cd)) (q (w 0x11b455e8797185a 0x1efc3c981790c82 0x14ec2a1878f0f9e 0x36c3e381c50a7e) (w 0x142c3e580330f42 0x36e04a88cb002a 0x7143c782c905b1 0x25406a802f005a)))))) (q (q (q (q (q (w 0x1ac03480db1206 0x6ca07ac7cb00ce 0x18c16d87211aee 0xed41d981330f6e) (w 0x1a406d8903002a 0x2543e5806700d6 0x8bc01e815c82ab 0x5540aec8a903d6)) (q (w 0x4cc3db80f50f8e 0x1a403380db1206 0xecc1da87cb00d6 0x25604a88cb002a) (w 0xa404a83750f55 0x541d783b3005e 0x139c1ac401582b6 0x36e273835a812b))) (q (q (w 0x1c8207ac4f10e41 0x139c0d5413389ea 0x59e2d2872082ab 0x1c820d3c5b10e41) (w 0x28fc39041ab86aa 0x7165bf87208367 0x1c820e9ca210e41 0x2d5439041e595fe)) (q (w 0x85e539872083d7 0x6a213cc9d50e41 0x388c39041a989ce 0xafe27c8720857b) (w 0x3182160c5990e41 0x70c39042c989ce 0xb5617487208387 0x1c8203fc4e700fd)))) (q (q (q (w 0x61c39040dd81ba 0x55e2738156830f 0x378a16cc2db0e41 0x156c58142db84c6) (w 0x1c643a78c690966 0xf3c3d287ad003e 0x71a170c15b1196 0x1f2c00388eb0be6)) (q (w 0x56c0b242e382b6 0x1cdc04f87de82cb 0x340b284370892 0x17dc300860511d6) (w 0x1eb400f82e31152 0x232c3e580630f4a 0x1ac034890302b6 0x274c640409f80ce))) (q (q (w 0x1c3416c84db0a16 0x11b41888d1916ea 0x342de815b1196 0x1f2c2fb88eb0c02) (w 0xb8e55082d882cb 0x2c22173c15b1196 0xb9c39b843b0b4e 0x346447581650fbe)) (q (w 0xbc01583110bee 0x5960ad87cb00d2 0x1c8c4c686c103d1 0x13ec15f84b305c2) (w 0x67c2128397091a 0x1eb400f802b0876 0x54017802d0f4a 0x1c2d188eb00c6))))) (q (q (q (q (w 0x11b401987df0f96 0x56c46583cf001a 0x922016c8a9045e 0xac078819f825e) (w 0x22a40ad88cb0052 0x1004379816a81e3 0x1e943d6801f0126 0x232c23688a900c6)) (q (w 0x3ba0b5c00d02b6 0x5ac07885b7033e 0x8bc016873707c6 0x17cc00688df08da) (w 0xcc47587df0be2 0xd140b288a9000e 0xac481809f1186 0x1ac03480670052))) (q (q (w 0x56c46587cb002a 0x110c27f4015904a 0x5040a3878b0fbe 0x1f2c014802b025e) (w 0x1cda016c15b1196 0x31a42468c3115f2 0x1e9400f824908e2 0x56c46587cb005e)) (q (w 0xb418a86bf0e3e 0xb640ca855b0076 0x1bb4628858109fa 0xc5435d86bd0d06) (w 0x54031822f005a 0x56c46583cf104a 0xac21889e4803f 0x23aa015c7cb005e)))) (q (q (q (w 0x7c45485f705c6 0x1cdc3e5815b1196 0x34a00fc0150056 0xb646f8d190be6) (w 0x5743ef403b8f96 0x7c0068601039e 0x56c46587cb0076 0x7e00a802b0e6e)) (q (w 0x17dc2f981c71151 0x7c461815b11d6 0x18141df402b8f96 0x10fc033802f0052) (w 0x543e5801f1186 0xac00388a902b6 0x540d68250802b 0x40200ac0150302))) (q (q (w 0x146414885890b1a 0x25ea00fc46d065e 0xbc467840298142 0x10f4471402b8172) (w 0xac017c4831a42 0x22a401987b3064e 0x2e2015c0150fbe 0x1ecc0158d57005e)) (q (w 0xc9c15d88a90066 0x35a015c0150fbe 0x23ac1af88e3002a 0x5cc6cb402b8056) (w 0x178c135824d0b82 0x1e467a8a5f0bbe 0x173c44e402f9a02 0x220c06881768077))))))) (q (q (q (q (q (q (w 0x227432785cf01c6 0x232c0a3810b1b4e 0x24c05c845f0906 0xe4c1928413021a) (w 0xc9c1c583230722 0x238c2d1826701aa 0x1c47580330f66 0x11ac6884063802a)) (q (w 0x7cc0608c6a80cf 0x12d455b821b018e 0x33746f7806f01ce 0x1ae4327871917b6) (w 0x19c050803d028e 0xbc03d85e280cf 0xc8c033896d131a 0xd435a84a90632))) (q (q (w 0x230c2ec800711d6 0x232c2188737087e 0xcc3d98063087a 0xea017c01511c6) (w 0x24457a888304ae 0xbc22f820f0126 0x230c39b8147007a 0x10f421f84311196)) (q (w 0x1c475803500c6 0xcc3d9832711c6 0x230a017c0150bb2 0x10fc04986271a22) (w 0x2bf4086820f0eea 0x17d43c588cb0916 0xe4c046808706be 0x21942ec838b0722)))) (q (q (q (w 0x168c01987b3005e 0x5400388eb11c6 0x18e21880d08077 0x35ec24582f10055) (w 0xc8c1c88d210826 0xbc43285d90716 0x35401987b3000e 0xae00a8883064e)) (q (w 0x10fc4618d771c95 0x23ac01a81ad0056 0x168c03187370bb2 0xcc3d988e3000e) (w 0x220c192832701aa 0x23ac01a803b002a 0x391a015c5d9000e 0x238c015800d000e))) (q (q (w 0xbe21784228057 0xd624b811d0969 0x8ea01dc0150ce5 0x541c84063802a) (w 0x1a600a838a80cf 0xe4a035c015064d 0x54191406f802a 0x1ee00a823880f3)) (q (w 0x1b2043c01516ad 0x54690406d802a 0x24600a823c811b 0xeb204fc015041d) (w 0x124c0904015802a 0x30601c8aee8173 0x3461518bc9162d 0xfa06bc42f0365))))) (q (q (q (q (w 0xabc0f2403f835a 0x227416682da81e3 0x42e15889fc8203 0x6f2086c62104e1) (w 0xe72090c5270306 0x98c521415b8582 0x5962d18aac82bb 0x3da086c5e10219)) (q (w 0x6f20b5c443054e 0x22a20bbc51902fa 0x67e3ef81818056 0x34c45440418082) (w 0x117c035808c81a7 0x229406f8838811b 0x17fc0e741b3928a 0x18042ff8040838f))) (q (q (w 0x111446540418be2 0x7a60d58cc0839f 0x232a0f9c4351195 0x12ac253420f8c0e) (w 0x8ee25583c28473 0x122a11ec4ab0911 0x12ac30442498956 0x9c6255860a84a3)) (q (w 0x9d2148c5c3180d 0x80c02f42758a32 0xaee35a8a6080bf 0xba08acbcd0229) (w 0x2c4169402f8356 0x124c5ca40b19152 0xb4e00388a8857f 0x269216ccdcb123d)))) (q (q (q (w 0x1ad453b42db8d6a 0x30e35a80c285c3 0x1b7a171c6b50c75 0x1ad403242e78d6a) (w 0xba635a863880cb 0x186217ec6b50e11 0x1ad430842ff8d6a 0x22635a80888603)) (q (w 0x2eea187c6b513d5 0x1ad45c343138d6a 0xc7e35a8cae863b 0x632191c6b51749) (w 0x1ad4566418d8d6a 0xcae35a87a6864f 0x2f0a196c6b5190d 0x1ad44b443318d6a))) (q (q (w 0xcee35a8b108667 0x19a219ec6b50c8d 0x1ad40a5433f8d6a 0xd0635a86f48297) (w 0x1c21a1c6b5116d 0x1ad467740718d6a 0xd1e35a8cac868b 0xe221a5c6b512e9)) (q (w 0x1ad45b9434d8d6a 0xd6635a8b9a86ab 0x4a027c6b5009d 0x1ad411340138d6a) (w 0x84e35a8212844f 0x3d20eec6b503b9 0xfbc017435b8aa6 0x7cc1ab402f834e)))))) (q (q (q (q (q (w 0x27bc4ff41a7839e 0x16d409441cf84aa 0x7ce6bd80ba8253 0x3ee07d80fd0695) (w 0x3ec23485eb08a5 0x6c1838bf10646 0x305c2c68077060a 0x2fac5db81b109b2)) (q (w 0x8946028c111b3e 0x6e2de851d02f2 0x15a03bc34d1b11 0x149c2f14057813a) (w 0x6be01b81ae81f7 0x2b5a05fc17f017d 0x5f428c827504de 0x2b6a0bfc46d0152))) (q (q (w 0x2a456b858b1492 0x294514426f88da 0x2f240c3417b82f6 0x60c4734187853a) (w 0xd7e6098c68869b 0x1f7a1b0c0810965 0x314c0994363816a 0x12d2099c18b0506)) (q (w 0x76c422436186c2 0xd963fe889a83b7 0x65e1b282cd032d 0x52e1b0814b0969) (w 0x13e4c68057009d 0x311c02bc20f11c5 0x3a3408d42cd8ab2 0x230c0ad82cd0e6e)))) (q (q (q (w 0x17dc471411b808a 0x46c1b2c8eb059b 0x1814471411b91be 0x28ac386411b8236) (w 0x92c46f8865108a 0x1e427080930482 0x2440a880cb01de 0x984129815b0546)) (q (w 0xa8c08d81c90236 0xa342d488e281df 0x722077c0ef0546 0x3bc06580ed0122) (w 0x291c47540918546 0x15bc4e582508197 0x238a048c0910546 0x238a048c0911a2e))) (q (q (w 0x15c04880ed8c02 0x286454f4091859a 0xa1426840ef8ef2 0x46e26085190b86) (w 0x54639b8e8d0a6d 0x14740cc8a191931 0x7266b2875482b7 0x2272125cb490595)) (q (w 0x1ca400d42519466 0x1da43ba876f0d2e 0x124c0e2401b8596 0x50455b41c587c6) (w 0x2e4c0f3832c84a7 0x26346818bb719d2 0xa1628c896d142e 0xa362de85731715))))) (q (q (q (q (w 0x2edc19c858f0499 0x285c14284d309b2 0x261c5a542859a06 0x7920cac195192e) (w 0xbcc1a342a3887e 0xa1628c8284859b 0xc861bc83210515 0xcca160c2c10515)) (q (w 0x20e2bd85790106 0xd1a196c0390185 0x1b0409e82f905f6 0x4ac11c413d8d4a) (w 0x12b42bc412b88b2 0x14743d7822286cf 0xda615588648447 0x255441c80f110f1))) (q (q (w 0xdae105886081e3 0x52609b814905d1 0x278a1b6c49118b1 0x30a1b9c4750282) (w 0xdd614181af017e 0x32d2167c2cf1089 0xdde1858313031a 0xba21bec46d0bb5)) (q (w 0x23aa1b0cd9d06c2 0x19c11e43818606 0x42c0cf423d80d2 0x1a40338248870b) (w 0x16dc03c8aea80cf 0xfdc17280b716a2 0x39643f3406780ce 0x1fa41fb82b506a2)))) (q (q (q (w 0xad460087e1003e 0x1fb2034c3510fce 0xa32034c0690c0a 0x1df408a40b78a32) (w 0xcec5c781450dda 0x310438089b50742 0x9540098aab0616 0x124c1f180c7168a)) (q (w 0x2f2416040138152 0x9264ed8a4a822b 0x5e411283cf0445 0x83c11b89148447) (w 0x1bc443682ab0546 0x1ca435289950ede 0x1464269872f0e5a 0x5bc2628601125e))) (q (q (w 0x364458892d11e2 0x6dc0dd822f007a 0x6bc05f80c302de 0x245205fc0c7119a) (w 0x89a061c7e70066 0x1a543b781ed19be 0x3c13986a112e2 0x8400280030022)) (q (w 0x95c12282268007 0x7b2002ca6f0b86 0x1a24004837f0646 0x1dc18f400985d2) (w 0x24007c1dd0b82 0x5a466f800505c2 0xba434480030682 0x1618a81370042))))))))) (q (q (q (q (q (q (q (q (w 0x2b64537800705c1 0x4dc01081750d42 0x1de6558221062a 0x25c43b780070009) (w 0xc004875d04d6 0xba417186950d12 0x32ac0b4817500ee 0x841108315026e)) (q (w 0x5d431181b68007 0x22040b587dc8013 0x11b41a588c911c2 0x96452f846308e2) (w 0x9ac049801104b6 0x1dc43508cdf1bea 0x5d417c82090012 0x88418a812f19ba))) (q (q (w 0x12004c0310042 0x1a5453782f7132e 0x88400480770006 0xb82001ccab02ea) (w 0xc51181b5004a 0x1a1c3528a8102ea 0x1b0418a81371956 0x337c00740038442)) (q (w 0x260338844800b 0x2e72007cc0914dd 0x65c6d240118a42 0x543864067913a) (w 0x1604102857880ef 0x9cc0b181d481b3 0x198c3578971018a 0x3f42e5810f0cbe)))) (q (q (q (w 0x194187868d08ca 0xa9409e87da80cb 0x1dd411787d704be 0x1f7428c85e313c6) (w 0x14644ee40c58f0a 0xbd416640fd879e 0xcc410f82e2821f 0x2be057852c82c7)) (q (w 0x25020b5c225189d 0x7ec4224015802a 0x11bc249824882df 0x65e107894e82eb) (w 0x24ac352829f04a1 0x346c57d83510eea 0x2b44a7817d1a46 0x22e40488835032e))) (q (q (w 0x16f42cb4015802a 0x544498d231a36 0xbaa00ac8b9129e 0xb74422419783c2) (w 0x75616b8844835f 0xbb20eec2d11089 0x7fc42241e183c2 0x7ee0fe884483db)) (q (w 0x21120fec2411089 0x15442241f783ee 0x18e031884480ab 0x211203dc07b1089) (w 0x83c16941ff8dc2 0x89e69a820591d6 0xe120b0c5f102c1 0x58444e81dd0622))))) (q (q (q (q (w 0xac1b1809e82c3 0x90601587de846f 0x8da0c7c22f031d 0x89c0b085d90012) (w 0x98407082408013 0x2600388eb0012 0xc0c67840e19152 0x2274070825d11d6)) (q (w 0x98c12e88a882c3 0x2a4a004c00902c2 0x3820b0cab71826 0x1ffa004c0090bee) (w 0x74468988bd0002 0x3860ee88c68003 0x3840198b5d0fbd 0x3160a080c481c3))) (q (q (w 0x220a070c0e11151 0x243d980e113d2 0xaac0d7827c81c3 0x17dc1c040e181c2) (w 0x972055cce30156 0x2620d7c0ab19e2 0xc940438c750b76 0x24c00482270f66)) (q (w 0x220c00385a301c2 0x2ac67881af1152 0x1f6a043c041001a 0x26643f88890066) (w 0x1f7c01f8001115d 0x600482271382 0x63c35c8ced1231 0x34ec40484751376)))) (q (q (q (w 0xcc0a389211056 0x39fa01fc009044e 0x1dcc3f3871f04a6 0x11b42e1824715da) (w 0x1fc405887d519c6 0x4454803f0fca 0x17c42f988df0132 0x24c00482270bee)) (q (w 0x604380ab01c2 0x40af81af1151 0x2ea000c009010e 0xac415580e10162) (w 0x7ca01fc0090002 0x384000803f0562 0x5443c640018012 0x2092004c7850f32))) (q (q (w 0xcc477403f856a 0x1bdc1ff40878fc2 0x1fc43f2846d07c6 0x1fc401989208133) (w 0x91c4cb80de8157 0x17cc30280d28163 0x161a080048177 0x392070c3031105)) (q (w 0xa120a3c1790a4e 0xadc2dc415f82fa 0xf0413c41af82ce 0xfbc06b41d18176) (w 0x39e16d80e681af 0x15ea0eec5bd057d 0x37c44e41f38406 0x11e4056810c81bf)))))) (q (q (q (q (q (w 0x95c2e18010821b 0x1624534826c8023 0x14640a142038b22 0x89e2d18e3a8287) (w 0xb8a11bc29d1c7d 0x339c074424585f6 0xa3c3c54247828a 0x11d46fb84168493)) (q (w 0x176c194825188be 0x1d3c50b898d033a 0x130428c85bd1902 0x12c43658c90833b) (w 0xdb42bc89ed069e 0x2dc01a84e90bda 0x1cc44e186ed0e3e 0x1da43b88773004a))) (q (q (w 0xc6c12885db1a2a 0x14642ac85bd0652 0x176a0cec19d0982 0x1dbc3a885ed06ce) (w 0x134439287291386 0x16f428c84c1033a 0x48c386419d8ab2 0x1be059806b00de)) (q (w 0x2ec40e882a311e9 0x1dcc4e1871f03ba 0x1e2a059c8eb0ed2 0x2340598afb00de) (w 0x1cdc46f82b711d6 0x33442ec80bb04e2 0x176405d8271056e 0x6740b389c480df)))) (q (q (q (w 0x2ec13882b711d6 0x2ec46f806f0bb2 0x20a037c20f0f66 0x1bc069408d824a) (w 0x22a4300800d0882 0x24ba037c8eb000e 0x20e2059c8fd1542 0x133410680dd1082)) (q (w 0x156470f40d38002 0x23f41e78a1501e2 0xfdc497843b01a6 0x2564000851d04ce) (w 0xac44e388f081a7 0x34c4ac801f13ee 0x78c24b857681e3 0xdac1b6857b0247))) (q (q (w 0x295c5ca8a6716d2 0x37426085590332 0x270c39486ed01e2 0x1da43b787710e62) (w 0x147406985bd06fa 0x1c454820f0002 0x9c421d81ae81a7 0x9c2078c2050176)) (q (w 0x66610281af0176 0x124c5258d9d0295 0x3544fb885f006a 0x21940788199000e) (w 0x1bec00f846d01a6 0x1dbc37987691386 0x16f41be87730e3e 0x1dc006851900de))))) (q (q (q (q (w 0xcca078c8eb040a 0x125c0a5c36b07aa 0x299c5ca8a570af6 0x13042ac8a9f192e) (w 0x270c39486ed01e2 0x1da43b787710e62 0x342de851906fa 0x1c0698865040a)) (q (w 0x1be03b806f11d6 0x1ba03bc2571301 0x237c475800714aa 0x27dc0f2406f8176) (w 0x3c623685e281a7 0x1ba0ccc5f700dd 0x25b4027419d9a6a 0x5340408580809f))) (q (q (w 0x282c17f846d0cd6 0x322c2f1807d00ea 0xc5408e874f0a42 0x1e143ee804f0d72) (w 0x34d416c40758452 0x5c428081d91326 0x35a403981f503e2 0xfdc00388eb00ba)) (q (w 0x1ae418a874f0a42 0x1a2c34b8229009e 0x1f743c2809d008e 0x1d43ba86a500a6) (w 0x17402f82e280bb 0xc5408e874f0a42 0x11c114804f0d72 0x14c3ee8785013a)))) (q (q (q (w 0x17603a87750d4a 0x82c00c83cd0af9 0xdcc70c82e3040e 0x274023863300ba) (w 0x1dd4352869700a6 0x1d3c18a811d00ea 0x1f743c2804f0d72 0x11e3f885210452)) (q (w 0x13e3f680bb0fdd 0x24c4de4047808e 0x2454063888880a7 0x222c0c487da80bb) (w 0x2ac45e405f9112 0x1f6240878a80eb 0x2062908b2f14d5 0x2ae18f821b061d))) (q (q (w 0x27da08ec1d71175 0x6ea0a6ca4b1546 0x17720b8c021004a 0x76c1624189986e) (w 0x1de4393874e835f 0x5c36d41bb8a3a 0x7460ea878a802f 0x8c0128af10f31)) (q (w 0x28c09d811083ab 0x362c65980aa8223 0x238405d88dc8157 0x340417d80aa83af) (w 0x1f2405d87c48157 0x23ec05d88f883bb 0x81617c824483e3 0xbec0398005067d))))))) (q (q (q (q (q (q (w 0xac11481f51712 0x1dbc350869504aa 0x2b644b886bb05f2 0x1ce00088e2800b) (w 0x442037c0cd00dd 0x95c14840cd88de 0x10e02183488223 0xcf20afc17f02bd)) (q (w 0xd41b0420b8b1a 0x9462d788ea848b 0x8ea129cd3511d5 0x17a4138423b8bd2) (w 0x44e089878a84b3 0x1e2a081c1030f15 0x54c3c5425b85be 0x5660ac878a82a7))) (q (q (w 0x1e2a02ac0550f15 0x45c3c5414f829e 0x46608c878a822f 0x168a084c10903c1) (w 0x67405d8aad04b2 0x7861f183fe833b 0x10a4096c12d0475 0x7060e0864c8477)) (q (w 0x31a212cc26106f1 0x285c38d8b93043a 0x584327865108e6 0x28409d8a95135a) (w 0x2bc20b0c03d02fa 0x1a9c06384930266 0x154c68341338df6 0x31c2498133083a)))) (q (q (q (w 0xbba099c9c30df6 0xe0c033421d9c9a 0x23e140808f04bb 0x2e52095c12b058d) (w 0x270c3768961011a 0x15643b487710e62 0x8740ab82c4811b 0x4640fb82c282af)) (q (w 0x35c096802e843b 0x4b6039886481af 0x9544528187112d 0x38d418b426d84ae) (w 0x68c0e48b1e84e3 0x40c16341a384ca 0x39340d741c983a2 0x9ce72681c8835f))) (q (q (w 0x87213cc1590075 0x7f4309421d8206 0xb0c089816e84fb 0x53c03d803b03b6) (w 0x8f408c411382b2 0x1ec08182c303ee 0x40e1438249062e 0x9940ab81c90471)) (q (w 0x2b4208cc1d11c9a 0x5dc412416f84a2 0x6241fe820283b7 0x95c26085190236) (w 0x644038411b8b86 0x13a0c4c1bf036e 0x720c8c02b02ee 0x1ac6a2401d82fa))))) (q (q (q (q (w 0x80e0c8886483ef 0x74413981af0075 0x6be12988e28077 0x1fba11cc02d11c5) (w 0x1464086423d8056 0x54027425382fa 0x6643eb401584a6 0x5e429381bc84a7)) (q (w 0x41c16142738e1a 0xa060908864820f 0xb438681db0019 0x1dbc65580aa83b7) (w 0x2ae62689710d76 0x20dc44a88e10f92 0x6bc0ed88a912aa 0x7d20edc8650e1a))) (q (q (w 0x6fc34b820900e2 0x1dd409b83cd0262 0x63c1b982110d02 0x147423680eb01f6) (w 0x3ae117807302f2 0x1d444b8a7d01b9 0x237c50a80eb11fa 0x1ecc05d88250002)) (q (w 0x98c02d82c4831f 0x72c44e81bf9c9a 0xdcc3ba869703de 0x5e429380fb05e2) (w 0x225423680730442 0x1c343d981af001a 0x1c340d7818f106e 0x22a0edc1db1152)))) (q (q (q (w 0x72401d806300aa 0x199418e40639c9a 0xcd419b821b045a 0x743128a450d46) (w 0x18c0a0801d815a 0x9940c8802d129e 0x5f4236800f113a 0x7740eb82bb03e2)) (q (w 0x81c0f7406382ee 0x3ec3ba86970006 0x11b403182210a4e 0x123c1ac400382fa) (w 0x299413589a70eba 0x1bec4b68a17015e 0x62c649867f0d02 0x32c145892f017a))) (q (q (w 0x5f4128826500de 0x254415388e50f9a 0x2992031c9550176 0x22405e8a63091e) (w 0xbd40c582e90512 0x1aec0db8e1905e6 0x25c437d862312fe 0x22740d9869b0d42)) (q (w 0xa9c4a8822f00c6 0x1f3447289550176 0x1c340be800300ea 0x76c45487b3035e) (w 0x6d419a80708007 0xa2c496818b03c2 0x7d40f782070aea 0x4dc34b86870de6)))))) (q (q (q (q (q (w 0x1dd43b780bb0532 0x237c02783731bb6 0x11b4075852701f6 0x1cc0bc822104c2) (w 0x5a45f689e880e3 0x3743d1872f0d82 0x2ec46f8a1511fa 0x884038807512aa)) (q (w 0x1c34001886500e6 0x22a412887b3035e 0x224a001c82503b6 0x2ac044c8950176) (w 0x22e0bb81d703ba 0x2ae11085271bb5 0x6bc055808b0259 0xc097870d0f66))) (q (q (w 0x1aec54d40af9152 0x313405d897112a2 0x255205ec86512aa 0x2bc44b80bd031e) (w 0x4bc38681af1152 0x54c01d40af8006 0x77444e8265003a 0x80c0be81770162)) (q (w 0x4bc055846d10ca 0x7612887b300e2 0x18c18a8a030365 0x255405d8951045e) (w 0xee0d7870d10ca 0x3743d18c650e5d 0x2ec46f8a1511fa 0xec03989550442)))) (q (q (q (w 0x6bc386801d00ea 0x22a4001812f0f66 0x2192001c825015e 0x5bc471401d8116) (w 0x6bc386801d0406 0x2dc200ec8a90006 0x161c1a286b9142e 0x337c2ee81e71b16)) (q (w 0x72c0df403b8a4e 0xec3ba869703de 0x42c44a88e10f92 0x149c1b9817900b6) (w 0x6ec442405b8442 0x23fc05d80dd1126 0x22742e182f1023a 0x1c34039817900b6))) (q (q (w 0x744548003035e 0xbec0c481f480b7 0x1dd41e686970d0e 0x149c01d832706e6) (w 0x1cc027822102f2 0x16c3ed87850fba 0x7445481af0e1a 0x24b405d892a8077)) (q (w 0xec4c5800280b7 0x209400687df003a 0x7608282c68007 0x238a001c1810005) (w 0xe001803b9c8e 0x7ec02a81550091 0x29c4442404983da 0x594442405591c6))))) (q (q (q (q (w 0x7540d2820511c6 0x1bc08c839c80c7 0x9444718265003a 0x744726856f00c6) (w 0x7c0de809d033e 0x1dd435287690d4e 0x29b43b78729047e 0x1ecc07887710dda)) (q (w 0x7628c807310ca 0x18e17a81a502c5 0x7543d480d10f09 0x6f404e811b00c6) (w 0x1b043b486a7003e 0x1ca411f87750d4a 0x1dc43768a6d0ede 0x7444e851901e2))) (q (q (w 0x763d9807310ca 0x2abc04e80090349 0x283c0c280510c66 0x2b40868a4b049e) (w 0x8fc536801d0282 0x199c37987290dda 0x1dd43b787710d4a 0x6b43d9846d01e2)) (q (w 0x2603988650a32 0xaf422184c103ed 0x146400188e30e1a 0x6bc0048df70e1a) (w 0x1f7c00188a90e1a 0x1540ea813c803b 0x1d9404d833880a3 0x134408f84b70732)))) (q (q (q (w 0x1304087834718d6 0x54411381c30f52 0x3f4028827f11c6 0x6f40b9818507ee) (w 0x8cc10f82150282 0x1a943b486a706e6 0x1dd43b9871f0cce 0x178c3b78729047e)) (q (w 0x12da028c51908ea 0x322409287e1079e 0x1fbc06283470b46 0x1c7c11f80510f0a) (w 0x1dbc3b986a50e52 0x178c10f82330eea 0x7423a814106e6 0x2403988650a32))) (q (q (w 0x1c340d780031152 0x7666887e68013 0x8e2028c4750bc5 0x22a4015800d0012) (w 0x18e09581568013 0x24038c04111c5 0x22e0e388e28013 0x23f44aa819d0fe1)) (q (w 0x75458e8779000a 0x1a84353897f0dda 0x147413f82430d36 0x1c340c188a90056) (w 0x11240a980f6800b 0x24c13287eb008a 0x376c522889711fa 0x14a04dc8e30572)))))))) (q (q (q (q (q (q (w 0x11243ba80f70d4a 0x225c44280f1008a 0x11615c834d0a3a 0x1bc132806306f1) (w 0x393404d812f008a 0x60c114851d0ade 0x238c15c834d0b46 0x4416a889680a7)) (q (w 0x60c029889d00ee 0x22a4015804711c6 0x219400287b30e1a 0x14e00181af0012) (w 0x48447e84490085 0x9941bc87eb01b6 0x26c097804500de 0x168c0c182290a3a))) (q (q (w 0x11c15c870d069a 0x238c454802b0f66 0xc0d78865000a 0x10e0048053032e) (w 0x17040fa80170b01 0x303c0a186970ea2 0x230439787290aaa 0x3bc54f815b11fa)) (q (w 0x8a428e82bd155a 0x89c3f040178306 0x5c3f887db0376 0x1447185a30086) (w 0x1c34432802b0306 0x22a40048003035e 0x6b44fa8c38800b 0x22a414d80050006)))) (q (q (q (w 0x72c00c4017800a 0x227419a8631037e 0xc5417880990292 0x1a5c06182f91c32) (w 0x1dd40438c010d82 0x1e14078801f04be 0xcc00b87f10fde 0x14740d780030f66)) (q (w 0x22a400482290e1a 0x238a00cc00504ce 0x168c07940338216 0x2c1a021c3831392) (w 0x5c11e83830536 0x1445480030032 0x7c0b68884802f 0x640b688968033))) (q (q (w 0x2fb40ce80430f66 0x238c15781af0e1a 0x9040028003002e 0x1603882391152) (w 0x60c0a080ad1489 0x1411c822910ca 0x5e004870d035e 0x23f4394876f00a1)) (q (w 0xaf46448a9f01de 0x1ecc47185a30572 0x22c11c851d002e 0x2400181af0e1a) (w 0xac3ef8865000a 0xfdc10688e2802f 0x42200cc0170006 0x1ecc05a80331a72))))) (q (q (q (q (w 0x2400182ad0032 0x6601d8017000a 0xae1fb8ddb00e9 0x238c2d182af1911) (w 0x1474114802b0f66 0xc38680190472 0x140d781410012 0x42200cc03b002e)) (q (w 0xae3d9803302ba 0x14743ab837311f9 0x1de2015c02b0452 0x8a43f888fd0526) (w 0x1474114802b06e6 0x1c3401d80190472 0x1400481af0006 0xe1b288a9002e))) (q (q (w 0x238a002c199106d 0x6644aa40098332 0x66154889c802f 0xae15982b7106d) (w 0xce41580911111 0x254201dc14f04f1 0x1daa021c9550176 0x31c36b892f04f6)) (q (w 0x1c3437889af0d46 0xf63f888fd007a 0xac3eb82b50fdd 0x11e15088e2808b) (w 0x3940ea847102bd 0x1d643a786a70d4a 0x14628c817d0e9a 0x45a029c2b5103d)))) (q (q (q (w 0x3222031c07d08b2 0xa037c1670542 0x18c01740718606 0x68c01d406381ae) (w 0x1d612988368077 0x2952029c04700a5 0x3403bc003000e 0xdb4091407d91c6)) (q (w 0x2e544b0857b0af2 0x14742ac84c11a3a 0x1cc411c85bd0e1a 0x1dbc39487691386) (w 0x21e00187710dda 0x61c44480a90fb5 0x4456c8081113a 0x4600388a90332))) (q (q (w 0x444158d6f00e9 0x195c60787750d4a 0x1c45488650306 0x8e400185bd0e1a) (w 0x2334043888a8023 0x345405b8b61004a 0x16f428e846d06fa 0x1d638682390006)) (q (w 0x20648a8a511819 0x1c3428e855900ea 0x1d611c80030b7a 0x33c44183030201) (w 0xaac4128c0100ea 0x1c454801104b6 0x1d6471800300fa 0xf8c03386f31581)))))) (q (q (q (q (w 0x1f9c00d846d0ae2 0x8e43c287dd0fca 0x21e3868003000e 0x293c185818d0261) (w 0x265438f868114b6 0x51c441831b066e 0x11b45b08bd304ea 0x1c340bc85bd0a3a)) (q (w 0x1c454825b0472 0x6c080408b8006 0x21c04588c90f62 0x9cc43282ab03d6) (w 0x1c3403a88410332 0xc03e80071152 0x207a03ac8e30472 0xa8415a8ad902ee))) (q (q (w 0x303c3ba82a30d4a 0x19a043c1830cae 0xe0c155829501c2 0x1d4043886504b6) (w 0x1c3400388a911c6 0x8e4001807d0b7a 0xc00388a900ae 0x19bc1ef820e80cf)) (q (w 0x134411581e30732 0x299c6058b690432 0x13046078aa7172a 0x1c454851d0ab2) (w 0x1da44e1873111c6 0x1dc4376876f0e52 0x16f411c870d0cae 0x73428140758006)))) (q (q (w 0x1345f88a9d05b6 0x16341f2895f01d2 0x217c09d80a3019a 0x270c2de80691a66) (w 0x1bec5b28475027e 0x1f9405c8914809b 0x300402f830b009a 0x441558825019e)) (q (w 0x189c3b4835d0a3a 0x1dbc37987750cce 0x19c32b87730e3e 0x6642de82390e1a) (w 0x1c454807d00ea 0x22a410788e30006 0x4600188e3000e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711589932),(1,1867902),(2,106114147622952),(3,1040449),(4,1581209),(5,14499438098204019703812),(6,2064508),(7,563000534916046884),(8,1026937276762267688),(9,172882219790040758009811963820598228099078),(10,4868087820414735426837498336354328),(11,138551418364028),(12,106115020169274),(13,2576175538829464432596203228962822),(14,9187437916593257627672),(15,4612194980717128228937),(20,1387138925356883993),(21,106115288473640),(22,2039920),(23,999917329072070758),(25,7822288766099209502760),(26,1585336894333091871),(29,3914970575483614987859871948537884),(30,188591534416788286738476123949551764907057556905861140),(31,136902151184424),(32,2072825),(33,16912449648),(34,106115287547928),(35,12953526455),(36,321259788886809154839838091806822352912412),(37,90673421170501635002310673),(39,10201464856),(40,7484659791704867546891311309463577),(41,1121502422502916136),(42,6715407569283694788662),(43,1581152),(45,14362214486),(46,7896161326729886113815),(49,35727323037673913099959579747958923292),(50,79327478062417243668854350739719159961110295118741510),(51,125357814816796),(52,5050797887247154353291345630240792),(53,211),(54,7932928714643804110992),(55,9187437925941858721894),(56,15301304375),(57,1482796),(58,125352715018285),(59,16980582628),(60,197),(61,106114751643692),(62,1867900),(63,4990002657661538499982767250669671),(64,4340960580146121480243807615983700),(65,61146779990770794793636717487437627398),(66,4605644272167958963723432663503527904781844484),(67,41376542019761315425686091593989660717),(68,12214730806),(70,4248464844035498660633355367128367056017489926),(71,7707843067461636319736769748140077),(72,106115154387097),(74,13423403111),(79,14765695124),(83,33249445000048515221987369),(89,623986464710450696023807156321),(92,4686035998007800078361),(93,2040049),(95,402929881575443242748294981825814988005399),(96,12101501001654193037329),(100,153933708468244),(105,9187307295158278209608),(108,1657386792527724591),(111,1387210946589925417),(114,15385147566807594008612),(115,46524440299866092525081645345975435268),(118,2072769),(122,135255903748198),(124,209460924948500),(127,983017480915911201266231091206),(129,5111692165034448655507140190240796),(131,8043627195683057156125),(136,4612194980714577829929),(137,7121289991996974661660),(138,1107986675685204070),(148,68625776815240504931966758450075852901),(150,426028),(153,1022576859608069559576024227865),(156,127250806195233414371901460),(165,3991987215282628168577179474079590180259610630),(166,841864816584931284013638131741),(172,106113677795356),(175,567642165837544081752308896625941587107846),(176,172882219790040753777870560340101805842438),(179,16712130662),(181,13577312605488040747049),(184,162730472669191),(186,38386973832974676332380189),(187,563012082606710825),(189,11363442076524398977029),(191,309519165702428380784952156185),(195,869297544702009446),(201,1657439569421647980),(202,314474553079777633935093571625),(204,16711688345),(205,84628386433217749590450201),(208,732949363068065809792615391240),(210,119989614136321549866778630),(211,136903761911904),(212,94019519832167),(213,118210990497894),(216,107605466447052119063502884),(222,563009333827641380),(224,84931724809885810799861782),(225,1121496924341739622),(226,1022612826073652896719289638997),(231,30527406325830817501331464),(233,136905170927718),(234,170436516552711),(235,917571),(238,917511),(239,99138706402945165959962692),(242,136903694680166),(244,75263565330339594996220006),(248,13422690376),(249,1657386792662171695),(252,1121514518205702313),(254,106114751733804),(255,532372554500314458727791198252),(261,487303126865523005687072758828536835391492),(263,16711688288),(265,3969686469751628235214570046566183951954739206),(267,130856313757798),(270,544750443698968717199843622940),(273,34155881083305462564462617),(283,75264709028467767009157222),(284,112),(285,4990024949650259334720143267717217),(290,7951650457211626985291922197413894),(291,911208497890863509114091372561),(292,106115556016156),(293,4686036006804967432230),(294,11363649242107861999621),(300,828762948898201702),(302,7859141737241802915868),(308,250081721547025668301748600840),(310,76169447840110603485487155),(311,37782916796572979628900377),(312,693304759607413890606117863444),(314,15790975939177983213604),(315,13577312604388260651025),(316,869290396399943708),(318,7121289989798489227308),(320,98964435935277),(331,106395802739669487302393873),(337,1121513418694000742),(356,619044375517414483156268286055),(357,1711437685778686053),(359,106115557187628),(361,1572991),(371,1783483732595408962),(372,1765436344710070278),(382,1769972933713297474),(383,1806001730732261442),(384,1751958535203815490),(391,262470491963644309505084358662),(393,1765480876608716806),(396,67),(400,7261711760223966431205936990134373),(402,199),(405,172884213875435734259517426033762584698886),(406,1480779325776184884436501228756996),(409,158471136067117589551607054342),(413,462835196582496216241012422513626070589446),(417,30529029805961730265759748),(425,179227241136199),(426,277330608654923735874344075280),(427,14362935495),(429,135253218680934),(431,10367579129515283652640),(436,136902151184436),(438,1720444884026663003),(442,49183728006410937177218260413953810455),(443,51510160866109863265588365457277108228),(446,14020088513050138386517),(493,12483289143),(495,2576128492272046993798200480104454),(513,107606942218116409841975316),(519,38388006895661207014055961),(555,9076793500193768792262),(560,63473212966840620113051787593081520194),(596,7),(787,3547417),(798,4259943249667425808316423586957961873439662086),(800,3726625148993387438105),(811,1711436586065731685),(824,1878068121400131634),(835,3547433),(836,3219755),(843,3547437),(846,37782510914142569163333649),(850,3547445),(851,3383607),(853,2941239),(866,15384998935372285378580),(869,3252551),(873,3449161),(875,3514697),(881,3481959),(886,3481969),(888,11363649243207575085076),(889,3449173),(902,1867876),(911,3514721),(916,3449189),(920,3383655),(923,1753174),(944,1121517267924459668),(955,3137845),(985,1736788),(1007,1245208),(1042,1376296),(1074,1474612),(1089,1490998),(1102,1523770),(1108,1572928),(1121,1638472),(1133,2695449),(1135,1966192),(1137,248),(1161,1121514519010910377),(1199,12987016787980898795549),(1207,208915598770235),(1212,3416405),(1215,3481957),(1222,3416445),(1228,1387164214124494889),(1237,3726656680787848871941),(1249,3383679),(1277,37783433354953238614933524),(1283,34155881083312061513179161),(1291,3416421),(1300,1387138925356941332),(1306,32154452271064085514196671098464081357266514739206),(1312,1481701871268823048),(1323,13577375657532561612880),(1331,196819494387719),(1333,208915733127276),(1363,4686036006804967432240),(1379,180325276262407),(1383,4612235519711582486576),(1405,1711437685778554909),(1422,1603406818917769252),(1423,9076640358562769789097),(1433,968375087236792479),(1438,4612122914324446879769),(1473,153933305774087),(1480,1261090910939324436),(1481,1603343596932341796),(1482,14093884496544566927454),(1496,106390158108042179981795401),(1499,1603340847750127651),(1514,12101424440460527869977),(1523,309521886228262389717431394345),(1525,1603340297994346537),(1528,2576145827663652890332513010057222),(1536,136903627710648),(1538,4612235519709703151657),(1541,4612235519711716933712),(1542,14093884496544365551703),(1548,38387896287285699708436560),(1551,68916889258322026468835528),(1552,1107988325019869334),(1574,1387164214258737193),(1579,9298280510620221227080),(1600,111225861386506744732852297),(1604,1121531561441304760),(1611,107599010140683813456879657),(1624,7139886082166854862425599756697687),(1631,75263565330344543872532632),(1640,136903627808952),(1643,4686036006804967432228),(1665,11363649242107258019859),(1674,38388006967746293205270566),(1701,1720444885033402462),(1715,1121502422638190758),(1742,1720444884831944751),(1792,37783433354953238615048212),(1807,279807698323495990643430916169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1a2423a83df0489 0x6c1bd81d9034e 0x62c0dc80210062 0x157419481d301ea) (w 0x6c426c83c70aa6 0x2fac0b581ef163a 0x894602804b176e 0x1d40b3801102f2)) (q (w 0x1a1c39486ed0e3e 0x1dc43b989c30d2e 0x195c3b487750ede 0x1474001807d0b7a) (w 0x238c033870d0472 0x21c1b482a28023 0x4403e85bd00ea 0x22a411c870d11c6))) (q (q (w 0x1f2008c003000e 0x6200dc70d0502 0xc00388a900e2 0xc8200cc01b104a) (w 0xc644285a904c2 0xdf43b487310032 0x44386851d11de 0x238c00388a90556)) (q (w 0x1f42de801b104a 0x1eca00cc2390006 0x8e403e8019003e 0x2e412e40198e1a) (w 0xaac3f088f10606 0x12e00388a90332 0x32042bc816706b5 0x244c1ab804b079e)))) (q (q (q (w 0x1bb441280110a3a 0xaac00c808f0ee2 0x6c47180071152 0x1c3403e82390006) (w 0xc018870c8097 0x320412c88828063 0x1cc4376804b0062 0x6404787690ee2)) (q (w 0x22a415580110a3a 0x6c41288e3000e 0x8e4001807d0e1a 0xc00388a9041e) (w 0x44461401991c6 0x8e4111870c8023 0x22a40cc80110fbe 0xc00c88e3000e))) (q (q (w 0xc00388a9041e 0x104006401191c6 0x23402a401991c6 0x7c1be8d15004a) (w 0x7f400185bd08da 0x146445480910022 0x29aa00dc70d0982 0x6c3d88033011a)) (q (w 0x22a400885bd0982 0xb428c8003000e 0x6e00c870d11c6 0xc1248cb101a5) (w 0x792018c01103fa 0x1bcc38f8031029a 0x7c1be876f0ee6 0x146400185bd08da))))) (q (q (q (q (w 0x4403988650e1a 0x238c016801b0f66 0x6400388a90056 0x1c45480050006) (w 0xdb418740058006 0x285c19d84028033 0x1dec00dc6a512f2 0xdba015c0a90f06)) (q (w 0x24ba018c0e911b6 0x4e00980339802 0x23943e682b50e1a 0x4400088650006) (w 0x3034019404b91fa 0xce00185c9056a 0x26ac36281730415 0x19c4371833507f2))) (q (q (w 0xcc3bd877f0056 0x1c3426085c904ae 0xc47287cd0ab2 0x9e2019c8fd0152) (w 0x2c7c610827d024e 0x225c2d48033113a 0x443282b50096 0x122019c0110492)) (q (w 0x142c1ae801104fe 0x1c3400185591c3e 0x5140184049879e 0xc1400c40318072) (w 0x1c3412b802b060e 0x56403640198006 0x227458f826504fa 0x12444b80310032)))) (q (q (q (w 0x2cc28d850d0b4e 0xd7419783cf1c3e 0xad40fe82490066 0x1f342ac870d1152) (w 0x1fc4054800311ca 0x66008800110ca 0x4ec0ba8a0718ad 0x1dc49087f10032)) (q (w 0x22a415a80050e1a 0x2194001802d000e 0x6600888e30002 0x59c0208115112d) (w 0x1f343868013056a 0x1043f8892111ca 0x1c45482b50032 0x44000800510ca))) (q (q (w 0x4e471802d0006 0x2a436c801b0da1 0x23f419783cf03be 0x24843f8826d0026) (w 0x6402087cd11ca 0x401682b510ca 0x4438681fd11c6 0x1400180071152)) (q (w 0x32451a4013904a 0x1a74362864f0e32 0x7cc109401988da 0x2e0c064824717e2) (w 0xc6c19a83e507ce 0x380431387290dda 0x1dd43b7877113f6 0x16f4034837d0152)))))) (q (q (q (q (q (w 0x6e38685190006 0x1304015c08d0cad 0x1c3428c85bd000e 0xb400180110f62) (w 0x92432682708063 0x17448a80b90266 0xce13f80110006 0xc5c14b812f01cd)) (q (w 0xc2c184864d0e2e 0x124c09980a50492 0x17448a80330172 0x7f447780311802) (w 0x219400d87e5056a 0x1400388a90026 0xb400180110002 0x302a018c27f11c6))) (q (q (w 0x146400185bd0ab2 0xcb2020c3cf0e1a 0x38c074830902e6 0x1a94313824d1452) (w 0x30642bc84af0eb2 0x95428c80030b7a 0x302024c3cf0e1a 0xe601c81451482)) (q (w 0xbf436483530626 0xcc20c80490aae 0x2324195847108c6 0xce3d8870d0006) (w 0x212024c5191815 0x69426987250266 0xd0c024855705ce 0x11c401980a5012e)))) (q (q (q (w 0xf3c020832b08c6 0xad40fe85bd0062 0x23243d8870d0a32 0x4c432801b0fca) (w 0x400280071152 0x238c01680030022 0x15640fc80808063 0x1c3428c80030b7a)) (q (w 0xad408a801b11de 0x1040e140338b52 0x6c01888890066 0x238c000802d10ca) (w 0x1c454801103fa 0x209400980050006 0x4e11d8422800b 0x9c31e401b88ae))) (q (q (w 0x1ca405389c30ea2 0x1ca013c5590e4a 0x15c16940318022 0x87403d40338006) (w 0x1a9409c40418492 0x14642ed87750ede 0x12600185bd0e1a 0x12e1fb80050065)) (q (w 0x27ea026c03110c9 0x16f43868525066a 0x227202ac0330006 0x11b42ec800f0206) (w 0x4432817d0066 0xadc386804b0022 0xfdc00388e31152 0x64c1b840578006))))) (q (q (q (q (w 0x10dc10b81ab0aa6 0x325c0b381c50fce 0x1da43b7874f0e52 0x1f841be80e50652) (w 0x13c00f851917ce 0x16f4003801500ae 0x2ec019846d0006 0x238c000886502fa)) (q (w 0x56386804b0022 0x224150826503fd 0xd5425d812f0626 0x124c248892b05fa) (w 0x1c643bd80191b3a 0x77402a8513059e 0x9bc44e86c503ae 0x5fc05486410d3a))) (q (q (w 0x21940be8015167a 0x238c05d88a90002 0x1c342de846d0096 0xc00380330022) (w 0x22a44718601001a 0x682000c003000e 0x19dc17480370462 0x5e00b87f0802b)) (q (w 0x6644a81990fb5 0x104c22f832917cd 0x7e21883ef0ec2 0x1f7a025c0010f65) (w 0x2edc1ba40098012 0x1aa4340872906ee 0x39404b80a50ede 0x5f428c80490bb6)))) (q (q (q (w 0xc2de83090e1a 0xc4c5c982fc80ab 0xc38686a112fe 0x394340817080af) (w 0x1c3428c817d00aa 0x15c35381d480ab 0xa0c05f40578d36 0x57c354868106ee)) (q (w 0x15423880030612 0x1c34681817b0066 0x8401281ce80bb 0x24c00f805d0046) (w 0x118c23880570de2 0x9dc0be85bd00aa 0xc386851900a2 0xb400488830066))) (q (q (w 0x7e026804b11c6 0xc38681950059 0x7c096888311c6 0x209a00fc00d0022) (w 0xc0318cd1056a 0x8600882490066 0x20b447882b51911 0x75419581330042)) (q (w 0x117c2ed87690d4e 0xcc00185bd013e 0x59c38685190012 0x102c01f85b88043) (w 0xfc18b402382ce 0x8c00882490082 0x4412481130042 0x219400188e307b6))))))) (q (q (q (q (q (q (w 0x44025801f00e6 0x4401540218472 0x1c3428c84c10b7a 0x1aac53340238006) (w 0x1c34260802303aa 0x219418880210472 0x220c008801f00e6 0xec13e401f801a)) (q (w 0x8644e829d0492 0x1c3428c81bd10c9 0x238c0088073005a 0x189c5c88c208047) (w 0x3641828759113a 0xe466888f08057 0x12bc1a9802b061e 0x16a42498497095a))) (q (q (w 0x11c1518003005a 0x1b2c4718033000a 0xd7c413402b85ce 0xc340c381350192) (w 0xb413f8311113a 0x3e44b7403991c6 0x16f40158d9d0072 0xb4386851910ca)) (q (w 0xa8c001801100e6 0x1ac4023800511c6 0xcc238846305fe 0x25c0d280228057) (w 0x4403988650056 0x118c23882e70e1a 0xf3c56740238066 0x16403087a9046a)))) (q (q (q (w 0xc2de83110022 0x1c3401685190066 0x1dec4c682ca8057 0xb438680230073) (w 0xaa011c8e30006 0x118c18080230d32 0x11c00282a308e2 0xcc004801f11c6)) (q (w 0x16f42568c0a8047 0x238c016870d0a32 0x82015c0030066 0xf3c4c6882712de) (w 0xac6a58c190ef6 0x35415180230aae 0x11c00185bd0012 0x14640088033000a))) (q (q (w 0x1c3400f88e3005a 0xac01c8b948043 0xb42ac870d0b7a 0x86010800311c6) (w 0x5141998ac70f51 0x4425d80d90b02 0x7f40e140238066 0xd401183cf104e)) (q (w 0x2400883110546 0x1dc4376876f0da6 0x16f42ed87730e3e 0xb428c80330006) (w 0xd40a540238e1a 0x156452b8a670af6 0x1bb438f80230982 0x1da43b887730e62))))) (q (q (q (q (w 0xb428c80210bb6 0x444718005008e 0x16f4386801f0622 0x16a002c0330006) (w 0xc2468493005e 0x8600087b30066 0x8e0be80ff1331 0x144c17384610eee)) (q (w 0x118c00185bd0e1a 0x2f52015c03308e2 0x1a8c0f883530dae 0x124c25680210d96) (w 0x144c01582e70046 0x11c4231870d0006 0x240de81dd0066 0x44039886502fa))) (q (q (w 0x140bb870d000a 0x1c34008807310ca 0x2c01a80148043 0x5c431e8bb70aba) (w 0x1a043a7877b0e52 0x1c7c04b80a50ede 0x9d402485db01ca 0x5f400782390a32)) (q (w 0xc44008807310ca 0x1c3400f827f0012 0x1401980030b7a 0x44401340098042) (w 0x219411c8519192e 0x9fc188801100e6 0x2400185bd003e 0x16006870d000a)))) (q (q (q (w 0x12004c5a9046d 0xc169831901da 0x1f845d8801c800b 0xcc0cc802d0546) (w 0x238c00182d3008a 0x1a9438f8c4d0052 0x11d457d87750ee6 0x1c3400180050066)) (q (w 0x66c099864c8017 0x20e415a8cd1125e 0xc16980050066 0x238c0cc80770fe2) (w 0x2194001800b05a6 0x7a4497400d8062 0xf4378869b0266 0x1c3402187f10142))) (q (q (w 0xb4c0cc80050066 0x3447186010006 0xc443282d30016 0x2e4445400b8006) (w 0x14c3008cd1112e 0xb4c00c80050066 0x225a006c8950006 0x340be840f0c02)) (q (w 0x1c340058019112a 0xc16980050066 0x702005c03110ca 0x14249819b018e) (w 0x1cda006c0030066 0xc94006806b197e 0xb4c0cc802d0fbe 0xc443288e30006)))))) (q (q (q (q (w 0x43d988830016 0x238c00488248017 0x307a004c00305a6 0xfbc00d8013071a) (w 0x322404a80b30862 0x3601680330006 0x1bb438f80350105 0x1dc43b980250402)) (q (w 0x2bec553824b0a32 0x156403b800d08ea 0x11c01685a90012 0x14019870d11c6) (w 0x4400182d3000e 0x257c5c98064800f 0x25fc01b8305060e 0x1a8c35082690e3e))) (q (q (w 0x4ec0be80df113a 0x1cc43280050142 0x1c3400180330022 0x23f2004c00b000e) (w 0x103c3e6804302c2 0x1c0be80050066 0xc005807310ca 0x582006c70d0022)) (q (w 0x1f7c46188df0952 0x238c05d819900de 0x219400280330e1a 0x4400182d300e6) (w 0xa007c00b000e 0x5f40028033081e 0x175c08340138e1a 0x359c1648b330352)))) (q (q (q (w 0x1400882cf04ca 0x16a400182d30542 0x1724094869a800b 0x1c34002889d01be) (w 0xc16982a1035a 0x1fa002c0130086 0x10c0028009059e 0x1cc43280130f9a)) (q (w 0x3c00381ad0022 0xb4c2d482a10332 0x1600588e30006 0x1c340278cd7002d) (w 0x12004c00305a6 0x5f4004800d087e 0x2c0398865000e 0x664007870d0022))) (q (w 0x1dc00182d311c6 0xc6400087b311c6 0x7909c2 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h44 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3966,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1135 7),(R (R Z2140 u44 44) u58 58),(R u128 Z3303 128)⟩,⟨⟨(R u7 Z343 7),Z4036,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u31 Z1353 31),Z2362,Z3509⟩,⟨⟨(R Z625 u5 5),Z4114,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u31 Z1563 31),(R u37 Z2716 37),Z3721⟩,⟨Z881,(R u37 Z1875 37),(R (R Z2885 u52 52) u64 64),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3984,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1193,(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨⟨Z452,Z4058,Z452,Z452⟩,Z1427,Z2408,Z3568⟩,⟨⟨(R u7 Z720 7),Z4138,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2768,Z3763⟩,⟨Z943,(R u37 Z1910 37),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3910⟩⟩,⟨⟨⟨Z184,Z4002,Z184,Z184⟩,Z1219,Z2264,Z3390⟩,⟨⟨Z497,Z4079,Z497,Z497⟩,(R Z1472 u30 30),(R u57 Z2490 57),Z3619⟩,⟨⟨Z774,Z4154,Z774,Z774⟩,Z1752,Z2794,Z3806⟩,⟨(R Z1017 u82 82),(R u101 (R u71 Z1997 71) 101),(R u57 Z3111 57),Z3929⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4019,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u121 Z1265 121),Z2330,Z3452⟩,⟨⟨(R Z568 u44 44),(R Z4097 u60 60),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1539,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3666⟩,⟨(R u1 Z814 1),Z1822,Z2824,Z3854⟩,⟨Z1076,Z2064,(R (R Z3183 u30 30) u58 58),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3971,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u31 (R u7 Z1146 7) 31),Z2145,(R u128 Z3311 128)⟩,⟨⟨(R u71 Z367 71),Z4041,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1388 u95 95),Z2376,Z3519⟩,⟨⟨Z652,Z4120,Z652,Z652⟩,(R u31 Z1571 31),(R u101 Z2742 101),Z3739⟩,⟨Z888,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3988,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1197,Z2220,Z3351⟩,⟨⟨Z456,Z4066,Z456,Z456⟩,Z1431,Z2432,Z3574⟩,⟨⟨(R u71 Z742 71),Z4142,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1712,Z2772,Z3778⟩,⟨(R Z966 u81 81),(R u37 Z1914 37),(R u121 Z3029 121),Z3915⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4006,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1225,Z2269,Z3425⟩,⟨⟨Z519,Z4085,Z519,Z519⟩,(R Z1497 u95 95),(R u57 Z2503 57),Z3644⟩,⟨⟨Z778,Z4158,Z778,Z778⟩,(R Z1763 u66 66),Z2798,Z3823⟩,⟨(R (R Z1022 u82 82) u116 116),Z2022,(R u57 Z3118 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4023,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1309 u28 28) u30 30),Z2339,Z3469⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4101,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1546,(R (R Z2615 u52 52) u59 59),Z3690⟩,⟨Z833,(R Z1840 u44 44),Z2843,Z3873⟩,⟨Z1089,(R u57 Z2076 57),Z3211,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3975,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1171 71),(R Z2166 u122 122),Z3318⟩,⟨⟨Z410,Z4045,Z410,Z410⟩,(R Z1392 u95 95),Z2385,Z3528⟩,⟨⟨(R Z678 u30 30),Z4128,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1606,Z2757,Z3754⟩,⟨Z922,(R u101 Z1898 101),(R u57 Z2928 57),Z3901⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,Z1201,Z2252,Z3373⟩,⟨⟨Z478,Z4071,Z478,Z478⟩,Z1436,Z2444,Z3610⟩,⟨⟨Z761,Z4146,Z761,Z761⟩,Z1727,Z2778,Z3784⟩,⟨Z973,(R u101 Z1936 101),(R u121 Z3039 121),Z3921⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4011,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1233,(R u37 Z2294 37),Z3434⟩,⟨⟨(R Z540 u73 73),Z4089,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1531,(R (R Z2562 u52 52) u58 58),Z3653⟩,⟨⟨Z790,Z4163,Z790,Z790⟩,Z1788,Z2805,Z3828⟩,⟨Z1041,Z2029,(R u121 Z3138 121),Z3937⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4028,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1313 u30 30) u58 58),Z2343,Z3485⟩,⟨⟨Z594,Z4106,Z594,Z594⟩,(R u31 Z1554 31),(R (R Z2641 u113 113) u116 116),Z3708⟩,⟨Z869,(R Z1865 u116 116),Z2862,Z3877⟩,⟨(R Z1100 u30 30),(R u121 Z2096 121),(R u128 Z3291 128),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3979,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1186,Z2170,Z3324⟩,⟨⟨Z444,Z4049,Z444,Z444⟩,Z1423,Z2394,Z3545⟩,⟨⟨Z702,Z4134,Z702,Z702⟩,Z1659,Z2764,Z3759⟩,⟨Z935,(R u37 Z1906 37),(R u121 Z2938 121),Z3905⟩⟩,⟨⟨⟨Z159,Z3997,Z159,Z159⟩,Z1210,Z2258,Z3384⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4075,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1440,(R (R Z2460 u44 44) u64 64),Z3615⟩,⟨⟨Z770,(R Z4150 u60 60),Z770,Z770⟩,Z1734,Z2790,Z3791⟩,⟨(R Z993 u52 52),(R u37 (R u7 Z1971 7) 37),(R (R Z3102 u116 116) u122 122),Z3925⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4015,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u57 Z1244 57),(R u101 Z2317 101),Z3443⟩,⟨⟨Z548,Z4093,Z548,Z548⟩,Z1535,(R (R Z2567 u52 52) u58 58),Z3660⟩,⟨⟨Z798,Z4167,Z798,Z798⟩,Z1814,Z2811,Z3832⟩,⟨(R Z1049 u5 5),Z2034,Z3158,Z3942⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4032,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1338 u82 82) u122 122),Z2348,Z3501⟩,⟨⟨Z599,Z4110,Z599,Z599⟩,(R u31 Z1558 31),(R Z2646 u113 113),Z3715⟩,⟨Z877,(R Z1869 u116 116),(R (R Z2880 u52 52) u64 64),Z3881⟩,⟨Z1117,Z2122,(R u128 Z3298 128),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3967,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u31 (R u7 Z1137 7) 31),(R (R Z2141 u44 44) u58 58),(R u128 Z3307 128)⟩,⟨⟨(R u7 Z344 7),Z4037,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u31 Z1358 31),Z2368,Z3510⟩,⟨⟨Z628,Z4115,Z628,Z628⟩,(R u31 Z1566 31),Z2722,Z3722⟩,⟨Z882,(R u37 Z1879 37),(R u128 Z2887 128),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1194,Z2217,Z3335⟩,⟨⟨Z453,(R Z4062 u60 60),Z453,Z453⟩,Z1428,Z2414,Z3569⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4139,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,(R u101 (R u65 Z1692 65) 101),Z2769,Z3764⟩,⟨Z948,(R u37 Z1911 37),(R u121 Z3026 121),Z3912⟩⟩,⟨⟨⟨Z185,Z4003,Z185,Z185⟩,Z1221,Z2265,Z3395⟩,⟨⟨Z499,Z4080,Z499,Z499⟩,(R Z1494 u95 95),(R u57 Z2493 57),Z3620⟩,⟨⟨Z775,(R Z4155 u60 60),Z775,Z775⟩,Z1755,Z2795,Z3811⟩,⟨(R (R Z1018 u82 82) u116 116),(R u101 (R u71 Z1999 71) 101),(R u57 Z3112 57),Z3930⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4020,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1268 121),Z2332,Z3454⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4098 u60 60),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1540,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3668⟩,⟨(R u1 Z817 1),Z1825,Z2829,Z3861⟩,⟨Z1077,(R u57 Z2067 57),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3972,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u31 (R u7 Z1149 7) 31),Z2156,(R u128 Z3314 128)⟩,⟨⟨Z386,Z4042,Z386,Z386⟩,(R Z1389 u95 95),Z2379,Z3521⟩,⟨⟨Z670,Z4122,Z670,Z670⟩,(R u31 Z1572 31),Z2753,Z3746⟩,⟨Z917,(R u101 Z1890 101),(R u57 Z2925 57),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3990,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1198,Z2221,Z3353⟩,⟨⟨Z457,Z4067,Z457,Z457⟩,Z1433,Z2435,Z3577⟩,⟨⟨(R u71 Z746 71),Z4143,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1723,Z2773,Z3780⟩,⟨(R Z969 u81 81),(R u37 Z1915 37),(R u121 Z3036 121),Z3916⟩⟩,⟨⟨⟨Z261,Z4008,Z261,Z261⟩,Z1226,Z2270,Z3427⟩,⟨⟨Z525,Z4086,Z525,Z525⟩,(R Z1499 u95 95),(R u57 Z2506 57),Z3645⟩,⟨⟨Z779,Z4160,Z779,Z779⟩,Z1765,Z2799,Z3824⟩,⟨Z1023,Z2023,(R u57 Z3124 57),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4025,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2340,Z3472⟩,⟨⟨Z576,Z4102,Z576,Z576⟩,Z1548,(R (R Z2616 u52 52) u59 59),Z3696⟩,⟨Z865,(R (R Z1842 u44 44) u52 52),Z2855,Z3874⟩,⟨Z1092,(R u57 Z2080 57),(R u31 Z3231 31),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3976,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1174 71),(R Z2167 u122 122),Z3319⟩,⟨⟨Z440,Z4046,Z440,Z440⟩,(R Z1393 u95 95),Z2388,Z3530⟩,⟨⟨Z680,Z4130,Z680,Z680⟩,(R u31 Z1614 31),Z2758,Z3756⟩,⟨Z924,(R u101 Z1899 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3902⟩⟩,⟨⟨⟨Z155,Z3994,Z155,Z155⟩,Z1202,Z2253,Z3375⟩,⟨⟨Z479,Z4072,Z479,Z479⟩,Z1437,(R (R Z2456 u44 44) u64 64),Z3612⟩,⟨⟨Z764,Z4147,Z764,Z764⟩,Z1728,Z2784,Z3786⟩,⟨Z982,(R u101 Z1937 101),(R u121 Z3040 121),Z3922⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4012,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1235,Z2299,Z3436⟩,⟨⟨(R Z541 u73 73),Z4090,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1532,(R (R Z2563 u52 52) u58 58),Z3654⟩,⟨⟨Z795,Z4164,Z795,Z795⟩,Z1791,Z2806,Z3829⟩,⟨(R Z1044 u5 5),Z2030,(R u121 Z3144 121),Z3938⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4029,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2344,Z3488⟩,⟨⟨Z596,Z4107,Z596,Z596⟩,(R u31 Z1555 31),(R (R Z2642 u113 113) u116 116),Z3710⟩,⟨Z873,Z1866,Z2863,Z3878⟩,⟨(R Z1101 u30 30),(R u121 Z2102 121),(R u128 Z3295 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3980,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1187,(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨⟨Z446,Z4050,Z446,Z446⟩,Z1424,Z2401,Z3563⟩,⟨⟨(R u7 Z710 7),Z4135,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2765,Z3760⟩,⟨Z938,(R u37 Z1907 37),(R u121 Z2940 121),Z3906⟩⟩,⟨⟨⟨Z160,Z3998,Z160,Z160⟩,Z1212,Z2259,Z3385⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z4076 u60 60),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1441,(R (R Z2461 u44 44) u64 64),Z3616⟩,⟨⟨Z771,Z4151,Z771,Z771⟩,Z1735,Z2791,Z3792⟩,⟨(R (R Z994 u28 28) u52 52),(R u37 (R u7 Z1973 7) 37),Z3105,Z3926⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4016,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 Z1245 57),(R u101 Z2320 101),Z3446⟩,⟨⟨Z551,Z4094,Z551,Z551⟩,Z1536,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3661⟩,⟨Z803,Z1817,Z2813,Z3833⟩,⟨Z1051,Z2055,(R (R Z3179 u58 58) u64 64),Z3943⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4033,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1339 u82 82) u122 122),Z2349,Z3505⟩,⟨⟨Z605,(R Z4111 u60 60),Z605,Z605⟩,(R u31 Z1559 31),Z2700,Z3716⟩,⟨Z878,(R Z1870 u116 116),(R (R Z2881 u52 52) u64 64),Z3882⟩,⟨(R Z1123 u82 82),Z2124,(R u128 Z3300 128),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3968,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1139 7),(R Z2142 u58 58),(R u128 Z3308 128)⟩,⟨⟨Z360,Z4038,Z360,Z360⟩,(R (R Z1365 u28 28) u59 59),Z2374,Z3512⟩,⟨⟨Z635,Z4116,Z635,Z635⟩,(R u31 Z1568 31),(R u101 Z2729 101),Z3724⟩,⟨Z884,(R u37 Z1880 37),(R Z2908 u116 116),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1195,Z2218,Z3337⟩,⟨⟨Z454,Z4063,Z454,Z454⟩,Z1429,Z2420,Z3570⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4140,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,(R u101 (R u65 Z1698 65) 101),Z2770,Z3775⟩,⟨Z952,(R u37 Z1912 37),(R u121 Z3027 121),Z3913⟩⟩,⟨⟨⟨Z187,Z4004,Z187,Z187⟩,Z1222,Z2266,Z3401⟩,⟨⟨Z500,Z4083,Z500,Z500⟩,(R Z1495 u95 95),(R u57 Z2497 57),Z3632⟩,⟨⟨Z776,Z4156,Z776,Z776⟩,(R Z1760 u66 66),Z2796,Z3816⟩,⟨(R (R Z1019 u82 82) u116 116),(R u101 (R u71 Z2000 71) 101),(R u57 Z3116 57),Z3931⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4021,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1274 121),Z2333,Z3456⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4099,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1543,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3670⟩,⟨(R u1 Z821 1),Z1831,Z2830,Z3866⟩,⟨Z1080,(R u57 Z2070 57),(R u128 Z3200 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3973,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R u71 Z1161 71),Z2158,(R u128 Z3316 128)⟩,⟨⟨(R u1 Z395 1),Z4043,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1390 u95 95),Z2382,Z3524⟩,⟨⟨(R Z673 u30 30),Z4124,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u31 Z1574 31),Z2754,Z3750⟩,⟨Z919,(R u101 Z1891 101),(R u57 Z2926 57),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3991,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1199,Z2250,Z3359⟩,⟨⟨Z459,Z4068,Z459,Z459⟩,Z1434,Z2437,Z3579⟩,⟨⟨(R u71 Z749 71),(R Z4144 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1724,Z2776,Z3782⟩,⟨Z970,(R u101 Z1932 101),(R u121 Z3037 121),Z3919⟩⟩,⟨⟨⟨Z264,Z4009,Z264,Z264⟩,Z1227,(R u37 Z2278 37),Z3432⟩,⟨⟨Z529,Z4087,Z529,Z529⟩,Z1527,Z2541,Z3651⟩,⟨⟨Z780,Z4161,Z780,Z780⟩,Z1773,Z2801,Z3826⟩,⟨Z1027,Z2025,(R u121 Z3132 121),Z3935⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4026,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2341,Z3477⟩,⟨⟨Z581,Z4103,Z581,Z581⟩,Z1550,(R (R Z2618 u52 52) u59 59),Z3701⟩,⟨Z866,(R (R Z1843 u44 44) u52 52),Z2856,Z3875⟩,⟨(R Z1097 u30 30),Z2086,(R (R Z3232 u59 59) u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3977 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,(R Z2168 u122 122),Z3321⟩,⟨⟨Z441,(R Z4047 u60 60),Z441,Z441⟩,Z1421,Z2389,Z3531⟩,⟨⟨Z697,Z4132,Z697,Z697⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2760,Z3757⟩,⟨Z926,(R u101 Z1901 101),(R u121 Z2935 121),Z3903⟩⟩,⟨⟨⟨Z156,Z3995,Z156,Z156⟩,Z1203,Z2255,Z3380⟩,⟨⟨Z482,Z4073,Z482,Z482⟩,Z1438,(R (R Z2458 u44 44) u64 64),Z3613⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,Z1729,Z2786,Z3787⟩,⟨(R Z991 u28 28),(R u101 Z1939 101),(R u121 Z3041 121),Z3923⟩⟩,⟨⟨⟨Z287,Z4013,Z287,Z287⟩,(R u57 Z1239 57),(R u101 Z2304 101),Z3437⟩,⟨⟨Z546,Z4091,Z546,Z546⟩,Z1533,(R (R Z2565 u52 52) u58 58),Z3656⟩,⟨⟨Z796,(R Z4165 u60 60),Z796,Z796⟩,Z1799,Z2807,Z3830⟩,⟨(R Z1046 u5 5),Z2031,(R u121 Z3149 121),Z3939⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4030,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1336 u82 82) u122 122),Z2345,Z3491⟩,⟨⟨Z597,Z4108,Z597,Z597⟩,(R u31 Z1556 31),(R (R Z2643 u113 113) u116 116),Z3712⟩,⟨Z875,(R Z1867 u116 116),Z2869,Z3879⟩,⟨(R Z1102 u30 30),(R Z2112 u73 73),(R u128 Z3296 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3981,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1189,(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨⟨Z450,Z4052,Z450,Z450⟩,Z1425,Z2406,Z3564⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4136,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,(R u37 (R u1 Z1672 1) 37),Z2766,Z3761⟩,⟨Z940,(R u37 Z1908 37),(R u121 Z2941 121),Z3908⟩⟩,⟨⟨⟨Z161,Z3999,Z161,Z161⟩,Z1213,Z2261,Z3386⟩,⟨⟨Z493,Z4077,Z493,Z493⟩,Z1443,(R u128 Z2464 128),Z3617⟩,⟨⟨Z772,Z4152,Z772,Z772⟩,Z1737,Z2792,Z3801⟩,⟨(R (R Z995 u28 28) u52 52),(R u37 (R u7 Z1974 7) 37),(R u57 Z3106 57),Z3927⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4017,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 Z1250 57),Z2325,Z3449⟩,⟨⟨Z557,Z4095,Z557,Z557⟩,Z1537,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3663⟩,⟨Z808,Z1818,Z2815,Z3835⟩,⟨Z1058,Z2056,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3946⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4034,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1340 u82 82) u122 122),Z2351,Z3506⟩,⟨⟨Z609,Z4112,Z609,Z609⟩,(R u31 Z1560 31),(R u37 Z2703 37),Z3718⟩,⟨Z879,(R u37 Z1873 37),(R Z2883 u64 64),Z3883⟩,⟨(R Z1124 u82 82),Z2126,(R u128 Z3301 128),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3969,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u31 (R u7 Z1143 7) 31),(R (R Z2143 u44 44) u58 58),(R u128 Z3309 128)⟩,⟨⟨(R u71 Z366 71),Z4039,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1375,Z2375,Z3515⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4118,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u31 Z1569 31),(R u101 Z2736 101),Z3733⟩,⟨Z887,(R u37 Z1883 37),(R u57 Z2923 57),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3987,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1196,Z2219,Z3339⟩,⟨⟨Z455,Z4065,Z455,Z455⟩,Z1430,Z2430,Z3572⟩,⟨⟨(R u71 Z736 71),Z4141,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2771,Z3776⟩,⟨(R Z964 u81 81),(R u37 Z1913 37),(R u121 Z3028 121),Z3914⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4005,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1224,Z2268,Z3424⟩,⟨⟨Z503,Z4084,Z503,Z503⟩,(R Z1496 u95 95),(R u57 Z2499 57),Z3635⟩,⟨⟨Z777,Z4157,Z777,Z777⟩,(R Z1761 u66 66),Z2797,Z3820⟩,⟨(R (R Z1020 u82 82) u116 116),Z2011,(R u57 Z3117 57),Z3932⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4022,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1288,Z2335,Z3458⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4100,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1544,Z2594,Z3689⟩,⟨(R u1 Z827 1),(R (R Z1839 u44 44) u52 52),Z2833,Z3868⟩,⟨Z1088,(R u57 Z2074 57),(R Z3209 u122 122),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3974,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1167 71),(R Z2164 u122 122),Z3317⟩,⟨⟨(R u1 Z398 1),Z4044,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1391,Z2383,Z3527⟩,⟨⟨(R Z675 u30 30),(R Z4126 u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u31 Z1579 31),Z2755,Z3752⟩,⟨Z921,(R u101 Z1892 101),(R u57 Z2927 57),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3992,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1200,Z2251,Z3372⟩,⟨⟨Z460,Z4070,Z460,Z460⟩,Z1435,Z2439,Z3589⟩,⟨⟨Z758,Z4145,Z758,Z758⟩,Z1726,Z2777,Z3783⟩,⟨Z971,(R u101 Z1934 101),(R u121 Z3038 121),Z3920⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4010,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1232,(R u37 Z2281 37),Z3433⟩,⟨⟨Z538,Z4088,Z538,Z538⟩,Z1528,Z2560,Z3652⟩,⟨⟨Z787,(R Z4162 u60 60),Z787,Z787⟩,Z1787,Z2803,Z3827⟩,⟨Z1030,Z2028,(R u121 Z3136 121),Z3936⟩⟩,⟨⟨⟨Z334,Z4027,Z334,Z334⟩,(R (R Z1312 u28 28) u58 58),Z2342,Z3481⟩,⟨⟨Z593,Z4105,Z593,Z593⟩,Z1552,(R (R Z2619 u52 52) u59 59),Z3707⟩,⟨Z868,(R (R Z1844 u44 44) u52 52),Z2859,Z3876⟩,⟨(R Z1098 u30 30),(R u121 Z2093 121),(R Z3263 u95 95),(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3978,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1184,(R Z2169 u122 122),Z3322⟩,⟨⟨Z443,Z4048,Z443,Z443⟩,Z1422,Z2392,Z3534⟩,⟨⟨Z701,Z4133,Z701,Z701⟩,(R Z1653 u95 95),Z2762,Z3758⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121),Z3904⟩⟩,⟨⟨⟨Z158,(R Z3996 u60 60),Z158,Z158⟩,Z1205,Z2257,Z3382⟩,⟨⟨Z485,Z4074,Z485,Z485⟩,Z1439,(R Z2459 u64 64),Z3614⟩,⟨⟨Z768,Z4149,Z768,Z768⟩,Z1732,Z2788,Z3789⟩,⟨(R (R Z992 u28 28) u52 52),(R u37 (R u7 Z1962 7) 37),(R u128 Z3097 128),Z3924⟩⟩,⟨⟨⟨Z293,(R Z4014 u60 60),Z293,Z293⟩,(R u57 Z1242 57),(R u101 Z2307 101),Z3439⟩,⟨⟨Z547,Z4092,Z547,Z547⟩,Z1534,(R Z2566 u58 58),Z3658⟩,⟨⟨Z797,(R Z4166 u60 60),Z797,Z797⟩,Z1813,Z2808,Z3831⟩,⟨(R Z1047 u5 5),Z2033,(R u121 Z3150 121),Z3940⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4031 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1337 u122 122),Z2346,Z3500⟩,⟨⟨Z598,Z4109,Z598,Z598⟩,(R u31 Z1557 31),(R (R Z2644 u113 113) u116 116),Z3713⟩,⟨Z876,(R Z1868 u116 116),Z2875,Z3880⟩,⟨Z1105,Z2117,(R u128 Z3297 128),Z3961⟩⟩⟩,⟨⟨⟨⟨Z88,Z3982,Z88,Z88⟩,Z1191,(R (R Z2194 u44 44) u59 59),Z3331⟩,⟨⟨Z451,Z4055,Z451,Z451⟩,Z1426,Z2407,Z3566⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4137 u60 60),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,(R u37 (R u1 Z1677 1) 37),Z2767,Z3762⟩,⟨Z942,(R u37 Z1909 37),(R u121 Z2944 121),Z3909⟩⟩,⟨⟨⟨Z164,Z4000,Z164,Z164⟩,Z1215,Z2263,Z3388⟩,⟨⟨Z496,Z4078,Z496,Z496⟩,Z1447,Z2483,Z3618⟩,⟨⟨Z773,Z4153,Z773,Z773⟩,Z1749,Z2793,Z3803⟩,⟨(R (R Z996 u28 28) u52 52),(R u101 (R u71 Z1988 71) 101),(R u57 Z3110 57),Z3928⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4018,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u57 Z1251 57),Z2329,Z3451⟩,⟨⟨(R Z567 u28 28),Z4096,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1538,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3665⟩,⟨Z809,Z1819,Z2817,Z3837⟩,⟨(R (R Z1072 u69 69) u81 81),Z2061,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3947⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4035,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1341,Z2354,Z3508⟩,⟨⟨(R Z621 u5 5),Z4113,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u31 Z1562 31),(R u37 Z2710 37),Z3719⟩,⟨Z880,(R u37 Z1874 37),(R (R Z2884 u52 52) u64 64),Z3884⟩,⟨(R Z1128 u82 82),(R (R Z2138 u44 44) u58 58),(R u128 Z3302 128),Z3965⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
