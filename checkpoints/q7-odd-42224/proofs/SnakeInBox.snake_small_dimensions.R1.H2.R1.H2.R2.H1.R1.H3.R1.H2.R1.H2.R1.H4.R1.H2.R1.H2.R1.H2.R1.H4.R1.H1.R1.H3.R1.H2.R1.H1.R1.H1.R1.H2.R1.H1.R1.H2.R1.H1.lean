import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2296096 : Store4 := (node (node (node (node (node (lf 155653) (lf 1387137825643986964) (lf 15906480301) (lf 155653)) (node (lf 46732801122323) (lf 35738356244511) (lf 3293443) (lf 46732801122323)) (node (lf 6936696433977169445004) (lf 100344827939109294114897932) (lf 3391803) (lf 6936696433977169445004)) (node (lf 101166882300040) (lf 53332555702301) (lf 3539325) (lf 101166882300040))) (node (node (lf 40133852209157) (lf 12752191671) (lf 1666398940255895602) (lf 40133852209157)) (node (lf 98966516727957) (lf 106115691372719) (lf 3326223) (lf 98966516727957)) (node (lf 10671579287) (lf 6107619411) (lf 3195211) (lf 10671579287)) (node (lf 11068532859376786243596) (lf 69825498701915) (lf 98967321215016) (lf 11068532859376786243596))) (node (node (lf 95118293082253) (lf 34638576050203) (lf 68727732019293) (lf 95118293082253)) (node (lf 2214797335) (lf 1441187619047604256) (lf 3473693) (lf 2214797335)) (node (lf 88521357631641) (lf 14899929238) (lf 3277149) (lf 88521357631641)) (node (lf 35737416622125) (lf 7315726373) (lf 138550545711156) (lf 35737416622125))) (node (node (lf 5436219409) (lf 139100906021045) (lf 2089213) (lf 5436219409)) (node (lf 10404368998033204142098) (lf 1630279) (lf 3457325) (lf 10404368998033204142098)) (node (lf 29140078338053) (lf 6241869907) (lf 3178861) (lf 29140078338053)) (node (lf 12953460909) (lf 7047028777) (lf 2080894) (lf 12953460909)))) (node (node (node (lf 2483101701) (lf 103366442524820) (lf 8523735087) (lf 2483101701)) (node (lf 29138736029701) (lf 69823350956087) (lf 3416479) (lf 29138736029701)) (node (lf 2214846491) (lf 15906611405) (lf 3350935) (lf 2214846491)) (node (lf 1044936280432255112) (lf 68725718556701) (lf 3441023) (lf 1044936280432255112))) (node (node (lf 92919001391241) (lf 106115288719541) (lf 974935) (lf 92919001391241)) (node (lf 47832447000599) (lf 105015911309471) (lf 3227927) (lf 47832447000599)) (node (lf 35736342749213) (lf 5704818709) (lf 3342667) (lf 35736342749213)) (node (lf 1062952877965025420) (lf 69825364418591) (lf 123156577386536) (lf 1062952877965025420))) (node (node (lf 385041) (lf 11585104751532957843482) (lf 1711436586065690716) (lf 385041)) (node (lf 101715094462613) (lf 12953575601) (lf 3178785) (lf 101715094462613)) (node (lf 88521223381137) (lf 5839167513) (lf 3318163) (lf 88521223381137)) (node (lf 35737416605713) (lf 195720049623076) (lf 109964048269376) (lf 35737416605713))) (node (node (lf 7674638256168252833928) (lf 106115557138605) (lf 2072769) (lf 7674638256168252833928)) (node (lf 102265185861787) (lf 1753287) (lf 3375413) (lf 102265185861787)) (node (lf 3154452519) (lf 14967087323) (lf 3391859) (lf 3154452519)) (node (lf 11879653521) (lf 7315742763) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 4630618117) (lf 30239992635415) (lf 1908913) (lf 4630618117)) (node (lf 46731190509573) (lf 69823216705591) (lf 3547567) (lf 46731190509573)) (node (lf 2080595991) (lf 53331750363153) (lf 3473729) (lf 2080595991)) (node (lf 1342130966160048171) (lf 139103053766869) (lf 94568200896536) (lf 1342130966160048171))) (node (node (lf 92369178460297) (lf 106115288719513) (lf 8389615723) (lf 92369178460297)) (node (lf 10256777031044749778962) (lf 140200551833775) (lf 3490073) (lf 10256777031044749778962)) (node (lf 35736342732825) (lf 14765695124) (lf 3227987) (lf 35736342732825)) (node (lf 3288719399) (lf 1144037465621479582) (lf 109962706092076) (lf 3288719399))) (node (node (lf 1433759) (lf 104466222637210) (lf 2089087) (lf 1433759)) (node (lf 828746454143238280) (lf 5704851525) (lf 3522857) (lf 828746454143238280)) (node (lf 123705863905425) (lf 6510256201) (lf 3514795) (lf 123705863905425)) (node (lf 106114751783085) (lf 7449944103) (lf 1638472) (lf 106114751783085))) (node (node (lf 1812127763) (lf 103915996946589) (lf 3162371) (lf 1812127763)) (node (lf 10477894764999764770828) (lf 1044949476249747592) (lf 3506485) (lf 10477894764999764770828)) (node (lf 1384489) (lf 1810525) (lf 3187075) (lf 1384489)) (node (lf 3959873587) (lf 68726792478765) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 13745036271621) (lf 11437512784544503578662) (lf 974899) (lf 13745036271621)) (node (lf 99516339658901) (lf 96114251522628260181950494) (lf 3162383) (lf 99516339658901)) (node (lf 6375596055) (lf 14027399313) (lf 3227973) (lf 6375596055)) (node (lf 24741897609229) (lf 139103053717709) (lf 123155503644696) (lf 24741897609229))) (node (node (lf 42333143965709) (lf 101716973658265) (lf 8523833435) (lf 42333143965709)) (node (lf 118209782210711) (lf 35738356162593) (lf 3277083) (lf 118209782210711)) (node (lf 35736342700049) (lf 5839151127) (lf 3490133) (lf 35736342700049)) (node (lf 4228243499) (lf 6510338081) (lf 105565196386356) (lf 4228243499))) (node (node (lf 3288473613) (lf 106115557187757) (lf 14093884496544365527102) (lf 3288473613)) (node (lf 32437673631771) (lf 5704818693) (lf 3326251) (lf 32437673631771)) (node (lf 3020234789) (lf 1549291054145634376) (lf 3457381) (lf 3020234789)) (node (lf 106114751766697) (lf 1612353545167224870) (lf 138552693194836) (lf 106114751766697))) (node (node (lf 15944596496403) (lf 9298023808194401632412) (lf 3227907) (lf 15944596496403)) (node (lf 88521223397517) (lf 1786060) (lf 3424567) (lf 88521223397517)) (node (lf 10920940892388331929636) (lf 68725718605853) (lf 3416479) (lf 10920940892388331929636)) (node (lf 1387137825643986964) (lf 68726792233005) (lf 1387137825643986964) (lf 1387137825643986964))))) (node (node (node (node (lf 17314234372) (lf 169328347742228) (lf 138554371571884) (lf 17314234372)) (node (lf 15944596496389) (lf 69823350956091) (lf 3318163) (lf 15944596496389)) (node (lf 8117414157133615939732) (lf 14832738501) (lf 3522875) (lf 8117414157133615939732)) (node (lf 127555698294953) (lf 68725987057693) (lf 3359103) (lf 127555698294953))) (node (node (lf 40133852274697) (lf 104465954168982) (lf 1040503) (lf 40133852274697)) (node (lf 1237015) (lf 106115691372703) (lf 3457297) (lf 1237015)) (node (lf 12819095707) (lf 12470404365078758055954) (lf 3244363) (lf 12819095707)) (node (lf 103365905588364) (lf 69825498701911) (lf 105564391079976) (lf 103365905588364))) (node (node (lf 112711552966797) (lf 67623924883483) (lf 1711436586065690716) (lf 112711552966797)) (node (lf 2214797333) (lf 1441187619047604256) (lf 3490077) (lf 2214797333)) (node (lf 106113677910173) (lf 14430027926) (lf 3211615) (lf 106113677910173)) (node (lf 35737416622121) (lf 195720318353476) (lf 116560447045686) (lf 35737416622121))) (node (node (lf 82209907429036952849055752) (lf 103916399599773) (lf 2089185) (lf 82209907429036952849055752)) (node (lf 10404369013426501148690) (lf 5839069255) (lf 3522861) (lf 10404369013426501148690)) (node (lf 3557138469) (lf 6241869851) (lf 3285391) (lf 3557138469)) (node (lf 11879686289) (lf 7047028777) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 4630585349) (lf 12349513876) (lf 17047609518) (lf 4630585349)) (node (lf 46730922074117) (lf 69823350956079) (lf 3449251) (lf 46730922074117)) (node (lf 2214846487) (lf 1712209) (lf 3375425) (lf 2214846487)) (node (lf 1044936280432255112) (lf 68725718491165) (lf 3473791) (lf 1044936280432255112))) (node (node (lf 110511187435657) (lf 101717107974313) (lf 974903) (lf 110511187435657)) (node (lf 47832446984211) (lf 140200551866551) (lf 3277079) (lf 47832446984211)) (node (lf 35736342749209) (lf 12544200348022960848916) (lf 3490125) (lf 35736342749209)) (node (lf 129754989961356) (lf 12913153249393756520478) (lf 1376296) (lf 129754989961356))) (node (node (lf 148437157003280) (lf 11585104749883086422042) (lf 208915598770268) (lf 148437157003280)) (node (lf 88520954929289) (lf 7121298999747529801888) (lf 3260711) (lf 88520954929289)) (node (lf 106113677893785) (lf 6510272585) (lf 3342687) (lf 106113677893785)) (node (lf 35737416572945) (lf 195720318058532) (lf 116561118134336) (lf 35737416572945))) (node (node (lf 1543675923) (lf 106115557138589) (lf 16980385985) (lf 1543675923)) (node (lf 119857371906203) (lf 1646665) (lf 3391797) (lf 119857371906203)) (node (lf 3691323431) (lf 14832853147) (lf 3539315) (lf 3691323431)) (node (lf 3691421747) (lf 7449960491) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 2483200005) (lf 34638307581975) (lf 1712305) (lf 2483200005)) (node (lf 46732801187861) (lf 69823216705583) (lf 3383707) (lf 46732801187861)) (node (lf 4228112411) (lf 1513254010118275088) (lf 3522881) (lf 4228112411)) (node (lf 1342130966965370923) (lf 121510733455517) (lf 98966247473176) (lf 1342130966965370923))) (node (node (lf 109961364504713) (lf 101717107875993) (lf 8389615707) (lf 109961364504713)) (node (lf 10256777044239291965458) (lf 140200551833759) (lf 3522841) (lf 10256777044239291965458)) (node (lf 53328528777241) (lf 14295793812) (lf 3277139) (lf 53328528777241)) (node (lf 4228259887) (lf 1144037465621446814) (lf 116559775957036) (lf 4228259887))) (node (node (lf 11678236816) (lf 12617998490) (lf 14093884496544902529118) (lf 11678236816)) (node (lf 828750302635278472) (lf 4899512325) (lf 3162411) (lf 828750302635278472)) (node (lf 123708011454617) (lf 6510256153) (lf 3375461) (lf 123708011454617)) (node (lf 11879702701) (lf 1612353545167503430) (lf 138551887888456) (lf 11879702701))) (node (node (lf 5570224147) (lf 139100905971885) (lf 3187075) (lf 5570224147)) (node (lf 10478164982626875818004) (lf 1044949476249731208) (lf 3522869) (lf 10478164982626875818004)) (node (lf 26940786663461) (lf 53332555817045) (lf 3219847) (lf 26940786663461)) (node (lf 3691405331) (lf 8389501005) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 22541129293829) (lf 11437512784544503578646) (lf 1007699) (lf 22541129293829)) (node (lf 117108525703317) (lf 106115691405495) (lf 3211535) (lf 117108525703317)) (node (lf 6375858207) (lf 5839167571) (lf 3211591) (lf 6375858207)) (node (lf 26941055082509) (lf 121510330736797) (lf 1245208) (lf 26941055082509))) (node (node (lf 24740957888517) (lf 106115288604825) (lf 8523833403) (lf 24740957888517)) (node (lf 100066162573463) (lf 1441187619047604256) (lf 3326235) (lf 100066162573463)) (node (lf 53330676293657) (lf 103367511432038389123694614) (lf 3359063) (lf 53330676293657)) (node (lf 7449468971) (lf 6510321697) (lf 109963242962996) (lf 7449468971))) (node (node (lf 2214731785) (lf 106115557187741) (lf 14093884494345342271550) (lf 2214731785)) (node (lf 32437539397651) (lf 11953868503918762827780) (lf 3375405) (lf 32437539397651)) (node (lf 29139809902597) (lf 1549291054145536024) (lf 3539301) (lf 29139809902597)) (node (lf 97318390276241) (lf 1908841) (lf 1753174) (lf 97318390276241))) (node (node (lf 29138736029715) (lf 1564735) (lf 3252619) (lf 29138736029715)) (node (lf 86322065875085) (lf 1679437) (lf 3473719) (lf 86322065875085)) (node (lf 10920940888539839889416) (lf 68725987057749) (lf 3441021) (lf 10920940888539839889416)) (node (lf 169328347856932) (lf 13429788191944845393964) (lf 169328347856932) (lf 169328347856932))))) (node (node (node (node (lf 872488965) (lf 103366442524820) (lf 1957999) (lf 872488965)) (node (lf 29139004497941) (lf 35738356211759) (lf 3326211) (lf 29139004497941)) (node (lf 8117414157133615890572) (lf 15906480325) (lf 3277119) (lf 8117414157133615890572)) (node (lf 127555161366664) (lf 68725718556749) (lf 3383707) (lf 127555161366664))) (node (node (lf 40134926016521) (lf 12349530262) (lf 8523800663) (lf 40134926016521)) (node (lf 30238247673875) (lf 140200686117047) (lf 3178773) (lf 30238247673875)) (node (lf 12819095703) (lf 1744981) (lf 3260747) (lf 12819095703)) (node (lf 129754989985965) (lf 69825498701855) (lf 109962437656616) (lf 129754989985965))) (node (node (lf 112160656195725) (lf 11585104751532957909034) (lf 208915598884972) (lf 112160656195725)) (node (lf 10330320810210796666888) (lf 175926222913568) (lf 3522845) (lf 10330320810210796666888)) (node (lf 106113677910169) (lf 6510272597) (lf 3244383) (lf 106113677910169)) (node (lf 35737416605737) (lf 195720318353444) (lf 1490998) (lf 35737416605737))) (node (node (lf 11879456909) (lf 139100906021037) (lf 2089153) (lf 11879456909)) (node (lf 102815008792731) (lf 179226167279687) (lf 3178801) (lf 102815008792731)) (node (lf 3020201989) (lf 6376087579) (lf 3482023) (lf 3020201989)) (node (lf 106114751733905) (lf 15638012073) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 1409392645) (lf 12617949332) (lf 1958125) (lf 1409392645)) (node (lf 46732801155093) (lf 69823350956063) (lf 3482023) (lf 46732801155093)) (node (lf 4228128799) (lf 53331750395977) (lf 3408193) (lf 4228128799)) (node (lf 32438747504683) (lf 105180088500219139439820828) (lf 3539327) (lf 32438747504683))) (node (node (lf 110512261177481) (lf 101717107974297) (lf 7986667575) (lf 110512261177481)) (node (lf 47832447049751) (lf 140200551866543) (lf 3408153) (lf 47832447049751)) (node (lf 53328528793625) (lf 14765695172) (lf 3178833) (lf 53328528793625)) (node (lf 1062952877965025420) (lf 12913288357382577635358) (lf 98967589650476) (lf 1062952877965025420))) (node (node (lf 1302673) (lf 12752224443) (lf 16980353213) (lf 1302673)) (node (lf 720660063086346376) (lf 1613893) (lf 3408169) (lf 720660063086346376)) (node (lf 123705863938201) (lf 6510272537) (lf 3408225) (lf 123705863938201)) (node (lf 11215841098488869093392) (lf 1603340847951675428) (lf 1572928) (lf 11215841098488869093392))) (node (node (lf 1812111379) (lf 139101174472885) (lf 1843393) (lf 1812111379)) (node (lf 119859250970779) (lf 110514274869385) (lf 3424565) (lf 119859250970779)) (node (lf 3691372583) (lf 14967070875) (lf 3252619) (lf 3691372583)) (node (lf 3959857203) (lf 1941613) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 4630683653) (lf 65424633159703) (lf 1071986469257216176) (lf 4630683653)) (node (lf 46732801122309) (lf 69823216705567) (lf 3195149) (lf 46732801122309)) (node (lf 6375596059) (lf 15101206729) (lf 3547567) (lf 6375596059)) (node (lf 1417261) (lf 123709890928845) (lf 105563317338136) (lf 1417261))) (node (node (lf 1155085) (lf 106115288703145) (lf 8389615675) (lf 1155085)) (node (lf 100615985504407) (lf 9371810785588751483038) (lf 3195163) (lf 100615985504407)) (node (lf 35736342732817) (lf 120960574849172) (lf 3342675) (lf 35736342732817)) (node (lf 7449485359) (lf 1843297) (lf 1409068) (lf 7449485359))) (node (node (lf 1187857) (lf 12752216218) (lf 14093884496544902529086) (lf 1187857)) (node (lf 828750302635262088) (lf 5704884293) (lf 3195179) (lf 828750302635262088)) (node (lf 7084274890716363292816) (lf 5704851481) (lf 3391845) (lf 7084274890716363292816)) (node (lf 106114751783081) (lf 1612353545167503398) (lf 123159530176596) (lf 106114751783081))) (node (node (lf 5570256915) (lf 139100905971869) (lf 3195139) (lf 5570256915)) (node (lf 10478164982626875817996) (lf 876635) (lf 3359031) (lf 10478164982626875817996)) (node (lf 26940786663433) (lf 68725987057755) (lf 3375485) (lf 26940786663433)) (node (lf 3959840787) (lf 8389500973) (lf 3959840787) (lf 3959840787)))) (node (node (node (lf 40133315338245) (lf 11437512780695877238806) (lf 1007667) (lf 40133315338245)) (node (lf 117110136316053) (lf 106115691405487) (lf 3244303) (lf 117110136316053)) (node (lf 86441664369572614550798358) (lf 6107603027) (lf 3227975) (lf 86441664369572614550798358)) (node (lf 11068262641749675245580) (lf 139103053717661) (lf 138548666662936) (lf 11068262641749675245580))) (node (node (lf 42334217805837) (lf 864792845495894168) (lf 8255135803) (lf 42334217805837)) (node (lf 1253401) (lf 175926223028272) (lf 3391773) (lf 1253401)) (node (lf 53330676293649) (lf 14899929286) (lf 3227993) (lf 53330676293649)) (node (lf 7449468967) (lf 12986944728738600452128) (lf 123157382692916) (lf 7449468967))) (node (node (lf 3288473609) (lf 103916399665325) (lf 17114718431) (lf 3288473609)) (node (lf 50031738724379) (lf 117111747322053) (lf 3391789) (lf 50031738724379)) (node (lf 3557105701) (lf 1794139) (lf 3359079) (lf 3557105701)) (node (lf 11879686313) (lf 860233) (lf 1835104) (lf 11879686313))) (node (node (lf 46730922074131) (lf 35738356244535) (lf 3260675) (lf 46730922074131)) (node (lf 121506572230805) (lf 7315497029) (lf 3522871) (lf 121506572230805)) (node (lf 10920940892388331929608) (lf 53332555767837) (lf 3473789) (lf 10920940892388331929608)) (node (lf 169328347856916) (lf 16980484301) (lf 169328347856916) (lf 169328347856916))))) (node (node (node (node (lf 1409359877) (lf 12617973941) (lf 8523735147) (lf 1409359877)) (node (lf 46731190542357) (lf 35738356211743) (lf 3350935) (lf 46731190542357)) (node (lf 1302559) (lf 13758931085) (lf 3326271) (lf 1302559)) (node (lf 127555698237576) (lf 51132995575837) (lf 3408255) (lf 127555698237576))) (node (node (lf 40134926082057) (lf 12752183446) (lf 8523800631) (lf 40134926082057)) (node (lf 30238650343447) (lf 105015911309487) (lf 3211543) (lf 30238650343447)) (node (lf 1318945) (lf 6241820693) (lf 3293515) (lf 1318945)) (node (lf 129754184654988) (lf 69825364451415) (lf 116559507521576) (lf 129754184654988))) (node (node (lf 253969) (lf 11585104751532957909018) (lf 208915598884956) (lf 253969)) (node (lf 84122774184073) (lf 12953575613) (lf 3522847) (lf 84122774184073)) (node (lf 123705863954585) (lf 5839167561) (lf 3277151) (lf 123705863954585)) (node (lf 26941055115281) (lf 1603340847951675428) (lf 1523770) (lf 26941055115281))) (node (node (lf 11879456905) (lf 139100906021021) (lf 2072801) (lf 11879456905)) (node (lf 120409073885339) (lf 1638599) (lf 3326257) (lf 120409073885339)) (node (lf 3557072901) (lf 104576584825608357357961242) (lf 3359091) (lf 3557072901)) (node (lf 12953460905) (lf 7449976939) (lf 12953460905) (lf 12953460905)))) (node (node (node (lf 2483134469) (lf 1499191) (lf 1941737) (lf 2483134469)) (node (lf 29139004465157) (lf 34638576148511) (lf 3514795) (lf 29139004465157)) (node (lf 6375612447) (lf 53331750395921) (lf 3440961) (lf 6375612447)) (node (lf 58827831877675) (lf 123709890978005) (lf 92369177608216) (lf 58827831877675))) (node (node (lf 110512261243017) (lf 106115288719529) (lf 8523849851) (lf 110512261243017)) (node (lf 10256632915856673923090) (lf 140200551866527) (lf 3424537) (lf 10256632915856673923090)) (node (lf 53330676293663) (lf 120960574849172) (lf 3195219) (lf 53330676293663)) (node (lf 3288719403) (lf 140202833862871) (lf 105564659515436) (lf 3288719403))) (node (node (lf 1433745) (lf 104466222637210) (lf 139104060407996) (lf 1433745)) (node (lf 828750302635278484) (lf 5167980613) (lf 3424553) (lf 828750302635278484)) (node (lf 106113677893777) (lf 5839069209) (lf 3490145) (lf 106113677893777)) (node (lf 97318524526761) (lf 7449944135) (lf 116561655005256) (lf 97318524526761))) (node (node (lf 5570207763) (lf 106115557073053) (lf 139654889996480) (lf 5570207763)) (node (lf 1286173) (lf 936859236700815496) (lf 3473717) (lf 1286173)) (node (lf 1324087980348211239) (lf 122060556427418) (lf 3449251) (lf 1324087980348211239)) (node (lf 3557187603) (lf 8389501035) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 1122313) (lf 11437260579116744491030) (lf 1007735) (lf 1122313)) (node (lf 83418980732527781374738436) (lf 69823216672799) (lf 3326221) (lf 83418980732527781374738436)) (node (lf 4228112407) (lf 123709085524113) (lf 3178821) (lf 4228112407)) (node (lf 26941055131685) (lf 123709890928797) (lf 109961363914776) (lf 26941055131685))) (node (node (lf 24740957921293) (lf 106115288703129) (lf 8523833451) (lf 24740957921293)) (node (lf 118209782161559) (lf 1581121) (lf 3244315) (lf 118209782161559)) (node (lf 53330676293661) (lf 1761367) (lf 3424597) (lf 53330676293661)) (node (lf 3154468903) (lf 6510338141) (lf 100067638165556) (lf 3154468903))) (node (node (lf 2214731789) (lf 106115557187765) (lf 14093884496544902398014) (lf 2214731789)) (node (lf 1269787) (lf 46734412128261) (lf 3309867) (lf 1269787)) (node (lf 29140078370853) (lf 6510157849) (lf 3424613) (lf 29140078370853)) (node (lf 11879702697) (lf 1612353544764571686) (lf 1736788) (lf 11879702697))) (node (node (lf 1220629) (lf 139100905906333) (lf 3219847) (lf 1220629)) (node (lf 10478164982626875768844) (lf 181426532859980) (lf 3408183) (lf 10478164982626875768844)) (node (lf 26940786647049) (lf 68725718605909) (lf 3391869) (lf 26940786647049)) (node (lf 1482805) (lf 7315497005) (lf 1482805) (lf 1482805)))) (node (node (node (lf 22541666164741) (lf 11437512784544503480342) (lf 679987) (lf 22541666164741)) (node (lf 117110136348821) (lf 106115691405471) (lf 3260687) (lf 117110136348821)) (node (lf 14966595743) (lf 5704933395) (lf 3342663) (lf 14966595743)) (node (lf 11068532859376786292772) (lf 1826911) (lf 1277980) (lf 11068532859376786292772))) (node (node (lf 9887797121270329483268) (lf 864792845361676440) (lf 2072701) (lf 9887797121270329483268)) (node (lf 18143619768341) (lf 175926223028256) (lf 3440925) (lf 18143619768341)) (node (lf 87046200935750735069642768) (lf 122060220711062) (lf 3359067) (lf 87046200935750735069642768)) (node (lf 1450033) (lf 1013431976714698912) (lf 1474612) (lf 1450033))) (node (node (lf 3288604689) (lf 103916399665309) (lf 140203706269886) (lf 3288604689)) (node (lf 50031738707987) (lf 13691846853) (lf 3440941) (lf 50031738707987)) (node (lf 2751766533) (lf 6376104027) (lf 3457383) (lf 2751766533)) (node (lf 106114751766673) (lf 860201) (lf 2064508) (lf 106114751766673))) (node (node (lf 29139004465171) (lf 35738356244527) (lf 3285391) (lf 29139004465171)) (node (lf 121508719763613) (lf 7315628109) (lf 3359035) (lf 121508719763613)) (node (lf 10920940892388331913224) (lf 68725987057741) (lf 3506557) (lf 10920940892388331913224)) (node (lf 1387137825643986964) (lf 16980484269) (lf 1387137825643986964) (lf 1387137825643986964))))))
set_option maxRecDepth 524288 in
private def p2296096 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7740c544138656106c2234339802e0ce2000c0190002166a0c9c1a1032611121fdc5650af9000600085cc808b0c1c022438783d607fa14fc5f50791000600b823b070e0002120c29f00a5084e24884c4832715f42b284e08003017400e8009001600140c985c90b6200042dd82110482174a108c26d0575064e0c985b4833b07540294193802e084400085be809315e42aa40018092017402d8019008e002400380050002080c27484ed0926122c27a84bf09be03dc0d0819d06c60bfc1f482f70326149423b847f094e12e405780b101c610b4109421187ca084215dc239040d09061fa859c842707c4120821882a70fd41c481530341084611c818b03ce1732024c049082505be1c180f682a703dc27085650981012600c81530b36001c004805b00ba011c0248019003605bc10982110b4e002c00b83fa83f30ebc1a041538032166c00b80050016001c00480550032007400d805b0146011c024816f00ba084c108815303f20aec0ff84ef091a1564297818707b60f22178c4a70ae612d215dc5a10b22165410a859283f307e417882bb033a1434269c57909b907e60fc819d09a613b2178c2f10b2e193c2ca42f185e2168c17883e5030d134e2b784de88e70dc4198415382a6104e00d85aa82a700640a9859a842b076411a818082a7012400d8153008e00640b782110426028c02e805b0012001c0058017042a104c2d383fb88d6061c1ed83fb0791104e00480070016005c20981ff09de12342ac83c907b614bc0c481dd03ce16ba209c2f108260e1c2dc86490b95104e2d686490b650856024801b02a6011c00c816f0422028c02a8009000e002c00b821503fe16842398413079111ce02380490032006c0b7821300ba016c1fdc5fb0aa90e1e0ec8180842b012400d8047003205bc10882150012001c005800109d213bc2788493091a123c2b385590a720f2c1f4819109a6135423984770ac2129c058831b0c320cac220838707f5168617885a1030207642e645a185e216bc2d081808b4f0aec0fc85a58bce14322d0c1d500a6051406944db8ae61352265c273040d120e30784bc88270f6c19cc46b030d0bc611c823b0b71090e2df86490bad064e02484d5032619120a9c0a3008e012400c801b02de084c108800109b602c40a98337042a017402d801d0012001c002801706720aec285850d092612242b384bd09ba13ac07b81a103f20d8c1f482f70a4a11fc25c80e3048618642cd8483099611ac1f2818905d2104c178458f862a0bc2265c5a70c961682241c5bb0c96173a235c2390b7d0ce602380490032006c0b782110002136c058821500ba016c0048007000a11ac0fc84cb09d21494293849308fe120c2b384b909ae064c071824306721082297c23b0b9911ae05180190036007400b852f0b1e16f4326846b0b4a168e2e481e7030114be00d80490146011c00c816f0426084400084db0162054c00b80050016001c004801d00b601742978363042a0df418d859d07d20bdc292847f0972038c12184210ace124c2a983c907b6166c05186510c9a034c0c385a28b3b06841e584df0b3315bc2ab452f81ee12fc260848b091a14dc27081a107ee0fd42c785bd0c9a11ac2e485d304da081a235c64d0c92169c2ea85ca87ef0c6c195415380ba016c00d80190012001c002801708d6122428682bb02a607e4276848b097e137c1fb446b897a13741fbc0f705fe06820a9c3f70342138424684c101ee0e041c3838b02a616742ca846b0b31054e0a9852e8b1f165c2ca858f0c9f164c11a85d587ca193a2dec5bb0b420f9432841538c9a19242ea81530b9514be2dc85a10b7a08ec0a9c15301a5136e02380490002129c23b84b509aa14bc0c980e30c8a090c02e805b0012001c00284db01ee130424684e107ee06822d4c3d108a9168e2d181530b5119462dc85a10476193e0f381888c9b08dc11c85a289b7011c0248019003605bc108821500ba0024002800105fe0e1c0d084db0926159c21083390645192e3238649813a0342323c2390b55064e17a80dd0325191629084b5008e0004071818f05ed132e0fc84ed091612fc26f80f703420bfc1b183e905ed05be00080af02de12ac2b184ca8c6f18dc15e430386060b7a321c29108ad190602582f7093618fe2b985208c7b0e5c198463b8c120b122a7c5510a9d18e628682c48c6f1154318c6310b0513f624884fc824316142c140bb824202ea31ac0e706dd18ce2c484f98ade13e2318c5850a1513ce24884f28c5f13ac2bc84ac8c5b108422385670c5716142ba46298712111a0a8c15100a5189e2b384208c4b027c106462384be08320d6c0410359128628f84878096121c250462182ae07ea30fc16303f518760f6861b82ba07ea30cc31b0841185e09d82be8c2b17ac2bd4613891e14e21cac1ed03f90e3e1c7839505f1184630482be8c1f15e4286460d82760afc305c4470c1314342bbc5790aed181e215815902d60f141ea86058aa615762c2855c8c07142c300c58509e917fe2b7850e8bfb000c02584750ae6126a2fdc4890a1a0aea23dc00308f311ec23c45f983f617de1e285f589de17ce2b285588be307b40fd45ef83d607f2289c4910a2517b600182f708f215b429145eb891613b22f4c4350889121600184870909179e2bc84ea8bcb012c0e684990ae213922f1c16b07a9) (ReplayFast.packedGroup 6 0xdca344c1c50a751a1e1cf85d282130a0415f8109048d0a3e0f880a7051d1a160e2868382760b12340c1c305160af226dc4db093506b60d682ca8cff0b640af83c88cfb072c320467b87ce1902337c66f048919e60f885908cef0a4422a4525839604e4162438d8a4a0e3233ac111048d06b60d682a08ce704e4240401f803e057c0bf467182560afa147c28f043519be0fa847a8cdb14d4291466b8452081a334c1ef02b611ec327417d826e0afa0bcc1f5063e128a004c179001205f2333c229041119960958281057d198e0e1827f05790dce18e837307420d9a086c10d021e115a32dc43b074a196a330c1670791197e31882be8cbb0d4c2cd465b852a115a1ffc3ff089d19662d281fa8caf0a0c2ce46558bce080a329c3950506194a244c4890729194e2d282be8ca3055c262464f85160a34240464d87be0f12325c43b0506016e212805a8b0b10ac0b583df07ad05ee00f817a8af30d4c2ee4573811a07f22b8c5f508ad15b61f580038006135c0c8456b81c20bc40584569838a0af22b2c18d0bf9158e0ac83c48abf109c10c4551870604dc07945498536096411882cb0c06074229fc1d904760b2a29ec1eb0a5607f42f384f68633096416481a880d300ac18c806884b7039c12d453583de11ea298c47d0a6114ce1d083a308fe14c624c862686d70dac129452b83d6086a293c1eb0431142623d83f30a45141e284850689cf142427344d98a12136225dc5090975125e284849685ef152417b40038a92000a23ec56308f90c8e2b683228a3b15b429e44a98ada12a228ac56d0a3908562b9821488eb15cc23a44958ae61252025c5710095047628a811c89a3145426844e38a2a138a251c579094514062bc85008603154418040638aca018a263c5650abd0d9e2c28366884315ac21044a38ad210821b3c53f06cd0c8e2988322893b14d419144998a660c8a180c52b06010bde29382f6823b131c08e40638946018a025c4990095120624e804a80071204001447d88fa000a0b6c42902d9181e1ef860684b70a6c12d402d87ca00b214ec1f105391926255849f893e012a322c1ef0c7f056c23d454387560bdc31f854288eb11d400145218a420e5231cc5010af2161a281c5150a0513fe2c284fe83a7078c0e980528c6f0e54317c4e90c4f1614313447981c2000c23c84b68c571854101461984660882276c02f01a9116e22d84ec8423098c10843a987520e9c32044c9809612642b884c88c1f10bc223449f8ac6127a2ffc1eb0b21116e22d8476856710bc2ff42a185460a8402941e583d618820cec1e503390ac615882b300a5096e12d824e8c0702d411145ff89da116c22345fb814617d61cf8340805b07a401681888bab07b410045d3885e115a238c57108e2000a28cc56d0a31173e01781888b9310d42dec383088d14a629482f68b7707f42dcc62f018916ce30182be8b630974106456787be159c266c4cd07890dbe1c8836e8b5f107422485ad87f60f122d3c1eb03f50e1e0ae83868adf0b441e141df815210b410d41d183be0744029455987f60f0a259c44307f70fec2ac44af8ade12ba248c4910965126e24d804a8b47010c0d545a18b4205fa267c56f099d08d611a82068b4317fc26745238a460bda2cec131057d133602484cc8b2f02dc1a14541816e088a292c54108ff0bdc23f85248963154425845958bfe12ba0a8c1ed0c41051e0a381508b2702dc1124591885605ac10c45558aaa11122c1c43504fa111430482bc8acf0f7c0b581788aaf107420c86368a7704ec31d84448a73023410145058b0a14ea252c04b0532127c2b18504812f000c04b84710ae2129229bc289057914be31584fe8a43160c2c284e888bf18042ba41d783ae014a1fec3fd05f105b610d8219015605b42fe436d849e0db422f44e1885e111226fc6150889116e2b7857a88b3116c20b845889bb10ec12244c38832107422b44c1883a0f242fa81fa891f05742df42ad86f60ab2245c43504fa111c30482c0855b0ab4100841d083e111c195857b082715bc29b42ad89da13c4245848f0af614e4209429d884e0a4410d4243883a111a108c21100a6006e07282a9049d000600d80010b55090618e83770655085629082f68033027c26f4001803200042cd4211854e09320eac48f0985073e15682af00a5054e04d84de81a30a74120405b8746115a00ec1cf00a500162c8820280030004051805d00b600240038005002e00740a980ef01a1054e05181d50b3e08e40fb82430b9a085410885b502a6177a0eac4c10b3d007600b801d01de137405184e081a70ab4126401d803a034c2e841458916155c1e440d380aa005c2b3852f0146034c2e6814500a607541f281888b2317ac25f45678b3e000402e805b000e0014260c4c101e113d61fa844a8003006c2d580190b36005c051800109ea034611c859f013203422b0c36506c60ef227ac0010146006400b84dd09e9155622b81210ae913d6270859a89d70a6c11144e18a5e167c2e6814b01a5137e1ce833089bb017402d8009000e13142df4001803600042d54483890603da25ec579097913562d2820280030064000859a86730fb420a4001800e002402d833900020174262c2030913122427544c189060b12244c4890c7112d6217849387ea111219cc01d06720f942e8448d871211de21a84468837)) (q (ReplayFast.packedGroup 6 0x1cc43318109027e0a0c02f82bc84ef09dc1ff4721838a0b12388c4350c4d136e26d81908d8b072c32746a1825204d4240468d8c7e0fea212c28d0d410fee38881fa82b717c41ca82bd02b610921e6c3fb079919d62d285f08c6305f4318864a8767177c1cec3990e81006e1ce801b089e0ecc31a83fc8cb30f8c3484651838a1942212c0810849141e33a868c89d7052406644e78b8e10a619085b4883316b422243218606167a0fcc0b709d5073619085b4808f011c21585c4808f011c2cd81f90466164c0e64417846608920fcc0470b361d240e680b703f211842ef85ab03ee123c023859b082e10640fd85eb0af610a422341f983f2177226cc2b10c3110960978424805700ac029442986f6175c14cc37107060cc407ec09b0b3d011e36286590e92011c07e842b0b8a08bc1528220839b10a42ed40478b9a17743a6842b0e9e1d4c19b804700ee02142cf8721066202ce1c982f8808f04ec07e81710846105c20c81fd09d213c42f584ff0962143c2bd8683057e111422385bd0dd206cc17f83f506ea14a426c84e70a0e0734023805d05320314059873a8ea70d342ed474d8e9a177a3a8c743066103f607e842308cb11942f040fd81fa1b161da84230e3903f607e86598bba0d4c2eb40fd8b561d342e685dd0bbe04ec0fb84170832123c36281fb0cb2143427485eb039607140e184ff0af616d422385bd0dd20dfc1ba859f0c82042407e85c68e9f0d5c2e8474d88c21d223a5c70705f11d2621185e0820f041c1d845bd882e16f235dc6bb07951d1e1f9838c84cb09942da439987220e6417c42f18b3e0ace18185c681c30acc0fd40b380e2038417880b28e8b0d542e846598832196416247438bae167c1ce85de8e83177c1ff85b48e7f08bc110473d80f6022424246a781521a9a39dc19104951c4638882028e7302641064737845a082a39ac2610411188e04f86228e6705ac10b471983e21c62398c283057d157e0f582890abd1cbe10a81c10392126a10ec1f3014a0872396c1eb0d551cae1bd863a8e530af4393c6090969100620081a8843f16942f742058132081210bc21f0832085a387c58708a90c0e181870f04c60c840d547258bf6115a0edc0a9075500760ed801c8e470e5c1df45a3885e016a181c70f00860be207ec70f01fa1c8417c40fd84c60c0c2d1832d01fa094a2d1c26305be0c142d1472185ba0e6c196471f810a04c4262471d8bc21c6e23185dc8e330a442af47178bce15dc38ac24303f91c4e16282bf040607ec0e5864f0e23023c29a470f84c6039c129470d8bd615ec25a470b87ea058c10185eb0af61382100c1ed04011c261fa815903251c1e073824e8e0b127c25580b28e070f7c34846f387e60dfc22546c58bce15dc10181fb0d8a1be2264c0990de504fe264813e8d3b130c2c845e3884e1a72190c40105f102be19080ae8ab30f742ac443d8856178a1b9c43d06e515be1ee856e884313f42104007800e025a2d9c5b30a4d1c0630a844a8cc30b4c33046ff87ba0f1237ec3570696166c37dc5970bb506b613781ac80cf0a6c110403380ce00ca37cc6e90d9900ce0198186824b089409282208def10bc229420182c60802181c30306651bd6211828b08121152379c25f04111bc613882048ddf1a2c2704425827a0ae412281af0bf909b6130826d0b8e0a0c2e640af824214142178425074e0d9c19d85d3022602ba033c18300ce061a376c42f0b791bae13886248dd310c41f784448dcf148c24c84370c4d1ad635a832c8daf16b425a46cf86f21b3a360c20303f601fc047841d048611ec222837907161b0228bc16307ea1b5c0fd447188e2145c16d46e582ce14d423a86e380fe07f229ec4f70c0215dc28582bf09cb0a1414384870096139429e837506fe14a40e686e188620fc4222453d80961394223844b086210cc32083f903990d7e0f58427085e02a40ef853d09ee13e404285770b12138422385d308aa0d7c17f83e70719013e02780328dbf18c430b46dd86ea0dfc10a447383fa11cc223408b88aa18cc10f407d80fa022c23a46db86ee190236cc09f0c791b5e20e84448dab05ac14484270a4e13dc2f386a882e707ac28984f309fa05cc15e46d386ea112a2acc2d106f6156422546d186ea1b3e21984468d9b111c22282ff06ea148a0b9c21902e607ea365c2bd058a1a8c142813d0c811b260e5813d058916e62dc820288e701dc23946c7840607ec362c0890a691b0e24d848108ea14d403d81fc8d830fbc291457d82ba0f34260857c8d7f126c0ad81ef08e91af6145828d0c811aee16683348c8b080c32281fc8d7301dc19846b789c20a2430846b5859a0f0a335c2690cd51aae35586168d67027419846af886e1aba358c2d30a691abe21c86408c9b057432646ad826e0ef2355c5a503f91aa60f5861a8d4f023429e46a58126080a181c303066116862d082c4801b003401f46a3850e1a8609782be8d3f049c06a41ff8c1211120f4c16703fd075e0f481d68d3b07ac144821a8d37097410344a1859a0bba1eac0f301ee044c01f8495093505a61ea83d302d212841724699862a0bca27dc4c709f51a5e16f832c8d2b08b4112469383e611d231dc63b08951a462b183f50afb17cc2be84448d1f18540fd456387ea158a346c24700e21a2e122824707d2038425d85288c1b0dec306437381ba) (q (ReplayFast.packedGroup 6 0x182c09b863102fa16cc285850d0c02048425e85e70bc6016c22c80ab015a10dc21c81bd0bde023c23a847b093612dc29180e3070200e407a410789d60a2400080bd02a6167c0be850b0a1a18042f385e301460cdc2f7807700fe023c19884750722129c1a081070161094e2f185ef00d60eca102c49b09021b941fd4001800e08142e185cb00021764091c42f0512048c22383b70776197c2e942058002001c2e685c50bbe0dec14481230c1d018e235859f040a16fa000c5d70b9a13ac1298289001202f415d827504c209cc2cf85c70b6a04dc21d81f10c6205f428585110c0213fc0908373053a091c26e865b01b606340c780b1094e12ac10a8475093e00f418780010392018a129c5bf019a13ac1448329066e0ee42da8253064e0eec10f43b98b3e07ac14480bd0606171c26884e90a1617bc0f482bd057e1a8c0408475027a0ee424d81b10bfd134621d81eb0512180427f81210bc6091c32d845700e20d942b5425385121344274850b0bde1a8c040825289a30a2405e86010242178c0b185a709e217ac309850f057a0afc35184d1039207041dc8081063e115c19582d50d5d134615e86a30392070432480b083d302540f44329826e1412129c4e90a1617bc15e8095039207042fe4009801217720b9c2430b21002600485cc81d70934075825280130ca40038173001217d42d585c50bbe176c2df82890b46163428984d102fa167a268c2890ad21bac2da40098b5617d4194800700110a663008121043617ec2e940098b8a177c14c8337017a183c2ba858109a20f7c004433b826e0cea2fac32902e616fc04e8399066105ce00386330b5617142ef828902e617d2319c5ab000e171414481f70c6604dc15f850d0bce123c2d346338652182e0a9859e824715d42c081210a261d5c2e940eb824603aa0b9c1730b020edc307460583e602c22ffc43b0e3218cc22b45f5851205cc2c685d286530ca42e6433f82d61c62194c5ab0bae0d1419484eb0512175c05e85db0bea142c30083cf073e0e9419f45f5851205f2282c5d70b7e024c10fc21f057d0ca62cf83290b55105e2b885c6865313ac14485d70652105c39c433f87be05ac19b85910e6607cc05180b1067e129c170869307ae181433f438788761c9414e43298b5613ac14485d70b7e123c1ef85ff09ee179c024838706520f22275c0070b890b0e0e58135058511c6308860e88df071439444258a2615a2004c55d0c020a240b58591079e1ccc21e81f30232102405884a70956002423a441784be09d413885c70bbe16d421d856906f6182a1e7c60102421a72004c49f039600221d9c013012d0ec636e849a800f001c2f0437d813a082a0ebc23303ae02d411240078bba001c3aa85db0466105c05a834b0ba200bc0c4c3e503ae06220c9c5f109d217ac27f850f0e75015e21781c5096a0fd40c987290b020a341458513058a015c09f42ed871205fc2c0860e84cb07b43a64227883a17e2104c2bf0a16143409085e7098607ea0bfc51309e605fa003c0070bb905fe064811f8d1a07bc37140c98d021a8415f86c50589001e00385cc80370e0c38b400781920bb400385c70506006c04d859f0b2618c42ed401b8b8e047c2ed864b064a089c13285de800f0bb40038077013a026c2d5817f0b7d001e17680c90b56006c2ef8007041209742da8369896a15ec2cc821187be158a003c5ab0b7e001c2cf81370dda160428984f3091e1c4a003c5ab0b26176c0778007024e052410885b50e4e1c82003c325017a033c0518265000d006e06485930b560bb4192873500350cee30886ec85db175c064815b8b2603361a285da819317340ad85d7019a171c21d828305da032404d859f02fa142c090864b08ae0bf62fa85da85db171c2eb82270bbe047c2ed82650c95089e2e382830bae089c0be850b0242192c08f85da844f175c21f8750819b056c2eb822d0b7e16ac0668077013605fe2cf813702fe177c21786ed0aea1604090851309e61bd421282c5040607f40e586be82ff16fc03b817f0a1a179c2478202819b033405b822684cb161c2bb82990c1d001e2cf85bf074616ac37b83030b6a12d42ba85810a0a13cc2688621000e107c1e7833a819b056c2eb80cd044f11bc0ad85d7045a16ac00dc01b0b3e04dc0bf850d0bce01241ef82e90b7e1bf4247864d04060f2403f808f05fa11c20bfc43f0e4209941d9401b84ce006a08fc0b7019b0d0c173834106620ccc1b482ed0762047c06641578aee1bb2003c1c502ae18840bf820303de001a0adc5cd09d6032411685ab0b7e089c0ad85c6844f08b42df85ab09d6032403b822706fa167a113c077060616d40ab82030bd6143c2b4827b044d13ae2e6822d068a16ac2ed85bf016e1d642e384eb0b3e024c1bec37d0eb6089a3aec1cb09011d6e09b827b05520a9c15f80530a16143402a8121097a179c07b81fd0406003c20e84c30a6a1bd41d2848089d716ac1a285db016e13ac11347598b7e056e1a285db08760a0c0ad4571860616d2275c3450bb602dc1a885d1045a16fc13d84eb0b8e10ec0adc15b0b1a15c20adc1ed0a2613cc281815b057d15c621d85708eaf0ee415f44eb85520a9c029802b09d519d633a8730803b00740c04755816e105a387c40709461c3a3a6c62f0be11d2615e82bf039604fa3a0c43b03da189a39dc43b03da) (ReplayFast.packedGroup 6 0x16ac2e885df085e16fc0238451056e166c00083b50cb216d4085859f03260aca085c59b005616fc36a813f05ce1bec2e240258506171c01585ab0ba2177c21785bf00120c9432c85b502160c841f1828b051a05fc1bc838b0b021ba433e802482170f8c30783e101c2160416981ef09e605fc04b8202804b1b3c3208025026a168201cc0470a1a13dc2c38537057e141402f81b10215002601585bf008e114415b859b00020a9c0eb85d7005616fc0238451056e166c000842f03e6171401c802f07ca1a641668153001213a42ba85a7078213820a9c15302c60aa62da81e983ba061201cc02b0b7e011c01c831b0bb60c7c18e81eb051210bc2e88299087213a41f781e90a1107ce0eb85d7005616fc0238451056e166c00081f3005e11ac3aa82e883e7166c2e882e70b2e11c20ebc59b005616fc0238451056e00042d583df054e00ac2df815d008e175c22882b70b3600041da842f05da1a442cf8193082d05160e281cb09b5026e04d863c827f10bc023817f0ab616042c6864d0dd21b042e986f507e617ac1d4850f058502b6375859e805702b40fb802b0bae166c11682b708a217142138001071e1aca088c4210b210356233800081630bfc34540ad83ee00ac2cd809186fa175a031c3df028900ae211802b0bbe119c1a9402b805617142cd85bf06a60ed409f80b10b8e018c323809103ad018e05885c7005617142cd85bf06a60ed409f80ad0b3e075c2d5806301aa04420ebc1f102d616442168601095502c601585bf027e166c2e281d70c8e02442cf846f0ae1024621783a1071218a409481350aea16042bd860102420f3c28984130b221ccc22a86f5019207cc20384a9012202c20ebc59b074e02b6217859b07420e243148129026a15d42c0857b0c020484289841308aa115c37a8537080e1a842548091015a16ac2f28147022302d42e840ad8b221814399409189360c6c0568091075100ae1a984670b3616fc01584250bb500ae2ef802b0b8e10ec2cd85bf045a04fc08882a903ae02d403142a98b8e10ec2ef81110b3608b41a985ab0552115c2c685130ad21162154c5ab0b3608b41da84730a1a116402482108223166c1d08629022204d42ba857b0b5604842cc845508ae1bd420383a907be0b541f983c280570d4c01582a788ce177a015c59b027e16fc11683a70b360fdc15382a900a60d4c21285db00aa10bc11683b507420e243148111025215d42c0857b0b560484289841308aa115c37a80c9080e0d1c28e82d10ba201dc0154425845a164a1fbc42f045a15042ed810d074e18a40888581084a16aa09fc2830b8e0a242df859b0b8a08b409f83a78992167a09fc2830b8e0a242e2859b098e177c21786290af6166413d810d045a15042ed8111042216aa088c22d068e075a086c5b504ba12da038c11100e21c12085c13f0216043420e821a86b7048430081150222130c10d42d185a2121c2a583f70c810b4618e83a706560b441ad43f787560b541fb406380c616d2216c4270a4d0d7e216835e8013011c0044265808e0992293c2910bfd10b621686a68a3f09740d241f9846207e2288c0470a5514160238526860f0c1c16f44fd8b6a16fc11684ca81030204275c1ef03f9134609a82c4898f09b425bc22d040d10f621b842880c7167c03185be81ab00bc06a43e78a4a1b6c30743b9870a0fcc221439182560ee2060c15d0a7217ac1c8850f0af60a2c14680c10a4a1ba41c286da87c310bc0a2c447028a15ea1ecc15f08f5076e09586728183023421784470e2e160428684f30a4a15cc3348538815305ac144842f06a60ed425b8681057e149409584870a3e152c06081db0aea138422383850c820f9c22a858d0b1613f42638733087a0f6405483e105c9076e30083cf03b61cca060c377088e15d430080c10e6512de217850b0a1a180409083cf0aee1ccc22a84470152029c203838506ee150a255c50b08e71a0415f810f0e9110de09883a0829b09ec11040d5829a026406a414787ca00bc0c340b5896a0fd421b402b828e033c06a80b5005511c61a385da88d70f942c741d78ba200bc1f281d70315018e138806288b3167c14fc29f0b6910e622284378af616642b743bb86ee111a1a9c3530bb90ee609c849a86a7114415b8352811706c40da808a867310bc285850d024215dc22a8443080a0ce21dbc22b04410ece115820686a70d4c000859a86e710bc285850d02421c5c22a8385080e059c1b943a1871211c21c8c42f09d217ac090850f0af6115415f86810a4a1384307812b09360bfc1f3837704290dce2f3871703fa0ddc336432987ce148a193c4390742115a187c4b701c50b5e07a807f01c5094e3518252853f026437842538e5e1b2a0b6c61f07ea1c020a9c29f0b4d000600085e08247144c27982c5023e1d72083c3f50d6d024616b8091065502b6349816c815718e426e4039885e07ac144870f007213a42ba85a70bde1384307801301020ddc284403983d6189a004c2890c0204842d4855e800300042ee40078e1a187a000c5cd0002002402d80390002001c05585bf064a02f42e282890bbe176c19d85a30b1a13cc27e82530b4d02ae00380390156170409185b68157000400380390b8a0a240f585df053210bc0f584e90aea11ca01cc0390002002402dc23906f900e62df800109d60a2408385db0746)))) (q (q (ReplayFast.packedGroup 6 0x21e0388021066e175c0008423086e167c04385ab07ca08ac06485c7018616d40b4c1dd0305030e2178001096a1ca40e085810af6144c20982bf016a0e441bb831d0c5a07d40618475028b0b6412040c98b5608ac16140878002108c21b83b5085e11bc1ef84290b8e021c28680490aee05e433f83b90c1e1ba41bb85ec810f0f7c00085250d020af433280870aea1ba4104408780420bac243854b084610bc27f855d024205a42e98407075605141b2824880e30cdc2eb827b05060a2414585c70b8a01c41db85aa80e3108c217802105d600041ef8703085204c43148087071215d42c0855d0a2612441098525058a0324079851500e20b94062817507ad087e2ed834900010826217800107720f9a0dec28b051a04ec0de41f38d721aaa0ebc05901ed028613380a0837b1bb404281b50b02059c28984f304261b0c341805902dd06d637680850c5504fe2d287208233138437483f30231008e0c8866e8043000401085d108ce008a085c283021504d60b1820882171b7c32540bf8262026a05ac42f0c1a0afc15e812b0272070424f84870a8e013c1d5855481371b642cf408b8dea1792027c3f907e214a2013c22b013e082a010c5d100020084011c3570bb900862ef8001076a00842e38283004e05c401185d7013616fc02785c5084e07c405581df0bb6042c04540ab850610bc27b860109f214042bb850b0b12091c37484e10c1e195c2e983650e8d013e00085df0042171c0138171013616fc01185d7017a114415b804e81370a0c2178047016207b4012805f8e62199415e813900bd013e115804e80bf17940da81af01561152027c2070db209e41108125056a013c00e40278042171c1da85df0ba216ac013805e81171b6428586570b3d017e1f18001085e16fc247835500be06f404d8264804f00842e382830bbe000423785b50ba2009c01185d703ae0afc286850f0aee12bc307837103e60cc403b80c501460b9c1a140238e8a0002010c3b50bbe10bc2e88001047e00842e28289084e008c2df813503d6176c14c84e90a16169c2f782bf057a059c05f812b0272022c3614023800217142ef80230b6a00cc2eb81e90d6e0fb40ee851e806717141448001087a177a011c001020e04c42cf825f016a18942eb4021847e177c2e880330b7e00840114025896a058c3948581038204fc28986708047009400040218002177c11f80330b7e076c2da821f02e20ed42e882e705a20d0c051832103b60a2c1468131010a008c0428131004216e2012c0d50b3e0f74012857085bf098c3a540d581aa043a012c1630049076e145828d096a058c2c0813f0a2613cc16286c703b500ce2ef85d1000202f4115814d05be175c34d85b507ea12d4019857b071e0f6c2cc86b485bf000405a843c8587097c103414d8456053211fc5ab047e171416186d50b7d0b0e2d585df000208fc2e28289058508fe00085ab0bbe08fc23785b505be16fc247810f06410b7e2d585df000208fc161c46f0b6a174416885d703d2097415f850d0aee138430783ed06e20cb418381aa847f000405e82b704f60b0c11f8220858709ec16185aa85a30d5400042c38bbe10bc38182b38b6a0a9e12e824c843f17440f9c001069e176a0f4c5b503af04c405640b1816206f609880850ca502c60f68283008e10bc285850d09fe04842f38577048e174c1ca84e108ee04541b2807b0161064e28984f30a4a193c0bfc6c70c7e01ec32241538262021410f413f896a07242c0848109e61b1a011c0af0a1a12b416280c500461792057c167015d04d6144835e81ab059c0988085057e1434057c5e70aee07f427086e90d9e07bc284402187ba0094145828d085e008401185e50c9e1c7c36380af01aa17da08cc71f02fe072c2c086cf0d79043e098808509aa0afa085c1210c020e1a06ac3f3013502be02386c70a6a18ba04dc41f0bf203841f783610719017e1f182cf07e615f2015c3f50d1100961fa86d68003000401585bf004a166c24781630b56015e2da802f07ca07a201cc0a305f9002603784a2800300ac2cd85bf008e114415b80010012009401c81630b6a077402b838f065a002202bc30705be0c140d340398056009424785aa804b009401585bf008e114415b80d50b35009601585bf008e114415b859b00020ed42ef842f004a171414481eb0b4e038427485eb0bce1804090850f0af600e42828455057e138409a81290d9e0e2c0de867a804b009402b859b046600bc01585bf008e114415b800108d6164c1744057805616fc2ef804708a20adc2cd8001076a16ac02f859f0326171c02b857080bf00ac2d585df085e16fc0bf85810b1a138422386cf05fe011c37486c10bd6143c340805f0d7a19042e9810f057d017e0e584d0804b00ac0048451056e166c012859f0b7e011c04d8000804b00942ef842f005616fc023805f0b8a07ac2d380e109d217ac1bc838b0c020484287857b0a0a178c2e98455057e1ba40de8119026a190202fc0250ba2177c01585bf0b36083c09f85db085e011c1ee82e3015e0de41c5810b0dd21b0427485eb0242143c2e986f5057a0afc02f83a8827f0b9c2cb402584f600942cd82890c321712085c3dd008e15d42c0857b0aba13cc2cc83d307f60ca437f40af8c1e0f840708575059e0b4c0f785af0a6a11d41f78523094e02ba012c0250056) (q (ReplayFast.packedGroup 6 0x1b3204ac535012902860f68435088a14ec2ba85810392070427f851309e604241ca849b011201ec23a402780e2009c2eb404f88c2013a04dc1630b4d02560fe807b08f5013e38d813b0b6a17142ef809b0b7e011c0f5804f0392070429e80a104360afc053850d0bce0252027c13b0d0614342f385770b4e17bc370816100f611ec24286cd0866013c2f6837f0c75028614382850392139430a8094813701c42eb813b0c46171c13e8435057e14342bb8492812b169c0b086c28117059c23d407180e2021e00085e080fb165415f4045808a0afa038c4630af1017e2c884fb0b0901463088444804710d401140458e2e143201cc38507f2112a019c11300b21292012c4330775008e0f68636804311ec04a81610405007e11c83e5005e106a00cc22d0a81000600f8023073200842e282890002008c01285dd066201dc00c872d0b7d006600f8023006600842e28289004a1774196844f07da0b3400c859f02fa142c2868601024201241e18045087600e438c404580460c9401085c500020a2421380250bba0d3400f803307fe16d400c859f02fa142c30081210a1a012425e832d089e0ff41ae83ed066201dc166813b07960f0c0b28045014a029c242847d08f612e407180f301e20e040cd85290dce101c2ab4045884e086c10b841d00730f440224033804217141448023064a007c21f8001006616fc01c81530e8500e601085c5006616fc0f582890002008c01281f30bb900ce01085c5003e09842e381f1087609d42cf84270512000432b850b0c02048414e81df0072115a010c01f00460c9421f80210b3e1d0c01982770b6900ce01285dd000204ec00f843f00460c9401087430b3e00cc02885bf02c619d42e3844f07fa18d4383839f04f604d2028c0210b3e007c00c802280671774000813b003e09d413385bf0b8e058c33a40218046007c21f8033073a00cc01280210b7e000409880850ca6171c0b1810f04f60932019c025004216fc0008131010a194c2e38023003e02f422680a10661008600f8023004216d4139839907fd0086000813101de007c0118021076616ac0e28159058a14340248399076616ac22783ed065a0b341ef83c68043177400f8023004200041368261057e171c285843b021604842ed842308ae0e7c1a080b901d20dbc1cc832d05ba0be2012c467003d008e2eb801f08ce01c200fc001003e177409d85df004a16fc01185b500660afc19d80b105e100ce00085df004a16fc01185b5003e177414181bd05e100962ef8001003e177409d8033004a17141448107067600c605685b4804b00942da85df003e17740198031067602b2018c025015216d2012c5df0002007c2ee813b085e008425a802b0b0216ac289822b004a01f416040258002177c00f85dd085e00ac0a685aa803f00042ef801f0b7e008c2da8047085e009401880d50b3e0c0c2e380b103da017a018c0250002177c00f85bf004616d402380210066123c087859f062a0e5c18185c70c3a19d4274812702421a1c1df40258002177c00f85bf004616d4141828d0516171c181859f026202140128031058a1c7c057850c806316ac00080230b6a167c0ee802107ca0c540428131008e10bc05e8451056e179402a8059006216042c6860f09c20dc41f68415080a114c1cf83bf02aa0144205403189e6084c10181fd01ee03c40b381ef06f214d418740258b7e000424781930b020462011c1db0049007e2ef8021006610bc000808b0b6a007c2e28289004616ac36c859f02621adc15f83ed0a160c541f281dd024210542028044804717142138289011616d401983b5064a177c00080bd056e05c411e869b0b8e07c40558590803f022c2da8021003e16ac1158086803f00cc04d85df0066022c2da80a90062171c01083b5064a10bc17580010cae142c28681210aee183c36786e90716148c28e84230dea007c2e981cb07520d6200fc5df0002195c28685770c1e0e2c37486cf05ee135c291850f099e142c09084ff085e0f7c37a801f004501162118454806300cc04585b50152177c0108001017a097421481e9076603bc15f850d0aee138418a83ed0a3e078c0d58031008a104417940a984f60a0c046c2a70b8d022e2ef80210066000425a85750242022c2e28289084e041c2e9812702620e7c2cf83150e45022e2ef84b50b02144c0198001011602fc15f408b8bbe12d42c085130066008421780010506171c04585ab04561b642cf813100fa0b12045c1c50e120b1401a81270262167c04f839704be0412043c3e502d101f60df83e5030500ce2eb803300e315e400040338bae177c01985bf0002011c060808d0e1610bc03884370b3e01f415f82bd0ae204ac09c85c70a42022a03ec001011a011c28683730ca901c60008047018216ac046870b0b6a07742178283051a0a2c2e3807d0b3e01c41318043080101f604681310c520e242c0851309e6084c16281d7040901c613d828305be171a019c5d700420c542ef821f066e01c404385c5015201f401985c703e216ac2da81dd00420f940008437084e10bc05a850b0a1a0ce430084ff0aee05e41bb8385051e1bba05ac1f1000210bc29b82bf0cca04e404585e50b1a06bc281824480fb109c000842f020e12d439481c1072216042bd8513082602d41bb831d0c5a1a4c03e8144815300042e284270151) (ReplayFast.packedGroup 6 0x6b62d885b4808301042da41ab83b216d20d4c1ab0b69069e0d485b48087010c2da41a5834a16d20cec25d0b6906560ee85b4832709bc2da418984c616d20c1c2710b69060613485b482f719ac2da41798a3e16d2001c167000505d613985b482e7132c2da411d870604720b4c0e102c317c4050837502ad03860f580e082af17ac2bd84e909fe18040f5842f052211dc2f4829d06fe141a0aac45b0be105460e28513058a04bc36482bd09e605440f284a482a707c414884dc829b1ba4320414583c216d2096c2590b6904961c186ac823b05f4285850d0c0215dc0b9403f807e125c29440ef870603ba08ac2b1044103be09b863a819304bc09e849a81570d5c2cd40a7803a1712039c12d052e029c08a83a50239013604e823909d900de21884330a4500b601d803703e202aa014c2350b5500762d5804d005200742eb873f0b361d14150822f0059007600e8067821e177a00ec01d0b7e16ac02680c90052019c39f827b05420a9414d80f10b6a08bc03983830b3e053c077818280e701542e381ed0bc210bc02384770aea13fc0908073048a017422a83eb09b5019e2df8325008e08bc2cd83f5024a019c2e381ed086a05142a9855b0b32189c279857b0402112403d83610e7a12720a2c5bf02c608bc1e283db030504962cd834d01e1007602685ab003a0b1c11a40c98b5601340ce85ab045e0492026c5cd0052166c000800b0bc100a62d580290b9a00042f08233019217440178189009a1362064c5ab01920cdc17486fd005204e62e6813580021c72064c7550bb5004e2f88013072900a611980c9030200a41508618804b0e0c22540218aee00840124131812a0fbc2f380490aee07ec1e486b10149042e1fa810a8257057c0bd410b82c60252040c10b09410086040802081c30e0c07040f3808e022c0f7862700de07f203cc0db00f203ca094c2db0a32148a08cc09d0419041e083833c822310ac08840af886a02ba02ec43b00b901ce21d8072822b109c1ad40d987ca0362046c427011902c621380b0821f11a4043410b862e1772083c3af0bb903c623685dc810f118404340d983ce0362043c0870b9903be20781ac814307b421a804708ee013c07085750c0213fc09080a081d70f942e740e983e21c4206cc23b0b9d03561408129057d032611d82c90c060672061c30301d5030618283090659004e21d8012817f0dec23b40bb850209fc1d884768173022c29140b583da092a059c5e502fe1202058c43b0c8502be123852f088900e603d84ea804b1b8401c80250a4502b60238740815710ec12384dd01b2036c2b240a384220fd4259406d8b46055c2c3401380ba004c26e824708aa0fac0368002814301740098291053a137422a806b0ad902561138418811b10ec33b407d8c2a187a039c295048e045422b4061826e0b1202ec293048a06ec22a404587c6158a019c27d0cf1008e0ac83f50d0a143402483ca803b08a41104017850e19c2007c09502c21b1a005c4610b56002c2ef807d002e16fc00784630bba04ec00e85c7060601142cf400f88a202342ef800b0b5601f400b85bf041e114423185dd004602141c18717009e143416281b3001e160412181fd09e207540b780330aa1003e0d9808509e6084c101816f0aa2003c02c81130d85008e23185dd0ea6002c2d5807d08c6167c18185c7050209fc2ef84350bba005c2df83370046022403d805d08f61be202ec07b011207b40238071032a15d42c0857f09fe144c2a782c50bca018429882f50ac2000c1254023866e0a0413f85df086a177400585ab00fa005c2df804700e206541ca804f091213c42f583750bca12c42bd805d018a1be40118073064501f603e8451011b04ec38e407d8b8a177c2d5800b00fa02342df801d02a60bc2046c5c50bbe01c42eb82bf0a16143430084ff097a15dc23185dd03ba023403885d7032a01dc2d885c7086a07c4123824500da1bac2cf83830b7a020c225821907d206dc001408d8dd6167c1c180f7089600d41f681a680fb17142ef84630bba002c04685bf04fa171c03e800b04fa171c2f784f10bd60754287857b058a139402c816f064101f60428320808b02141c18044803b07b421a82bf0a16143427f85e70aee0914123839508ee11141f4806d06c602242844017876608ac138820b0b3e01dc098822504420494051827b003a005c03e80c4811b09ec13e808c809702142f7402784fa1724304817c8017002c2d5802708c2177c2cf81310b6a083c22882b70e3a0e0c02585bf010a1c5c022850d058a07240e0804f094a044c2a884bf03aa17ac2bf8714809f11dc30a839480970ecc115827905560882013c5ab08c2171400585b50bbe1c6c2cf83f50706112c2c0851302fa09f42e381310c7607040e486a3009614b413d84810afe153c2bd8599042606fc05e802706ae0d342ed804f068202ec12a404f873e11741de830b0626105417d8402804f0f6c1f283c3078a1744169819b08f601e407b400b88c2002c03885d7073602ca005c04f0b5616d42ef80270b7e058c1fa80710bae083c228871b0276028405584ef0bd617cc287857b0d060afc22286e1089607240e084a5083a10cc1bf81170796148c166851906ae0cbc16d8077001616ea055c16307ea01c42eb8517040615ec03b85990d7502a62e3843509be17c2052c5230866))) (q (ReplayFast.packedGroup 6 0xeb2010c10d0b7e05c4053809700d6144413e84e68033166c0ca8351002b174401783e50309004615c80b2801b021c07e800c801f158407a400b80be002a006c0c701f1002e2d585df001603c42e6800f001a07141fa80ee801b001407885bf027602f400881070b8e17242c085130a4a0354331800d07be0052006c49b092a17242c0821307060fbc1f9864101ba03d40068550802b04ec1c185c90b02084c03c85130cc6149406a848107b216b42e44011818a045a007c00b0b9a03c409d8071001e00ac0e2815907ea1a14011863b0a1a0dfc2698049006e0684022851900220b6a007c0710bae001401885be801716ac2ef859b0016003c00c809d0e6d003e00585cd003203c408681c507ea003c01985c6801f07141fa80ef064a171400785810a2615a413d8118801f0fd40ac81c50dc21b4c37982530a1a134c02481a1008a0f2c00881288017173400c80f1001e02ec07885bf02ba002c2e381ed086a18740aa84e90bd60dfc1ba84ff0a1e15ec08486c90cc60532005c0f10042002c1ef838302ba02541f783f3002a15d42c0851309e61b240be80610c36047c0e1841d083e1204291811302360d9a00ac15d012a0fcc1f7813707061b44360844709e217ac26081d50a1e1b240be806103861904089855101ea005401f402187be042a005c0fd0016021c063824f0086021417c400f801e16fa00cc5ab00ca173401080f10bbe175c00c812700a60dec2df80bb02ba07642e38069018d01962ef85cd0042049c2eb80f100a6003c08685be80a707141fa872a8043045400e81150b9a175c07880210b7e177c00cc10d038a0dec27a859b0b02144c15e827b00320332010c1150b9a175c07885df02ba0dec02981c507ea13d401085810a1a138c0a882bd0372067a029c3510ba205741bd81550b8e002c0298065026e01a6049810503c20ab426284f10a1a0b5416c81c3039607540eb406580ca006c0d7804100d1045608a85cd0b56175c07885df0b8a0dec08681c507ea13d42c180ef0b02144c15e827b0b8e0466040824c822b03c42e685bf0bbe16ac007c5c50d5217ac287857b0d92003a088c1810051043600f859a8037021c00d410780160aca062c19d018904160ae86a48203027c10640bb8b7e014e002859a803702ec00d805281f3041405d801b02010396287857b00c205f40e484e4818f031c0728053010e02ea076c10501f204e407640438112010c082410384f60aca00dc01b00cb021c032824e8203010402940ff866a0c1c08240fb8b3601c42e640c181821a5a07cc1010b3d039e081859e81cb05042cf40e38286167a020c0410b3d034e07f859e8193053c2cf40c78292167a05fc14b0b3d0296135859e813302642cf40438086167a044c39b0b3d0216073859e80f703ec2cf406581ca167a027c0f90b3d006e15785e080170aac2f0400382c6000a002c10f0bbe04d4005801b0b3e02141c1804f0009002e09a813b0bbe00042f0800b038a1a14328813f0a1a022403d83f907e215dc052401b882e04d409d85df00021784032800a801f1ba435180be800b04ec00085e10016011c00d850d09ee1a0c30b852503860014091800f094a127c2c084f102d612e436881d5043a038c2a840058036143430b8683095a04ec00085e1000a002a05fc6f30da207a2047c08f00fe17b2009c12109fe07b402380128177034c2f040b3843206c406440878312167a040c25f0b3d00fe36786e90de600fa007c00f0165019630e85eb0af6143c37486c901760afa019c5cd0b06171200fc081003e08dc0c985cd0066041c38e4033806604642eb40338066007c11b808680bf11842f04033803e08dc0c985e10e36017c0e680330b8e06742ef801f046e064c2f085cd0c8e02042e2840d06da09ec08e84288067177c00f8237032617842e68647010200cc2e2405f803e08dc2e6808100be041c078405f803e08dc0c985e100be09340bc81a900ca073a02fc01f046e064c2f085cd0c8e02042e285c7006611842ef4033806613dc2bb827d03e210d405f805e803f007c0f285cc803f082c04e85d70002178406385ab003e1744173835103bd031e14f859f02e6082c04e85d70102074c00085e10bbe17142e381f104fa10d40bb805f8222017c18d82e1018d041e0c1819d02ea167c0bb85c6818f041c2ed408182f6056c0fb84fd0bbe04342e387370132167c04e85d70712064c2f0848d045a04542bd8413013a175c03b822d0b261a542ed82e9018e0c6c1a3832b010217420adc737013a175c116815a820b04142cf41e98d96070c3204117822e171a0f2c181040d02a62df848f036a167c0f1825b0151078e2e285bf091e03840b0c59f02c2105a0f0c09307121c5a09cc3930b3d03c6078813883bf041c23840218bce008209fc13f058a10740ff41dd808e109c2db413f827e188204fc09f0b3d064e00085cc8323064c2cf40b5832202d2007c00f0901076e04581da800f07ac00341778bbe045e01385c4818b08f41034005822e044c062855102ee001203ec287050a07ac2f2807d09c9076e37c86f3006d076605f86150c39075e1ea817c814b11ec052401b810a006a037c06f0931074e0ce820683a304dc1c1848302f9030e06185b4803f007c2da41bd8a7e16d20ddc1d10b6906de18c85b4836715242da41a3834616d20d7c1d30b69) (q (ReplayFast.packedGroup 6 0x54c04680b1048e101c06d8003002a14ca009c0050326001c09681ab034a00641b581cc801700342df80090bbe03c400286ed0b0213cc025859b0326002c0a385aa801f0d2c2ed400d800a064c2e28011000e00140c98111001203c400685c7067e117c2e4400d800e0434078874f000a064c003800901e20e0c0a2842f001a15d422183ed02f1003617580050326001c078811102d60514086834d07be109c300855d043a1614172851b02f211d41f6815f099a04aa004c005032611a42ef80130012001c00d801702f6003c2df815d02aa171c00b8007001a0fb400f400f8036001c009817b0b7e05741ef800f0129007e003817b01e2001405481cd0019003e003801302f616fc078837f06ea006c0028423085e00241f683ef001e00342e3400f8a4605fc274812109fe0bdc26b847f000203c4003800503da0174056801f069a1262006c29b001a0644007814504a201ec0d3401b803a004e2ef85c501e200140038009004204442df84290b8e0a440b480a106ea055c00980390aea076a007c01b0086003a010c5df002e001c0c88021020216fa010c0f1000a001c0ae81610b8900360c880e3019206ec068800d034d0026004859a803f01d405a40098012001c0c880bf046206cc00b80fd0041002600f859b002e03f405f8007032204342ef85c50b7e008c00485ab0ba206f413d80250b8e009c1b880fe804f0f740f580f1000a10bc21184770c5a15d42bd84ff02421664123865b064e198403a8478804b03f405f81910036034409c8041039a06da011c0f1000a001c0f14021828a0b2c15082a3008203b200fc59b0c16005e2eb8001800a00042e68011002e19740784017802e0014000801f0b99005e192801701e1007e003801f0b7e123c078837b000a10bc1a284470bb6160427986a90b8a08c40fc80b70b8e175403b8093017e033a00dc0e7010a030a00ac3f300290066003832d01820c1c0d440178bae19742d580050002175c1a885d101b21732004c5ab0016166c05f8008802b0e2c16783cd0891001e078800500ce10bc00a8383014600140338015096a16041098575024213fc00b859b069a0e0c09980010b9a001c0538427003200a412b85c7052201e4193802d01ee020c23e806f01d1006600b865c802b001403380170b3600042e68007014a006400a85d7013e199c2e28159000a10bc1fa82110c0e159c2a9855b0b32102420381c700e615ec24384430da60dfc29440158032001400a80668033001c00280010b9a02940144017821e177c00b8007000a00042e685ab021e177c0f383f5046e02442ac80eb0ba1001e0338007002f0da40024015885e0dec051401188d2177a003c5bf021e177c0028007014d003602782508017166c11d85aa800b1194002400981fa13b2002c5cd001203c400580050ba202ac2e8835100b6175a002c05f001a03c4002800b002a0bac09b81710b3603ec05385df07ea00941c180ef002203942c081c10392171c2cc85130426167400b827b0902146400c80f501ae095200cc03b007a066c16d83ca802b0024005802f07ca08e40c34009800a002c078810f02e2177c00480a6801b017c002800b02e203c42e685df014e0fd4004800d01f6166c2eb813b013e00442e380810419004613e843500a1003607880050b9a002c2ef8171014e002404c800d0576004402680d30661004600285cd001605c405380f100120aec04085c704fa07c421a83f50bd215d427f82450af616642e88011032e1bfa008c171014e002415d80810b8e09f40f8843507ea17a42ba84ff048a063c0c6857b0b32160428980af0afe0b0409e812f09021bfc0b2819908f6037c320837f061a0b3c180400d8b9a177c0b880a70012026432385d706f6003404085c706a2174401783e50022122c0df818a8023191c34f400d8bbe05c405382bb001316fc04d81eb0bd605b4287857b06fe0dd43748252800b017c2ef85cd001203c4005819500e2175c00281710b7e029c01880270b8e040c0ce81ad00ee068c01a81d08013177c2e6800b01e205c42cd810d014e16fc0f580470032175c004801507de0fcc1e081fb09d213c42f5860103aa143c2bd86a30da214a410a86cb0976004415f827d09ca171c02c800d07060b5c0b7401587b6006c2cd80150ba1006e08685bf008e05c405381eb00420dfc1c18375005607ec2f585e70af61ba400d4021821a16fc0b880a703d6112c011868e80130064004859b00ae174200ac02f055100360068089001f04e417c4009802a0fcc1f7810d0b7e011c0b880a703d6003c1c183750882148c004801b0aea160427980f30b4d00261f983ef008e07ac2f381310bde002405c401b842a05c428684f70d96004415f84e504fa015400d85c6801f00541f983ef021a16fc0b880a7006615d42c0857f0c02144c27982130a9e169c2f78167004204dc030817d011e01f41888059001d00ce1f983ef014e1b440198037011e1c5a01bc6d108fe151c286854d0d461b2c0be84e506220d2c1d68124806711dc2734015821a16fc2cd8195012a00ac0118014805704342df816702e2029c1c1802b0aea160430084f3004217ba015c3830bd2139a011c10d0b7e059c0b880a7089615d42c0857f0c02144c27982130a9e1a8c2f78021026e03bc0be807f00fa022c18880590a8a0d2c09280f506ca) (ReplayFast.packedGroup 3 0x10bae00140c98011000e00140c9800302f616fc00e80f10016166c00485d105ce165c00740098006001c002819302f616fc00e800b0b3603c400486ed0afe153c2c084f302ba0e0c2178063059a004c2ed82e9074601b413d80150366003200ac005032608c40788127077a0c2c17780cb0445004e0038005032605ec2df801d02ba07e4006c3330b8e01dc2ea400b82ba002407881b50009000e00085d70b8a00342df800503260024078800302ba03840084003800a064c23485ab001a16fc0f5800503ba002400080f10bbe10bc376857509fe048400585d107ba004c2e3829100ba)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296096 : (runProg 5 (evenMask 217) (s2296096,get4 s2296096 0) p2296096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2296096 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1313 u30 30) u58 58),(R u120 Z2795 120),(R u1 Z5 1)⟩,⟨Z450,Z1556,Z3325,Z450⟩,⟨Z699,Z1931,Z3591,Z699⟩,⟨(R (R Z1017 u82 82) u83 83),Z2344,Z3879,(R (R Z1017 u82 82) u83 83)⟩⟩,⟨⟨Z156,(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z156⟩,⟨(R (R Z487 u66 66) u73 73),Z1584,Z3390,(R (R Z487 u66 66) u73 73)⟩,⟨(R u71 Z742 71),(R u57 Z2076 57),Z3663,(R u71 Z742 71)⟩,⟨(R Z1102 u30 30),Z2385,Z3981,(R Z1102 u30 30)⟩⟩,⟨⟨Z287,Z1461,Z3166,Z287⟩,⟨(R u44 Z553 44),(R (R Z1630 u30 30) u64 64),Z3455,(R u44 Z553 44)⟩,⟨Z785,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3746,Z785⟩,⟨Z1184,(R u50 Z2554 50),Z4032,Z1184⟩⟩,⟨⟨(R u7 Z344 7),Z1533,(R u128 (R u120 Z3292 120) 128),(R u7 Z344 7)⟩,⟨(R Z621 u5 5),Z1765,Z3531,(R Z621 u5 5)⟩,⟨Z881,(R u37 Z2281 37),Z3810,Z881⟩,⟨(R u120 Z1223 120),(R u51 Z2657 51),(R (R Z4166 u60 60) u124 124),(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1337 u89 89) u122 122),(R u51 Z2824 51),(R u1 Z38 1)⟩,⟨Z454,Z1560,Z3331,Z454⟩,⟨(R u7 Z707 7),(R u101 Z1939 101),Z3613,(R u7 Z707 7)⟩,⟨(R Z1021 u83 83),Z2348,Z3883,(R Z1021 u83 83)⟩⟩,⟨⟨Z184,Z1421,(R u57 (R u51 Z3013 51) 57),Z184⟩,⟨Z503,Z1591,Z3425,Z503⟩,⟨Z761,(R u44 Z2132 44),Z3670,Z761⟩,⟨(R Z1126 u85 85),Z2401,Z3992,(R Z1126 u85 85)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1471 u30 30),(R (R Z3183 u30 30) u58 58),(R u7 Z305 7)⟩,⟨Z575,(R u128 Z1641 128),Z3469,Z575⟩,⟨Z795,(R u44 Z2227 44),Z3756,Z795⟩,⟨Z1196,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z4067,Z1196⟩⟩,⟨⟨Z386,Z1537,(R u128 (R u120 Z3305 120) 128),Z386⟩,⟨(R (R Z646 u69 69) u73 73),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3563,(R (R Z646 u69 69) u73 73)⟩,⟨(R u51 Z924 51),(R u101 Z2304 101),Z3835,(R u51 Z924 51)⟩,⟨(R u120 Z1227 120),(R u37 Z2710 37),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1355,(R u128 (R u120 Z2903 120) 128),(R u1 Z42 1)⟩,⟨Z458,Z1566,Z3339,Z458⟩,⟨(R u7 Z716 7),Z2029,Z3617,(R u7 Z716 7)⟩,⟨(R (R Z1046 u5 5) u17 17),Z2361,Z3941,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1426,(R u57 Z3110 57),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z515 u3 3),Z1597,Z3437,(R Z515 u3 3)⟩,⟨Z770,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3701,Z770⟩,⟨(R u7 Z1135 7),(R Z2432 u103 103),Z4005,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1497 u85 85) u125 125),Z3211,(R u71 Z330 71)⟩,⟨(R Z596 u108 108),(R u50 Z1726 50),Z3515,(R Z596 u108 108)⟩,⟨Z802,(R u44 Z2234 44),Z3763,Z802⟩,⟨Z1210,(R u51 Z2601 51),(R (R Z4111 u60 60) u124 124),Z1210⟩⟩,⟨⟨(R u1 Z398 1),Z1543,Z3317,(R u1 Z398 1)⟩,⟨(R Z673 u30 30),(R Z1869 u108 108),Z3569,(R Z673 u30 30)⟩,⟨Z970,Z2329,Z3866,Z970⟩,⟨(R u57 Z1248 57),Z2762,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨Z152,(R Z1363 u28 28),(R u57 Z2922 57),Z152⟩,⟨Z478,Z1579,Z3382,Z478⟩,⟨(R u7 Z723 7),(R u120 Z2056 120),Z3635,(R u7 Z723 7)⟩,⟨Z1082,Z2372,Z3953,Z1082⟩⟩,⟨⟨Z262,Z1434,(R u57 Z3117 57),Z262⟩,⟨Z538,Z1614,Z3446,Z538⟩,⟨Z775,(R u44 Z2174 44),Z3713,Z775⟩,⟨(R u7 Z1143 7),(R u44 Z2442 44),Z4019,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z337 7),Z1528,(R Z3235 u64 64),(R u7 Z337 7)⟩,⟨Z602,(R u50 Z1732 50),Z3525,Z602⟩,⟨(R u50 Z877 50),(R (R u44 Z2244 44) u60 60),Z3780,(R u50 Z877 50)⟩,⟨Z1219,(R u51 (R Z2620 u49 49) 51),Z4138,Z1219⟩⟩,⟨⟨Z441,Z1550,Z3321,Z441⟩,⟨Z680,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3575,Z680⟩,⟨(R Z992 u28 28),Z2339,Z3875,(R Z992 u28 28)⟩,⟨(R (R Z1309 u28 28) u30 30),Z2773,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2804 u114 114) u117 117),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z451,Z1557,Z3326,Z451⟩,⟨Z701,(R u101 Z1936 101),Z3596,Z701⟩,⟨(R (R Z1018 u82 82) u83 83),Z2345,Z3880,(R (R Z1018 u82 82) u83 83)⟩⟩,⟨⟨Z159,(R (R Z1390 u89 89) u123 123),(R u57 (R u51 Z3010 51) 57),Z159⟩,⟨Z493,Z1585,Z3395,Z493⟩,⟨(R u71 Z745 71),(R Z2086 u33 33),Z3665,(R u71 Z745 71)⟩,⟨(R (R Z1123 u82 82) u85 85),Z2388,Z3984,(R (R Z1123 u82 82) u85 85)⟩⟩,⟨⟨Z293,Z1467,(R (R Z3179 u58 58) u64 64),Z293⟩,⟨(R u44 Z559 44),(R (R Z1631 u28 28) u64 64),Z3456,(R u44 Z559 44)⟩,⟨Z787,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3752,Z787⟩,⟨Z1187,(R (R u50 (R Z2562 u49 49) 50) u58 58),Z4041,Z1187⟩⟩,⟨⟨Z360,Z1534,(R u128 (R u120 Z3298 120) 128),Z360⟩,⟨(R Z625 u5 5),(R u51 Z1773 51),Z3534,(R Z625 u5 5)⟩,⟨(R u50 Z882 50),(R u37 Z2285 37),Z3823,(R u50 Z882 50)⟩,⟨(R u120 Z1224 120),(R u50 Z2663 50),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z2858 u103 103) u115 115) u117 117),(R u1 Z39 1)⟩,⟨Z455,Z1562,Z3333,Z455⟩,⟨(R u7 Z710 7),Z2011,Z3614,(R u7 Z710 7)⟩,⟨(R Z1022 u82 82),Z2349,Z3884,(R Z1022 u82 82)⟩⟩,⟨⟨Z185,Z1422,(R u57 (R u51 Z3014 51) 57),Z185⟩,⟨Z509,Z1592,Z3427,Z509⟩,⟨Z764,(R Z2142 u58 58),Z3677,Z764⟩,⟨(R (R Z1127 u82 82) u85 85),(R Z2404 u39 39),(R (R Z3996 u60 60) u124 124),(R (R Z1127 u82 82) u85 85)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1472 u30 30),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z577,Z1653,Z3503,Z577⟩,⟨Z796,(R u44 Z2228 44),Z3757,Z796⟩,⟨Z1199,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z4070,Z1199⟩⟩,⟨⟨(R u1 Z389 1),Z1538,(R u128 Z3306 128),(R u1 Z389 1)⟩,⟨(R (R Z647 u69 69) u73 73),Z1818,Z3564,(R (R Z647 u69 69) u73 73)⟩,⟨(R u51 Z926 51),(R u101 Z2311 101),Z3841,(R u51 Z926 51)⟩,⟨(R u57 Z1239 57),(R u37 Z2716 37),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1358,(R u128 (R u120 Z2905 120) 128),(R u1 Z43 1)⟩,⟨Z459,Z1568,Z3341,Z459⟩,⟨(R u7 Z719 7),(R (R Z2034 u39 39) u56 56),Z3619,(R u7 Z719 7)⟩,⟨(R (R Z1049 u5 5) u17 17),Z2362,Z3942,(R (R Z1049 u5 5) u17 17)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1428,(R u57 Z3111 57),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z519 u3 3),Z1598,Z3439,(R Z519 u3 3)⟩,⟨Z771,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3703,Z771⟩,⟨(R u7 Z1137 7),(R Z2433 u103 103),Z4008,(R u7 Z1137 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1498 u85 85) u89 89) u125 125),(R Z3232 u64 64),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z597 u108 108),(R u50 Z1728 50),Z3517,(R Z597 u108 108)⟩,⟨Z803,(R u44 Z2236 44),Z3775,Z803⟩,⟨(R u120 Z1212 120),(R u51 (R Z2615 u49 49) 51),Z4112,(R u120 Z1212 120)⟩⟩,⟨⟨(R u1 Z402 1),Z1544,Z3318,(R u1 Z402 1)⟩,⟨(R Z675 u30 30),(R Z1870 u108 108),Z3570,(R Z675 u30 30)⟩,⟨Z971,Z2330,Z3868,Z971⟩,⟨(R u57 Z1251 57),(R u50 Z2770 50),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨Z153,(R Z1364 u28 28),(R u57 Z2924 57),Z153⟩,⟨Z479,Z1580,Z3384,Z479⟩,⟨(R u7 Z725 7),(R u57 Z2067 57),Z3644,(R u7 Z725 7)⟩,⟨Z1088,Z2373,(R (R Z3957 u60 60) u124 124),Z1088⟩⟩,⟨⟨Z264,Z1437,(R u57 Z3118 57),Z264⟩,⟨(R (R Z540 u67 67) u73 73),(R (R Z1627 u28 28) u30 30),Z3449,(R (R Z540 u67 67) u73 73)⟩,⟨Z777,Z2196,Z3716,Z777⟩,⟨(R u7 Z1145 7),(R u44 Z2448 44),Z4022,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1529,(R Z3236 u64 64),(R u7 Z339 7)⟩,⟨Z605,(R Z1734 u33 33),Z3527,Z605⟩,⟨Z878,(R (R u44 Z2248 44) u60 60),Z3783,Z878⟩,⟨Z1220,Z2647,(R (R Z4144 u60 60) u124 124),Z1220⟩⟩,⟨⟨Z443,Z1553,Z3322,Z443⟩,⟨Z683,Z1905,Z3577,Z683⟩,⟨(R Z994 u28 28),Z2341,Z3876,(R Z994 u28 28)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2777 u56 56),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z1335 u82 82) u89 89),Z2806,(R u1 Z36 1)⟩,⟨Z452,Z1558,Z3327,Z452⟩,⟨Z704,(R u101 Z1937 101),Z3610,Z704⟩,⟨(R (R Z1019 u82 82) u83 83),Z2346,Z3881,(R (R Z1019 u82 82) u83 83)⟩⟩,⟨⟨Z160,(R (R (R Z1391 u83 83) u89 89) u123 123),(R u57 Z3011 57),Z160⟩,⟨Z496,Z1586,Z3412,Z496⟩,⟨(R u71 Z748 71),Z2117,Z3666,(R u71 Z748 71)⟩,⟨(R (R Z1124 u82 82) u85 85),Z2392,Z3987,(R (R Z1124 u82 82) u85 85)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1469 u30 30),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z567 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3458,(R Z567 u28 28)⟩,⟨Z790,(R u44 Z2224 44),Z3753,Z790⟩,⟨Z1193,(R (R u50 (R Z2563 u49 49) 50) u58 58),(R (R Z4047 u60 60) u124 124),Z1193⟩⟩,⟨⟨(R u71 Z363 71),Z1535,(R u128 (R u120 Z3299 120) 128),(R u71 Z363 71)⟩,⟨Z628,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3545,Z628⟩,⟨(R u50 Z883 50),(R u37 Z2291 37),Z3830,(R u50 Z883 50)⟩,⟨Z1225,(R u120 Z2692 120),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1339 u82 82) u89 89) u122 122),(R u128 (R u120 Z2887 120) 128),(R u1 Z40 1)⟩,⟨Z456,Z1563,Z3335,Z456⟩,⟨(R u7 Z713 7),Z2022,Z3615,(R u7 Z713 7)⟩,⟨Z1025,Z2351,Z3886,Z1025⟩⟩,⟨⟨Z186,Z1423,(R u57 Z3015 57),Z186⟩,⟨Z512,Z1594,Z3433,Z512⟩,⟨Z765,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3689,Z765⟩,⟨(R Z1128 u82 82),(R Z2408 u39 39),Z3999,(R Z1128 u82 82)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1495 u85 85) u89 89) u125 125),(R u128 Z3200 128),(R u71 Z320 71)⟩,⟨(R Z594 u108 108),Z1712,Z3509,(R Z594 u108 108)⟩,⟨Z797,(R u44 Z2230 44),Z3759,Z797⟩,⟨(R Z1205 u56 56),(R (R u50 Z2567 50) u58 58),(R (R Z4076 u60 60) u124 124),(R Z1205 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),Z1539,(R u128 (R u120 Z3310 120) 128),(R u1 Z392 1)⟩,⟨(R (R Z651 u69 69) u73 73),Z1848,Z3566,(R (R Z651 u69 69) u73 73)⟩,⟨(R u51 Z935 51),(R u101 Z2317 101),Z3854,(R u51 Z935 51)⟩,⟨(R u57 Z1242 57),Z2753,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1361,(R u120 Z2908 120),(R u1 Z44 1)⟩,⟨Z460,Z1569,Z3373,Z460⟩,⟨(R u7 Z720 7),(R u120 Z2054 120),Z3620,(R u7 Z720 7)⟩,⟨Z1076,Z2366,Z3945,Z1076⟩⟩,⟨⟨Z247,Z1431,(R u57 Z3112 57),Z247⟩,⟨Z525,Z1603,Z3443,Z525⟩,⟨Z772,(R (R Z2168 u105 105) u122 122),Z3706,Z772⟩,⟨(R u7 Z1139 7),Z2435,(R (R Z4014 u60 60) u124 124),(R u7 Z1139 7)⟩⟩,⟨⟨Z334,(R (R (R Z1499 u85 85) u89 89) u125 125),(R Z3233 u64 64),Z334⟩,⟨(R Z598 u108 108),(R u50 Z1729 50),Z3519,(R Z598 u108 108)⟩,⟨Z805,(R u44 Z2238 44),Z3776,Z805⟩,⟨Z1213,(R u51 (R Z2616 u49 49) 51),Z4133,Z1213⟩⟩,⟨⟨(R u1 Z405 1),Z1545,Z3319,(R u1 Z405 1)⟩,⟨(R Z676 u30 30),(R u37 Z1885 37),Z3572,(R Z676 u30 30)⟩,⟨Z976,Z2332,Z3873,Z976⟩,⟨(R u57 Z1254 57),(R u50 Z2771 50),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨Z154,(R Z1365 u28 28),(R u57 Z2925 57),Z154⟩,⟨Z482,Z1581,Z3385,Z482⟩,⟨Z728,(R u57 Z2070 57),Z3645,Z728⟩,⟨(R Z1097 u30 30),Z2374,Z3958,(R Z1097 u30 30)⟩⟩,⟨⟨Z267,(R Z1445 u124 124),(R u57 Z3124 57),Z267⟩,⟨Z546,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3452,Z546⟩,⟨Z778,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3727,Z778⟩,⟨(R u7 Z1148 7),(R Z2459 u64 64),Z4027,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1531,(R u128 Z3245 128),(R u7 Z340 7)⟩,⟨Z609,Z1749,Z3528,Z609⟩,⟨(R u50 Z879 50),Z2276,Z3784,(R u50 Z879 50)⟩,⟨(R u120 Z1221 120),(R u51 (R u50 Z2650 50) 51),(R (R Z4150 u60 60) u124 124),(R u120 Z1221 120)⟩⟩,⟨⟨Z444,Z1554,Z3323,Z444⟩,⟨Z685,(R u37 Z1911 37),Z3579,Z685⟩,⟨(R Z995 u28 28),Z2342,Z3877,(R Z995 u28 28)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u120 Z2793 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z1336 u82 82) u89 89) u122 122),(R u51 Z2817 51),(R u1 Z37 1)⟩,⟨Z453,Z1559,Z3328,Z453⟩,⟨Z705,(R u101 Z1938 101),Z3612,Z705⟩,⟨(R (R Z1020 u82 82) u83 83),Z2347,Z3882,(R (R Z1020 u82 82) u83 83)⟩⟩,⟨⟨Z161,(R (R (R Z1393 u83 83) u89 89) u123 123),(R u57 Z3012 57),Z161⟩,⟨Z499,Z1590,Z3424,Z499⟩,⟨Z758,(R u44 Z2130 44),Z3668,Z758⟩,⟨(R (R Z1125 u82 82) u85 85),Z2394,Z3990,(R (R Z1125 u82 82) u85 85)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1470 u30 30),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u7 Z304 7)⟩,⟨Z574,(R u128 Z1636 128),Z3467,Z574⟩,⟨Z791,(R u44 Z2225 44),Z3754,Z791⟩,⟨Z1194,(R u50 (R Z2564 u49 49) 50),(R (R Z4062 u60 60) u124 124),Z1194⟩⟩,⟨⟨(R u71 Z366 71),Z1536,(R u128 (R u120 Z3304 120) 128),(R u71 Z366 71)⟩,⟨Z635,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z3551,Z635⟩,⟨(R u50 Z884 50),Z2299,Z3833,(R u50 Z884 50)⟩,⟨(R u120 Z1226 120),(R u37 Z2703 37),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1341,(R u128 (R u120 Z2896 120) 128),(R u1 Z41 1)⟩,⟨Z457,Z1565,Z3337,Z457⟩,⟨(R u7 Z714 7),Z2026,Z3616,(R u7 Z714 7)⟩,⟨Z1032,Z2356,Z3940,Z1032⟩⟩,⟨⟨Z187,Z1425,(R u57 Z3106 57),Z187⟩,⟨(R Z514 u3 3),Z1595,Z3434,(R Z514 u3 3)⟩,⟨Z768,(R (R Z2165 u105 105) u108 108),Z3699,Z768⟩,⟨(R u7 Z1132 7),Z2414,Z4002,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1496 u89 89) u125 125),(R (R Z3209 u122 122) u125 125),(R u71 Z321 71)⟩,⟨(R Z595 u108 108),(R u50 Z1724 50),Z3510,(R Z595 u108 108)⟩,⟨Z798,(R u44 Z2232 44),Z3762,Z798⟩,⟨Z1209,(R u51 Z2600 51),Z4105,Z1209⟩⟩,⟨⟨(R u1 Z396 1),Z1540,(R u128 (R Z3313 u124 124) 128),(R u1 Z396 1)⟩,⟨Z652,(R Z1866 u108 108),Z3568,Z652⟩,⟨(R (R Z938 u3 3) u17 17),(R (R Z2325 u105 105) u125 125),Z3861,(R (R Z938 u3 3) u17 17)⟩,⟨(R u57 Z1245 57),(R u50 Z2758 50),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨Z141,(R Z1362 u28 28),(R u57 Z2919 57),Z141⟩,⟨Z462,Z1572,Z3380,Z462⟩,⟨(R u7 Z722 7),Z2055,Z3632,(R u7 Z722 7)⟩,⟨Z1077,Z2368,Z3948,Z1077⟩⟩,⟨⟨Z261,Z1432,(R u57 Z3116 57),Z261⟩,⟨Z529,Z1606,Z3445,Z529⟩,⟨Z774,Z2170,Z3710,Z774⟩,⟨(R u7 Z1141 7),(R u44 Z2436 44),Z4017,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z336 7),Z1527,(R Z3234 u64 64),(R u7 Z336 7)⟩,⟨Z599,Z1730,Z3524,Z599⟩,⟨Z875,(R u44 Z2241 44),Z3778,Z875⟩,⟨(R u120 Z1215 120),(R u51 (R Z2618 u49 49) 51),(R (R Z4137 u60 60) u124 124),(R u120 Z1215 120)⟩⟩,⟨⟨Z440,Z1546,Z3320,Z440⟩,⟨(R Z678 u30 30),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3574,(R Z678 u30 30)⟩,⟨Z982,Z2335,Z3874,Z982⟩,⟨Z1288,(R u50 Z2772 50),Z1288,Z1288⟩⟩⟩,⟨⟨⟨Z155,(R Z1366 u28 28),(R u57 Z2928 57),Z155⟩,⟨Z485,Z1582,Z3386,Z485⟩,⟨(R u71 Z740 71),(R u57 Z2074 57),Z3651,(R u71 Z740 71)⟩,⟨(R Z1098 u30 30),Z2382,(R (R Z3977 u60 60) u124 124),(R Z1098 u30 30)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1446 u124 124),Z3158,(R Z270 u5 5)⟩,⟨Z547,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3454,Z547⟩,⟨Z780,(R (R Z2218 u105 105) u108 108),Z3733,Z780⟩,⟨Z1182,(R Z2483 u108 108),(R (R Z4031 u60 60) u124 124),Z1182⟩⟩,⟨⟨(R u7 Z342 7),Z1532,(R (R Z3263 u123 123) u125 125),(R u7 Z342 7)⟩,⟨Z618,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3530,Z618⟩,⟨(R u50 Z880 50),(R u37 Z2278 37),Z3789,(R u50 Z880 50)⟩,⟨Z1222,(R u51 (R u50 Z2651 50) 51),(R (R Z4165 u60 60) u124 124),Z1222⟩⟩,⟨⟨Z446,Z1555,Z3324,Z446⟩,⟨Z694,(R u37 Z1913 37),Z3589,Z694⟩,⟨(R Z996 u28 28),Z2343,Z3878,(R Z996 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u120 Z2794 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2296096 ok2296096)
