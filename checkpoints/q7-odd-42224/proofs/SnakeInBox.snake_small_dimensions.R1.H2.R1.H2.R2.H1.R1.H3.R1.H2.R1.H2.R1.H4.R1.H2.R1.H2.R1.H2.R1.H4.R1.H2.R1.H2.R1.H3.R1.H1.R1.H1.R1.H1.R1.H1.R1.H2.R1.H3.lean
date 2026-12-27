import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2369179 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 139101174472861) (lf 137454121795762) (lf 15436906596)) (node (lf 1261025489527668744) (lf 1695949) (lf 3490073) (lf 1261025489527668744)) (node (lf 99517413531813) (lf 1558297154291458074) (lf 3416479) (lf 99517413531813)) (node (lf 35737416622121) (lf 1603340847750348836) (lf 138550008840236) (lf 35737416622121))) (node (node (lf 1122313) (lf 17114325179) (lf 141304224522429) (lf 1122313)) (node (lf 10478164982626875768844) (lf 14832771277) (lf 3359035) (lf 10478164982626875768844)) (node (lf 15503515811) (lf 123709890978005) (lf 11543085080) (lf 15503515811)) (node (lf 11879686289) (lf 1630363545496281130) (lf 12482895930) (lf 11879686289))) (node (node (lf 385041) (lf 1630403) (lf 141304359002305) (lf 385041)) (node (lf 35736342700049) (lf 14027432137) (lf 3244363) (lf 35736342700049)) (node (lf 58827831877675) (lf 8265136760400524181660) (lf 102265050841116) (lf 58827831877675)) (node (lf 103915996995749) (lf 16980484331) (lf 15033172035) (lf 103915996995749))) (node (node (lf 1220629) (lf 8412634141899923931268) (lf 3416479) (lf 1220629)) (node (lf 11476983971) (lf 121510330785941) (lf 3490145) (lf 11476983971)) (node (lf 6936768500368374268044) (lf 123710025212113) (lf 13892911144) (lf 6936768500368374268044)) (node (lf 172627486793754) (lf 17114718383) (lf 15301640271) (lf 172627486793754)))) (node (node (node (lf 13020446852) (lf 7084401006900703232156) (lf 16980598971) (lf 2080998)) (node (lf 1261025489527668744) (lf 1794255) (lf 3424547) (lf 1261025489527668744)) (node (lf 125905424130181) (lf 14832853147) (lf 3383707) (lf 125905424130181)) (node (lf 35737416572945) (lf 1062975421309026468) (lf 13087703092) (lf 35737416572945))) (node (node (lf 92918464454789) (lf 175926223028272) (lf 1139548160517701820) (lf 92918464454789)) (node (lf 8117288054694580748428) (lf 13758931085) (lf 3375425) (lf 8117288054694580748428)) (node (lf 3288670245) (lf 139103053766813) (lf 1597464) (lf 3288670245)) (node (lf 12953460881) (lf 16040943843) (lf 15436562490) (lf 12953460881))) (node (node (lf 1433745) (lf 55531042054213) (lf 17249050849) (lf 1433745)) (node (lf 123705863938193) (lf 123709085524113) (lf 3211601) (lf 123705863938193)) (node (lf 837765199746654370) (lf 1826911) (lf 116558702215196) (lf 837765199746654370)) (node (lf 828761849185206420) (lf 15906676909) (lf 1884355) (lf 828761849185206420))) (node (node (lf 46731190542357) (lf 5436416069) (lf 3178765) (lf 46731190542357)) (node (lf 24741763391523) (lf 972894631594852500) (lf 3309929) (lf 24741763391523)) (node (lf 4228243499) (lf 9445746397716005126304) (lf 15436415016) (lf 4228243499)) (node (lf 9224227824150620029098) (lf 16040960177) (lf 16913129596) (lf 9224227824150620029098)))) (node (node (node (lf 11074084997) (lf 35738356244527) (lf 16846250171) (lf 11074084997)) (node (lf 50031738724379) (lf 1053962173398220994) (lf 3522861) (lf 50031738724379)) (node (lf 125906229436549) (lf 68725987057755) (lf 12482723847) (lf 125906229436549)) (node (lf 11879702701) (lf 127008761233574) (lf 116560312827956) (lf 11879702701))) (node (node (lf 109960827576452) (lf 175926222913568) (lf 1153061709118554334) (lf 109960827576452)) (node (lf 4228112411) (lf 909391) (lf 3522881) (lf 4228112411)) (node (lf 828759099802173604) (lf 139103322218701) (lf 15033171992) (lf 828759099802173604)) (node (lf 12148170915) (lf 9224444023324234498218) (lf 116561118134336) (lf 12148170915))) (node (node (lf 5436219409) (lf 125907840344261) (lf 1157564759124213952) (lf 5436219409)) (node (lf 123156108116112) (lf 1745107) (lf 3539285) (lf 123156108116112)) (node (lf 26941055131661) (lf 17114603743) (lf 138548935098396) (lf 26941055131661)) (node (lf 1564839) (lf 139104127590605) (lf 116561655005256) (lf 1564839))) (node (node (lf 46732801187861) (lf 119311039013061) (lf 3211535) (lf 46732801187861)) (node (lf 55528894308389) (lf 1827015) (lf 3285391) (lf 55528894308389)) (node (lf 16040468655) (lf 15772459235) (lf 105564659515436) (lf 16040468655)) (node (lf 103916399665325) (lf 140753461969072) (lf 125358553464916) (lf 103916399665325)))) (node (node (node (lf 13221666949) (lf 12953575599) (lf 25502392428) (lf 13221666949)) (node (lf 1286173) (lf 7315497029) (lf 3424565) (lf 1286173)) (node (lf 11342766243) (lf 53332555767837) (lf 15301640199) (lf 11342766243)) (node (lf 97318390276241) (lf 6778593321) (lf 138550545711156) (lf 97318390276241))) (node (node (lf 9887797112474236461060) (lf 9445602264933595480224) (lf 1153061708313116862) (lf 9887797112474236461060)) (node (lf 53328528793625) (lf 1958095) (lf 3227973) (lf 53328528793625)) (node (lf 828759099802157192) (lf 121510330736797) (lf 2080792) (lf 828759099802157192)) (node (lf 1482805) (lf 68726792429613) (lf 138551351017536) (lf 1482805))) (node (node (lf 11879587985) (lf 125907571875973) (lf 3252619) (lf 11879587985)) (node (lf 11208532131) (lf 186923151433796) (lf 3277151) (lf 11208532131)) (node (lf 11068532857727317475340) (lf 1585320401457348688) (lf 102265856147496) (lf 11068532857727317475340)) (node (lf 12953526441) (lf 201218077605934) (lf 138551887888456) (lf 12953526441))) (node (node (lf 117110136283269) (lf 972891882211819656) (lf 3391763) (lf 117110136283269)) (node (lf 125905424130211) (lf 15101272265) (lf 3187075) (lf 125905424130211)) (node (lf 16040452263) (lf 15772442787) (lf 116559775957036) (lf 16040452263)) (node (lf 106115557138605) (lf 2056371) (lf 125359358771296) (lf 106115557138605))))) (node (node (node (node (lf 1335429) (lf 103915996946589) (lf 17114833147) (lf 138553766936676)) (node (lf 153933775577108) (lf 1679555) (lf 3522841) (lf 153933775577108)) (node (lf 125905692598437) (lf 14967087323) (lf 3441021) (lf 125905692598437)) (node (lf 35737416605737) (lf 129757741859012) (lf 17047060524) (lf 35737416605737))) (node (node (lf 22541666164741) (lf 17114325167) (lf 1153060609606910172) (lf 22541666164741)) (node (lf 103914654638229) (lf 15906513101) (lf 3211583) (lf 103914654638229)) (node (lf 15503581351) (lf 123709890977949) (lf 12080021528) (lf 15503581351)) (node (lf 106114751733905) (lf 16040960235) (lf 13893058618) (lf 106114751733905))) (node (node (lf 253959) (lf 1728707) (lf 17249067233) (lf 253959)) (node (lf 53328528744465) (lf 15101206733) (lf 3293515) (lf 53328528744465)) (node (lf 102816082665643) (lf 9298167940976811344028) (lf 105563585773596) (lf 102816082665643)) (node (lf 103915996881045) (lf 15906726061) (lf 15033983072) (lf 103915996881045))) (node (node (lf 29138736029715) (lf 15503794375) (lf 3449251) (lf 29138736029715)) (node (lf 15235080355) (lf 121510599237829) (lf 3514795) (lf 15235080355)) (node (lf 8707709976289488486540) (lf 123710025212065) (lf 116559507521576) (lf 8707709976289488486540)) (node (lf 172627285327898) (lf 140203773485287) (lf 15302516836) (lf 172627285327898)))) (node (node (node (lf 1409359877) (lf 9298023808194401632412) (lf 17114816747) (lf 17047715964)) (node (lf 1269787) (lf 1794243) (lf 3309863) (lf 1269787)) (node (lf 99517413499013) (lf 9224371956933029675162) (lf 11274616839) (lf 99517413499013)) (node (lf 11215841098488869093392) (lf 129757741613220) (lf 109963242962996) (lf 11215841098488869093392))) (node (node (lf 110512261111941) (lf 175926223028256) (lf 1153060608667254972) (lf 110512261111941)) (node (lf 8117414157133615939732) (lf 15906611405) (lf 3408193) (lf 8117414157133615939732)) (node (lf 2751766537) (lf 123709890928845) (lf 13422362648) (lf 2751766537)) (node (lf 7084346957107568115856) (lf 16846282987) (lf 138550948364346) (lf 7084346957107568115856))) (node (node (lf 13825851536) (lf 46734143692805) (lf 17249050817) (lf 13825851536)) (node (lf 123708011454621) (lf 14027399313) (lf 3391829) (lf 123708011454621)) (node (lf 1053937981860438178) (lf 1576312102422429726) (lf 123155772080156) (lf 1053937981860438178)) (node (lf 846776247694688404) (lf 16980484301) (lf 16913031292) (lf 846776247694688404))) (node (node (lf 29138736029701) (lf 44535120437257) (lf 3195149) (lf 29138736029701)) (node (lf 55528894275619) (lf 990909030104334484) (lf 3359083) (lf 55528894275619)) (node (lf 11879702699) (lf 9445746397715736690848) (lf 138549740404776) (lf 11879702699)) (node (lf 9224227824150620029082) (lf 140753462198480) (lf 2080847) (lf 9224227824150620029082)))) (node (node (node (lf 13221568645) (lf 35738356244511) (lf 16846119099) (lf 13221568645)) (node (lf 120409073885339) (lf 1679437) (lf 3309873) (lf 120409073885339)) (node (lf 6641602578041397330052) (lf 68725718605909) (lf 12885426183) (lf 6641602578041397330052)) (node (lf 106114751783081) (lf 130857387475110) (lf 123157382692916) (lf 106114751783081))) (node (node (lf 1155085) (lf 7121298999747529801888) (lf 1153061709118554302) (lf 1155085)) (node (lf 6375858207) (lf 1712335) (lf 3547567) (lf 6375858207)) (node (lf 792726454291169416) (lf 123709890863261) (lf 15301640216) (lf 792726454291169416)) (node (lf 1532083) (lf 1941613) (lf 123158187999296) (lf 1532083))) (node (node (lf 9731940489) (lf 112713432342661) (lf 3187075) (lf 9731940489)) (node (lf 123158188531868) (lf 14698586323) (lf 3359067) (lf 123158188531868)) (node (lf 59926672416805) (lf 17114587355) (lf 17046929436) (lf 59926672416805)) (node (lf 104465954128038) (lf 139104127590573) (lf 123158724870216) (lf 104465954128038))) (node (node (lf 99516339626117) (lf 972891882211819716) (lf 3244303) (lf 99516339626117)) (node (lf 55528894341157) (lf 122060287918278) (lf 3482023) (lf 55528894341157)) (node (lf 11745452199) (lf 15369789603) (lf 13087637548) (lf 11745452199)) (node (lf 103916399665309) (lf 140753327751344) (lf 15436775508) (lf 103916399665309)))) (node (node (node (lf 13221798021) (lf 17114341567) (lf 25502392412) (lf 13221798021)) (node (lf 51129237069837) (lf 5167947789) (lf 3473717) (lf 51129237069837)) (node (lf 127004935774371) (lf 68725987057693) (lf 1884167) (lf 127004935774371)) (node (lf 11879686313) (lf 598057) (lf 17047126068) (lf 11879686313))) (node (node (lf 95118293082253) (lf 9445602264933327044768) (lf 1148555359906676926) (lf 95118293082253)) (node (lf 35736342732825) (lf 1712209) (lf 3342661) (lf 35736342732825)) (node (lf 1400875) (lf 139103053717661) (lf 92369446043676) (lf 1400875)) (node (lf 20669964324) (lf 68726792233005) (lf 17047224384) (lf 20669964324))) (node (node (lf 14027071633) (lf 125908377247941) (lf 3260675) (lf 14027071633)) (node (lf 11476967587) (lf 186923151433748) (lf 3318163) (lf 11476967587)) (node (lf 11068532859376786243596) (lf 1585320401457348640) (lf 105564391079976) (lf 11068532859376786243596)) (node (lf 106115288703145) (lf 16040943847) (lf 17047289928) (lf 106115288703145))) (node (node (lf 98966516703364) (lf 972891882211803272) (lf 3375385) (lf 98966516703364)) (node (lf 99517413499043) (lf 123709622493385) (lf 3219847) (lf 99517413499043)) (node (lf 1450033) (lf 1876069) (lf 123156845821996) (lf 1450033)) (node (lf 106115557138589) (lf 1859795) (lf 15436873824) (lf 106115557138589))))) (node (node (node (node (lf 1597573) (lf 139100905971885) (lf 16980599019) (lf 17047519332)) (node (lf 153933305774088) (lf 1794253) (lf 3522845) (lf 153933305774088)) (node (lf 99517145063557) (lf 14832853203) (lf 3506557) (lf 99517145063557)) (node (lf 26941055115281) (lf 129757741858980) (lf 102266661453876) (lf 26941055115281))) (node (node (lf 22541666230281) (lf 1144019871287689390) (lf 1153060609606910140) (lf 22541666230281)) (node (lf 121508719763613) (lf 14832738501) (lf 3277119) (lf 121508719763613)) (node (lf 1384489) (lf 139103053766869) (lf 12482723864) (lf 1384489)) (node (lf 12953460905) (lf 16846266603) (lf 123157785346106) (lf 12953460905))) (node (node (lf 385031) (lf 1859779) (lf 17249067201) (lf 385031)) (node (lf 53330676293657) (lf 123709085556881) (lf 3342667) (lf 53330676293657)) (node (lf 102815948431523) (lf 9298167940976811278492) (lf 13087506460) (lf 102815948431523)) (node (lf 846777897163571364) (lf 16980484325) (lf 15302418532) (lf 846777897163571364))) (node (node (lf 46730922074131) (lf 1035941177416278210) (lf 3514795) (lf 46730922074131)) (node (lf 8338730055520019054755) (lf 990910679573217476) (lf 3539297) (lf 8338730055520019054755)) (node (lf 8707709976289488437388) (lf 9445746397716005191888) (lf 123156577386536) (lf 8707709976289488437388)) (node (lf 105016045559987) (lf 140203773452463) (lf 1884239) (lf 105016045559987)))) (node (node (node (lf 4630585349) (lf 9298010295745849426076) (lf 17114816731) (lf 4630585349)) (node (lf 32437673631771) (lf 1925315) (lf 3326247) (lf 32437673631771)) (node (lf 125906229502117) (lf 1810525) (lf 11543085063) (lf 125906229502117)) (node (lf 97318524526761) (lf 130857387704518) (lf 12080242740) (lf 97318524526761))) (node (node (lf 110512261177481) (lf 1441187619047604256) (lf 140204578824415) (lf 110512261177481)) (node (lf 8117414157133615939724) (lf 663631) (lf 3440961) (lf 8117414157133615939724)) (node (lf 3288670217) (lf 139103322218709) (lf 1695768) (lf 3288670217)) (node (lf 1482931) (lf 16040943787) (lf 17047175226) (lf 1482931))) (node (node (lf 1187857) (lf 97926681079912863791333380) (lf 141304224555201) (lf 1187857)) (node (lf 123708011454609) (lf 15101206673) (lf 3424597) (lf 123708011454609)) (node (lf 1053944579064430763) (lf 15101321435) (lf 125354795368476) (lf 1053944579064430763)) (node (lf 846777897163456660) (lf 16980484269) (lf 2080835) (lf 846777897163456660))) (node (node (lf 46730922074117) (lf 4899512329) (lf 3326221) (lf 46730922074117)) (node (lf 29140078370853) (lf 990910679573102740) (lf 3244397) (lf 29140078370853)) (node (lf 11879702695) (lf 9445746396616225063072) (lf 17047027752) (lf 11879702695)) (node (lf 9224218816401005428890) (lf 140753462198448) (lf 2080975) (lf 9224218816401005428890)))) (node (node (node (lf 13221601413) (lf 1432179320012783646) (lf 9372081034554964132026) (lf 13221601413)) (node (lf 12483526811) (lf 5436448837) (lf 3326257) (lf 12483526811)) (node (lf 8412526040113556504708) (lf 51133398294557) (lf 548871) (lf 8412526040113556504708)) (node (lf 11879702697) (lf 827465) (lf 125356405981236) (lf 11879702697))) (node (node (lf 24740957921293) (lf 9445602264933595545776) (lf 1153061709118423230) (lf 24740957921293)) (node (lf 1318945) (lf 1695943) (lf 3178821) (lf 1318945)) (node (lf 828755251310133384) (lf 139103322218653) (lf 1884184) (lf 828755251310133384)) (node (lf 1466531) (lf 68726792478821) (lf 125357211287616) (lf 1466531))) (node (node (lf 11879456905) (lf 125908377215173) (lf 3195139) (lf 11879456905)) (node (lf 1335331) (lf 1794259) (lf 3490139) (lf 1335331)) (node (lf 11068262641749675245580) (lf 1144037465621479630) (lf 94569274638376) (lf 11068262641749675245580)) (node (lf 12953526453) (lf 130307497500845) (lf 125357748158536) (lf 12953526453))) (node (node (lf 117108525670533) (lf 936859236700815496) (lf 3260687) (lf 117108525670533)) (node (lf 95119098552483) (lf 15101272277) (lf 3252619) (lf 95119098552483)) (node (lf 12819226795) (lf 15772475619) (lf 109962706092076) (lf 12819226795)) (node (lf 139100906021045) (lf 2056419) (lf 138552693194836) (lf 139100906021045)))) (node (node (node (lf 73735) (lf 140200686117039) (lf 208915598770268) (lf 73735)) (node (lf 10478164982626875818004) (lf 7315628109) (lf 3506485) (lf 10478164982626875818004)) (node (lf 11745435815) (lf 68725718556749) (lf 2080775) (lf 11745435815)) (node (lf 106114751766673) (lf 197918804475944) (lf 13087752250) (lf 106114751766673))) (node (node (lf 112711552966797) (lf 565315) (lf 17249067261) (lf 112711552966797)) (node (lf 53328528777241) (lf 12396576851988690042896) (lf 3162443) (lf 53328528777241)) (node (lf 32438747504683) (lf 139103053652125) (lf 94568469331996) (lf 32438747504683)) (node (lf 20669964308) (lf 13429720636300764741676) (lf 13423370312) (lf 20669964308))) (node (node (lf 14027202705) (lf 125908377182341) (lf 3293443) (lf 14027202705)) (node (lf 12013838499) (lf 186922681532436) (lf 3408225) (lf 12013838499)) (node (lf 97318390292645) (lf 1585320401457250336) (lf 13087604776) (lf 97318390292645)) (node (lf 1531963) (lf 17114718443) (lf 14228774996) (lf 1531963))) (node (node (lf 116558702747780) (lf 745549) (lf 3408153) (lf 116558702747780)) (node (lf 125905692565667) (lf 6376104027) (lf 3375485) (lf 125905692565667)) (node (lf 26941189365801) (lf 7315693637) (lf 125355869110316) (lf 26941189365801)) (node (lf 139101174472885) (lf 1859763) (lf 138553498501216) (lf 139101174472885))))) (node (node (node (node (lf 1597603) (lf 139100905971869) (lf 16980599003) (lf 16913318012)) (node (lf 153933775577096) (lf 1925325) (lf 3359011) (lf 153933775577096)) (node (lf 125906229469349) (lf 16846135515) (lf 3539325) (lf 125906229469349)) (node (lf 35737416605713) (lf 125909249589412) (lf 105565196386356) (lf 35737416605713))) (node (node (lf 40134926082057) (lf 1581121) (lf 1153060609606779068) (lf 40134926082057)) (node (lf 6936696433977169445004) (lf 15906480325) (lf 3350935) (lf 6936696433977169445004)) (node (lf 2751782921) (lf 121510733455517) (lf 12885426200) (lf 2751782921)) (node (lf 11879653521) (lf 15906726059) (lf 125356808634426) (lf 11879653521))) (node (node (lf 9961593105864873607174) (lf 1613893) (lf 141304358772929) (lf 9961593105864873607174)) (node (lf 106113677893777) (lf 15101206729) (lf 3178833) (lf 106113677893777)) (node (lf 129205167038635) (lf 9298167940976408625308) (lf 109961632350236) (lf 129205167038635)) (node (lf 846777897163571348) (lf 15906676941) (lf 1884227) (lf 846777897163571348))) (node (node (lf 29139004497941) (lf 1646665) (lf 3547567) (lf 29139004497941)) (node (lf 1351717) (lf 990910679573217428) (lf 3457381) (lf 1351717)) (node (lf 4228259887) (lf 9445746397716005191840) (lf 125355600674856) (lf 4228259887)) (node (lf 105016045559979) (lf 16040960209) (lf 1884367) (lf 105016045559979)))) (node (node (node (lf 10000343173) (lf 1564735) (lf 17114816699) (lf 10000343173)) (node (lf 32437539397651) (lf 1925339) (lf 3391789) (lf 32437539397651)) (node (lf 125905692565637) (lf 53332555817045) (lf 12080021511) (lf 125905692565637)) (node (lf 106114751783085) (lf 130857387704486) (lf 13893009460) (lf 106114751783085))) (node (node (lf 92368641532036) (lf 1441187619047604256) (lf 140204578824383) (lf 92368641532036)) (node (lf 8117414157133615890572) (lf 778319) (lf 3506497) (lf 8117414157133615890572)) (node (lf 6789194545579406164104) (lf 123709890928797) (lf 14227767320) (lf 6789194545579406164104)) (node (lf 12550840499) (lf 16846250155) (lf 109964048269376) (lf 12550840499))) (node (node (lf 3288473609) (lf 117111747322053) (lf 17248821441) (lf 3288473609)) (node (lf 105563922071696) (lf 8265082710607389065360) (lf 3490133) (lf 105563922071696)) (node (lf 1417261) (lf 140202833862875) (lf 15436316700) (lf 1417261)) (node (lf 1466535) (lf 15906480301) (lf 2080963) (lf 1466535))) (node (node (lf 46732801155093) (lf 5436416009) (lf 3162383) (lf 46732801155093)) (node (lf 55528357437477) (lf 1777863) (lf 3211631) (lf 55528357437477)) (node (lf 12819243183) (lf 15504023779) (lf 98967589650476) (lf 12819243183)) (node (lf 106115557187765) (lf 1153052362329948336) (lf 123159530176596) (lf 106115557187765)))) (node (node (node (lf 11074183301) (lf 12953575611) (lf 2072701) (lf 11074183301)) (node (lf 14631256219) (lf 6241755205) (lf 3391797) (lf 14631256219)) (node (lf 1324083581899038726) (lf 68725987057749) (lf 15033171975) (lf 1324083581899038726)) (node (lf 12953460911) (lf 827433) (lf 15436513332) (lf 12953460911))) (node (node (lf 24740957888517) (lf 9445602264933595545760) (lf 9445881521099197104318) (lf 24740957888517)) (node (lf 35736342749209) (lf 1827023) (lf 3195205) (lf 35736342749209)) (node (lf 828759099802173576) (lf 139103053717709) (lf 16912449560) (lf 828759099802173576)) (node (lf 12550824099) (lf 68726792478765) (lf 15436611648) (lf 12550824099))) (node (node (lf 14026940553) (lf 117111478853765) (lf 3227907) (lf 14026940553)) (node (lf 1306066984232058915) (lf 1744981) (lf 3162463) (lf 1306066984232058915)) (node (lf 11068532859376786292772) (lf 1843297) (lf 98967321215016) (lf 11068532859376786292772)) (node (lf 12416622761) (lf 9298226494919463764140) (lf 15436677192) (lf 12416622761))) (node (node (lf 117110136348821) (lf 972888033719779464) (lf 3293455) (lf 117110136348821)) (node (lf 99517145063587) (lf 14564368585) (lf 3449251) (lf 99517145063587)) (node (lf 16040452267) (lf 15504007331) (lf 13892943916) (lf 16040452267)) (node (lf 103916399599773) (lf 2056403) (lf 17047388244) (lf 103916399599773)))) (node (node (node (lf 319495) (lf 12819325103) (lf 141304224653501) (lf 319495)) (node (lf 10478164982626875817996) (lf 14027432133) (lf 3522869) (lf 10478164982626875817996)) (node (lf 15503532199) (lf 68725718556701) (lf 11274616856) (lf 15503532199)) (node (lf 12953460909) (lf 7315742763) (lf 109963645616186) (lf 12953460909))) (node (node (lf 253969) (lf 1614019) (lf 141304359002337) (lf 253969)) (node (lf 53330676293661) (lf 123709085556937) (lf 3195211) (lf 53330676293661)) (node (lf 32438613270563) (lf 9298167940976811344076) (lf 98966515908636) (lf 32438613270563)) (node (lf 169328347742228) (lf 15906726117) (lf 14228676692) (lf 169328347742228))) (node (node (lf 150634837999635) (lf 7822338331541218279556) (lf 3326211) (lf 150634837999635)) (node (lf 15235063971) (lf 121510330785989) (lf 3440993) (lf 15235063971)) (node (lf 103915728511141) (lf 1585320401323032608) (lf 109962437656616) (lf 103915728511141)) (node (lf 172627486793770) (lf 17114718439) (lf 15033172047) (lf 172627486793770))) (node (node (lf 1261025489527668744) (lf 12175328519692063703106) (lf 3424537) (lf 1261025489527668744)) (node (lf 125906229436579) (lf 6376087579) (lf 3391869) (lf 125906229436579)) (node (lf 35737416622125) (lf 7315693605) (lf 15436447788) (lf 35737416622125)) (node (lf 106115557073053) (lf 1728691) (lf 17047486560) (lf 106115557073053))))))
set_option maxRecDepth 524288 in
private def p2369179 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x834038830d09321482038c0a700e1063e1838303086901c6186807082cb110c3444161833a106a053c18f0342067c053844f0c25029e10781ff01960c340b0841b09fa141c28484b30942127c0f081bd0116018403780a7007614b410c4161842e07fc191830d0b46167410c803b0a4a01bc29380e702ca0e9c0b04147836607dc0a342398366051e208814703d1063e0d0841705ae0a040c781a103fe0c2420b82d705021be41868239018e1c1c025844507c210cc30b82a105560fba11cc239088a1c1e29c849980de13d2184c1ff082e0b5c14086f9061a0864063803b09ea126403080e7014e05940b08309074d1bb603785278dda06fa0d0c30d0a4e13d20ccc18d0332012a0c8c1a10322012a293c06f0a4d1c16123870387920e2a380c44507be0fb2038c41b0a0e12cc24f86a100e206f223ac4f108e91bee155833e85130c1c18481ea85030a04144833e843b087437d46ff87be0fc234bc26305e5083634b820d0a711bf615c82b507251bee1f883f305560e8c1484305860a0c0c179463d854a0a8413942198432012a316c55d0c7a14ea1b1c5d706870e6c2b4421d847e0904139420d841a1a5c186862d0a3d083610e8697029e105c0dc83430a52149c296821b03b20d8c21a83f9081e185c0e98333023a0834313823686c70d8c11d86678346199a21bc22300950d0e2238526843b1a5c37d8527082e0b5c186862d043a0d0a1a3c2b905660fc21a1c4450a3e069410d81d90475087622286f90686031c28f852d034a012c1a3821d07c20f1c19f8617060610da37dc30d0d2e14cc07984988df30a0c145833e893312640dd462d893218b21a3c04b07c20fb21a1c347050a0d0a359c02b0d651bde1b786f28deb103c344469780de06f4186806f0dd913d60de849989321a5c20d43ad875a052a25cc4f509711bce1ef838c8de30ddc20046ef837a1bb631a82da8dd70b4417546e98636106a373c067092d1316262827e8dcb01bc24b46e3810e023411844978112125c0de46e185a20bdc173430b864a0c2a36fc02b0bb51b760f981c48db70c5c16d468f883a067634782da831f06740c7804a88ff13dc23f44838d2a176a051c0a300f5119e233848288e311c402340ad812e02b236cc3f706da0a7c17246d785f20db236ac3d104a11b4e15e86d1808e131c27c846e8d9f075c366c11f03a5190e2e786428d9707540e246c9802e01f2363c10d03951306260827e8d8b02ec11546118b9e184235fc06f0d4703140414685804e0222332c4030b9e17b434283cb0cca100c2e785ed0d0a0fd4351856d072e1afa351c3f50d461822361c0e7037d199620185db0806173c2f6868507ea0e541cd86050ada0f4433283848d8301bc16e46bf8c0a094612883828d7b04640e946bb889217fa240c4e309011ae612c8386811b023423f46b78d5a042409a8385070e0a9c009825e8ccb042433246b586de197a341c683084a0a9434244e7818a139c20c46b1864a1ac21d3c2ab074e0a42252c047042a11d427884a48d67042409a405980b2012a358c2d305d51abe1b7866c8d5b042412e83868d570d341b246a987820faa16ac34d05aa0bca1b0c2d10c720954172836104e51a9e05a822a832b065402546a5877e0dc41c146a384c6047c1c846a18d42151c2a9854f07be098c1c6839306de047c2a683970a751a861cd83950a7615342a7836f0aa61a7e1ef811f071d1a7610d838d07ea10ca34dc3df0cd519be201866e832f06a40cb804a897b0b2c025417180b205c4025445388a612f413f4699899e106234bc4f70a051a0e215842707820f2c3414695872a1812347c503099b13dc26641438096050c347469384aa0e0a348c373070912fe25f827e8d1f087c0f444cb820e0722230c2310956118426582dc8d1b0f142da468b887e1a261a884348d0f098c2cb41ed828a07b2342c4050d07101c148468186760804213467f843a012a33ec65b046119ee1b783828cf3098c2b44677878a0e1233ac19b079a0fca339c2a7054a108a338c403084519be1ef84328cdb09541c3466b843610ca334c193023a04da242c4670909199e0c9804a8ccb03e4004466381ee0712330c1b10389197e1318390891f1404247465d87a6109232dc619095516fe2df80088cb3167400446578bf218141a8840308611956256846388c611fc041465385aa1002328c1ad0395193e1bc84008c9b011c13f847109f612fa325c33b084d192619682e689cf139c118464786b612bc270c4e309c113fe1ad84ff0a021372322c319017e0d6a321c611038919061b7838e8c7f0b44200463d86660c8c148463b88ce127a31cc2d105e518de0428497892e140423e463588ca1272319c31f083518c601080868c5f0c6c1ad462d81da06ea315c0f3037518a6063804a8c4f03340254625879204341c244cf8c3a140a232c465099d13ce062822b0836139e25580a18a0213fa047c107011d02761668368811f069c09c805707e5023627b84ac806f028404e8037011e023422cc001008e115427d847088af000422c84568937126c27984e68963119c25846238a02132a310c00104fe115c27a84c08c3f0cb4211461d88c6126230dc2cd034e0fc230cc501092d185e205840d05211856064804a8c2707fc06582388c2303dc08280088c1f047c09b428d851a0022306c25505c9) (ReplayFast.packedGroup 6 0xd7c16c829505791c1608686bb00c21c1416e470b80e616fa384c2c70dfd1b661ee840b08611b561ef859c8d970ddc090838e8d77043432846a383120304118468d8a96080c2bd43d387a6194434883588d0b17e422186048caf07ec0fc853c86b3152c0398008855b0ab41578358847b08f416c45dd86de0e122e5c0ff09650216042856b0b9617722f4c21b0d1117762b6866508460f2c1e086830ad20f7c31a45cb8ad610f42b645c98436075411b459d86a2027421b8438810b02141cb86030c0e0dbc1cd85d90136182a296c061030914060d681d50436074a25ac5e9000e001426d4085810a12d41cb839b0be217442f985cf078a0dbc202840704a202e225ac43d0bed1226062822a817317742804085817202141cb839b096a14cc29583f50daa101c202852d000a122225ac3970b9e14ca042c0b9010a199425a44d7879610aa25ac5cf072e169a048c3c50121030e16183688123178c1e58007000a12fa042c665010a01bc0348397012212d42114091884e108c10384d6810b030c1cd83970122199421184b5074e127423286c1052e021434682010d4216241e286050c020f7c32b40858cca108c1e683a70c3212ac24e84810c26172c36c85c9016e030437c85250d0a021225ac3c50b2912a6163820c81370f7c22a40918cca109c21181fd040a081c1cb84d70d1a199421183970c260e6c1d980bb0b9608c4230859d095212ac256823d0542123c311847f01220a5c16d8089004604ac12684b502b6055c04d814103c2114c342c20f0bbe1a242f54613878a15f22e5c17b0306184c2be459d817608c426fc59d0955135e1e2854c8187199421340b98172030a264c1ad0d95030e21e85ac817302e406144898a5a101420384d6890f02fc11540c3887a14e205cc5cb0172030c1ae43d38af604342fc422f825a021a00ec01d010d030e06186b8830b06b40ea81c6818719940348061018a0e5c0c281830185061611884ab091e1a8410380af0852194401983b301ce056c061c22f087a0f4a05cc0b906ba030c0c28481095e1ae40c48230817302e41aec43d0d7508be10282070a7902e605c84d10962119c35c80c5011206060968230817308bc0c086b90172084c3518481095e08aa187c4b9049908be21e85ea83030a5c16e830f0d7203141ae822f0046092c044848108fe12bc26f818086bb10f428e422f818a08bc240847f095e137c1cd8180845f03143428089072e04b4042824d042212d4244822f090e132425782b9057a13841ae4181830211bc1f784c709b20af418ac2b906b90c061218245080106060c08211045d0bf615682af06b90a5e16d829705b90246048831505fa0c02364c1ad03aa071c36481c48b97172c03787088b971ae438481bd0b96127401280c109020222384c43d0b35172e0de86ef093a18641cb839b0902119425582dd052e1b6437c85cb010a1c1e05b82130455172e22485de810b172c23784b5049a008c04246f98302084411446d9818a1b9436bc12d0b911ae6225843d0b750f4e2c1860507a610a217ec2fd05b51ade1cd85ae8d0715840028007096519f616386d68cd306f424e80bd0b850aee15d835c861f0c3c16d465980d2020a31ac353086118b632d81ba8a0300142804617840e109a054c0270109025e04b80a88c2715dc1e283f308460fd4202840707060a7c29345cf878a108a2e5c01d0109172633e81bc8b8b18d42c445c38902020a2c7c0c5046114a62c785288b7b031405d854a8b3b188c2c442b7856e0bca2c4c06906320b6a2b9c1110d711576270835e8a8b037c2004509800a14220c2c0250186022201ac185006a056a293c0050a4d14a6003800509a9149e00384a68a4b060c11444d7800e135a284c0070cb1140600385be89f70f8c1c644f98bf213de1cb856489e30fdc17344eb86e210020dbc1b70515138e15582a705d50b3e11f82ea828707dc0a14291880e0b3a132c2b504c9001e0038290800b001414840098b86002226dc5cb0011135e294800889ab162400444d38b920022261c545001112fe2e28008896f173c00444b38aba0022253c573001112862de800885170a2c004424184820022121c24300110a0e1418008847f08fc0044245848a002222fc4a708bd12562538494891b129c246446d894e11b213fc4db04fd011e26d80468003136c000445b89e2116a248c4fb097d0c2627d8308891313ec25b446b89f611aa237c4f908dd121e27c84d688f312cc248447389ee11ca02fc50100bd11de2718476874314241d043018a120c0206bc50901ad0e8627583a08603134c180447789aa0c0213fc4c304fd035e24380d688e7122406b405f88f2017a023c477008d11be237804688bb11cc023400188ba000222dc45b0001117e22f8000868f0dbc200421d868e08721ecc0050d6d050e0d9814286c308fc341435585f20d821a5c32b0db10c2e2b0862c859f0b4c18542b183b219a208bc2b107b1007e00f8116857b0ab415e424d847a093215cc2af069505c615c817084bf08fc12f42b385660b3a15bc2b706a9098611f826084cb090413243ad82ee0eb224fc21b088a08ea23ac44706a20d9a22ac26307190fbe23a8046874f01bc0de430988aa0002150c50909410a061fa838e842f0f3c0b1420d86a20da20d0c31f09e9067e16382f906c9029e12382d880e3)) (q (ReplayFast.packedGroup 6 0x1cca359c665064a108a324c2d10c911426207840b081a142222ec2fd08b901260ec8048848b0fec122467f887a19fa1ecc6b307b100c60ec803084a30dbc1284657878e0942309c3c50cf5056e32b815a8b4701dc3854577879a184a27dc37509f5149e2bb85268a13168c28442498bda0014124472b83fa0d82125c24b08bd199e08281c8805f015c01742b186420cac00342498bda001c25b419380de092416e40498cce047c32f83fd023e1caa018c2b1023a064c0188011026100c60248031056104d602a803102691d0607c84d2843f06cc08e821f03a50916172824505cd1cfe1bb811b071d1cf608280088c5f0ed4317473b8a9a01cc25f473981ee041426d473784421a221ffc73707fe072239bc0f7020a090a396c6ad04ba1cb41b8873586720c9c002473385d20b9c15282608e63047411181d2826f04c400881368e5f0ea420046bd836a1af2396c6ad00ea0fec175472b83a604dc01682188cc706c4331472983f60612393c26304ed1c9605e84fe8c930bd43244723869e103421a4721862e106a38fc1b504810156098805502691c7618d84fe8e370dbc08480f904820e4238cc5cf0e2f0c343774715881a194a330c0ff0cc11c4e002807a876b0ed420c466f8882086c337470d8636019c27a467f8cde065c33f4709895618640de470384c60ab222ec16706be0d6c02880b308b91be621e866e8dcb03c4079818a8db70cf41e584288dab0f6c1ba845483b706940ed81308da30f6c1ba838e8d77098c1c944bd897a1bfa33fc6ff059619fa0b8c21b046e05c411a46a386a2110c218468f83360fb233ec3b70831196e31186da8b9306f42e4841a8ca30314319c31706b50c26032806d061118be20d8419053a0c4426045c980c20c3417344ff89fe106a2d6c0bd0c5d169e20d85c30a09167e07381ca8b3b0b44172452d86ea100228ec407064a109a289c405084913ce17b860c848b00641224361878a10941b083f5070513b61b78390899f075c0e444bb8cca173a24cc25d047d116606286e487a708ac32d83a6832b069c0ca43bd836a08fa1cfc255047a0e1a156c3510c7108f61fd82e8841b106426781ba821b043438140ab862602ac20d415b8a7e07fc2b740a78a9e01cc269409b888e0832029c31709e500ce1cb839b0066169c2cf85a90bc216b2019c39b072e0214019815b00a60e5c1cd80a7015a16542c5859706de026c2cd40ad862e1262053c0a7015a06ae16d85fe815b1aec11e403387360e5c019815a811717cc1b780ac80670e6c1cb80330115014e1cb85330a6a0dbc1cd80530a5500ce0198085035607ec0f0c6a1033b01a418f819d0c6506ae0428397073600cc0d581e1055a116420b845105b718242ed82c705f21ad4131812104f209cc009c013047d0ab61cd83970a3a08f631284bb06de0f7c37982b50b3907861cb839b0356029e34280a683570c5c20d8503099a162435081fb035616d42d785b70bc216ea0d5c3170836141427082ad0a061334283846709621be4368403387360e5c019815b8be217cc1b785d1015b026c2fb4033810a00cc1cd815b015a172422c415b888a113c2ff80ad862e106c28184cd0a5a1b6a055c503099a0b62019c39b072e00cc045c5330a5614d41b78053813614e2019c08507360f4c02981ab083613f428385030a0a0a842588467099a138416d806100d21a84055808b03c607840b480330b7617ac368845880670e5c1cd841b09fa0a8428184cd05b6018403486a10156022c0f0820f015e00cc16c82470a0e11e405680a7073e189432880e7047a056c1d9838307ea1a2211ec17b030616bc38485b6815b106c27e82a10a06133416d806100d21a84055808b03c2078c0b4850509c2141c23384b107360e5c1ab823d055a1c3405641ab872e0e6c18b83bd0766029c22c8625035612ee254836283570dbc1ef838f07d60fb4166816d03550ef61cb839b0832141c25880a708b20ef42d784a90b6511662ff867d0bb50ef61cd839f0a4a083c1de8363095217ea1dec36f07be1bcc21c835104c6174a1cfc5770af61b542bf40a78bc6180427c86d50c09014e04283d3072e0e6c22c83b3047a147434280530836140c30484cd06de029c1c14053810a0e5c1cd80528533044407f823e847b0c5c20d84fd0a0e140c28282a10962119c26684e1047a0ab42c486db05b21a84030806500da0a64055824d011612ec25c81e303c213b41cf8169077a1b4409f851308bd147635d868488b30e5c1cd841909fa141c28182a109621334029823d0d1e0184034806500da1a84055808b03c607840b487130b0614742dd85eb027e1a8c38384588e271064281850509c21334283846709620e6c22180ad0d760ab4386c6d10b5e17842db46d18d461c1c062870d003a1b42056c3970b6a15f427c818309cd014e20b831f062e1a8434286bb08a218242ed82c705f2098c16a827304f202b412c8053005d1aee22186258ba617ec2f0c2630ded0f4e1cb839b0bc218cc20d8419062e0ecc1e986250e261812312c10d0d761894381836f06e6006426947138baa180427c8711858e0f7c1f543d3829e0f4c34286090e0b0dbc31243d388860f4c34245e1872e0e6c28385030a0a12c426684e10e0a16d42f085e30a32180430286a30df21c1c1ef846f098e1c3427c870f88861672386c0c5062e) (q (ReplayFast.packedGroup 6 0xb2c10e40b584ae08fa03ac0b50ad204a42b18075074e127430e84650a061b0420c824706fa0ecc33d856680eb02d4094856300de01d40e7855b0ad6100c21f8689041e088437783d3061a1582094c075039e02d41a8856905ea110c1ef86a30872102c20684370d060b3409440b580ea073c05a86b7030216c424b85b900e20d442db826305f20bcc1fb844306ca10d41648436892f0d442db8403087e07461ef843083030d442db82f50c72098c35b412986560d92051c43f014502d603a81cf025201bc0e884f50e120c340c080b5092e0d8c1ef870e892f110c25441818302125a2e7c2f90d2d074603a8129039e110c0e883510b9e0e64201843107be1d0a2e7c44300de0e142bbc717097507460e78075088601d417c81cf06a204a403782c70e2e0d92094c075039e15dc09481e502be0d4422182f50c720744132412988860b1c1a882f906ca0dac18680b50836141c258863b025208c22bbc075039e06e422185cf070a06e42bb45cf888615dc2fa860705f61c0a0e8c36f07be10e40e8838e8aef0d4420184310146150e1ef85f28147100c1a882d105ea0cb43248019084e028c1b344e38bc217ca22cc637037901d60e78075058315941cb85f901cf0e6c312407580ea039c2d8855b0e9e150c39485b681cf01d43a58075039e0b0407384108583039c2f985e102bf0e6c2e840e7818a01bc36b845880eb073c0af80750ad6159438685690a76039c2b383df05820c1e1ca855e85830b4417b86cb0e6a12ca073c5690ab60dbc16881cf07be1b2c183861d037606f407380610bba0b0427183bf07490c1e2b4850308320ecc2ee867b003612ca03ac075060e150e1cb85b4860f01d40af84f903ca03141068577061a0b4417b830705cd08361cb860280eb057c03a85fd0bf608341b0c39b0ba501d60e780750b7216dc38685430d6e00be168825505ee098c13b82730e6a00ba03ac0c506c20824062836106de01d418683850aef106c28384b10c76163c094c129037501d616880c507361764386807508021c54205857700c20bac12e825b000e12822bbc6d7092d01d62a381b50942097403a82ea870b0e6c2ec436184aa0d8430382d105ee0dee27982e9061a018427a436186f60dbc357869301ce083431681830aed0b0616880c508020b04186841b09fe141c1a484b10e9210ea160c2d10e8e0baa106c36f0d5e1a4c07383b30419057e0e784030582057c2af8361072a159a1b0c2d10ad20dbc20081b509660974309415f82be0b04104c39b0bad057e0e782c102be07961cd83970ba9057e1b7840303720b44200843d078a1be41ef85cf06c20e140f283ed0676057c10443bd887a173a160c1cf077a19e42b482d105ee0bcc1a984fb0d0610f41ef83cb05820faa1dec3bd0b6e17ec3298657872e1802329c0c505ee0b4412a82e900c2170a1dec1cf04c61be41ef81d10725073e2b681cf05b70c0c133839704b30b6c30241cf8bfe073c181860905ee17dc056860b0cca0e5c30286d50c260dbc32b825904920ef432941cf839e0c0e1cd85da839f17fc0e783030bee01bc056860b072e199438c86048607182413182d10c720adc181860d08a30e5c30241cf8b7617fc30484510cca073c2fb806f0d7e11f41cb86190c0a06fc1e280e70bb9073e13182d10bda10040e783908ea310dc21983e100950e662b585d90732180a3a7c5b9015a16c23a6c60b015a17da0b8c1710cd51bb62b685f70b0603b607686ec8dfb17bc37e85ef032617e23a5c3fb0ac50c1e183847d00c2020a3a4c20f04551d1e12e83bc8b930f7c1c743fb874e127424086be87ab102c25a43a5881a1a0a183c61901421722171c2e307160e0c06f83fd06e2001418042df87f60b7c1c4410387ea040c1c283b307aa0e9420c82490a0e0c1c31d83a7037a17dc03084f08e5b0cbc0b1c2d109e505160b181448077058c01d470b82c61c2a024c16300911cae0b1872a8563058c158405982c60162389c1630e251c9e0b1872c897b058c25e462982c618a233fc1630cfd0d860b18360832b058c0ca470f82c61c3a002c163000906660b18198800f058c003421982c6086221bc163086d065e0b181968c4f058c313414382c6050a025c163009518560b1861484a700ac12987268513058c144800506011d1638d838a801f003c176401985ca006417343d986de1c6c1ec81348cd3019c33445c38b8612740de47298c26091c39447438c020e642eb40a9890202a2373c0bb0dcd1ca636086fd89a218ec1d346c9858e09ca353c40105ca0b9c00c83bc8aef15dc1e485808c5b18b411845ed86ee0fec13182f70c720adc18182448bcf075c0e645e3841e1a9a2b0c0b501090ad605e86e6842f01dc39441f783fa1b220b1c16303ee0e5c2f14191888a085a0b1c19102c5085e10d8438832306442b041f7856a17b437b85e68323047c2f341638dfa179a0a2c33d0652001a049c595072e155a01dc1f7028a00ec0498191042d024e0fb81450076058c00180930786001a078c60101e2165a208c563072e17c201dc003012600f401d80070822050a0b1c19102c51cd612b807505d107b600d823e836f10941558426812707dc0498413036e07b2027c04f01110a8e1f882a307d91cce1df838483d7104c04981ea82eb074c072817504491056180828d05161052385c2e70e6a) (ReplayFast.packedGroup 6 0x60158027000216dc05685af00ce0e542da4067823e018e1b785c88003019c20b802b004e03b42fd84f505a200042eb83950c021c9c2698119036a0dcc07c80e5070e100438a83af04b9013e20584ea800303142f285c70a3603cc300804f00c201ac03180a90c3a06ec075837f0002116c22b841909ce124c26c85070a0a12c4270822b02ce11743728311007e014418a40f385a20bdc12a837a81db00ac1ef802700ce047c056838f0da20e4c1b780ed0ba60e542fc40ed818a1c342e1806101e61c34168839501da151a079c2d10a9a03b6177870a815b047c16882f704c61aec179839109f60d4c21683fd06ee0c04129800480cf00ac01381b900ce16dc2dc82d1023e100c05683df0da21b2c02b40ad86de1ab40564067805603b430385fb087a03cc2eb80670976040e1ca860080cf0314186833b0a9e019c37381bd04de157424e40f3887a100c01382f70ca618043a881a7005a0b2c33a827b07e615fc12383b301e606ec24d838081db009c01583df0372047c36586d10d760e3c1fa836f00ae180c1ca85d880af10f43a88431034e0d4c1f883ed0546015c1e68005022a04ca065c43d084d02d619b820c815b100408f871f09d902a617b8503083618bc186845705da035405a404f818a009c09281bd093a187424084ad0a06163c115841908360ed40b3829d07720c442628495009e062a04dc25d070d00ae0158071804e182408f81d90092176c1ec8694805717fc03884830c12009c2dd85ff013617dc056860b0cca047c131839107fa0ddc013819500de009c35f830108fa00ac30c86c30265026e2ff80270c12047c04d85db0bda197a04dc0710d2901d61ca85da80e3009c304811f06de00bc2fb80ad0c161c6c33b402f85a218241b78027023e13b4356871f08021994305838f07560bbc08182410e3603941c3817704ba104c0a64027804e01d42b68569088a0f7c0e78129081a1a0c0cb82a2804f01d4017809b004e02a410d822700e2111c39183510d1210e4205854306560bd41588005048218e2054c075004e086c03a802f004e032c054806f01da17ca054c075005e026c01380cb01da17cc0d080a881db00bc03a82c5004d032e223872303720d4434482f50872102c23a84f101961c4c1fb8351088e0bd40df80ed07ca189a094c40b056d009e2288075004e086c0138129081a102c1fb809b005e01d411381b9030201c412885f3058b111c1a883df08710946195832f05ea097438982e8830301d4017802702521034205840f0136094403781a1030202a6223854f019606f4254849d0152175a0c0c181088e0d4421c83e50c4e00ca128c181088e0d4421c85f301720f94128862706d1060617a825d0b3904a603a802f0302009a076c2f306ca0afc1324027813600bc03a8227089e009c2fb806f00e206842a980cb06060be40764027804e04a42a940278c120b142ed802700ce1162162c26306a904a617a844f01960cbc076c60906da0c0c35a82c90246012a04dc02f00ea026c094844701da181c10d83510d120fdc2e78398837f0bd41a5412980ea00bc228809b8252111c0df806f0302100c205840d0c0e12d410d835108720f9431382510e2e026a128c2c5009506fe0c083f70806102c20685f5096a097417a832b05c9060622385e882531824305836f089a199407885f7022701bc2bb40f1865a0b4417a86a681db111c20185e8805f00bc03780ed01e2044c0d0854a82271c3435040f180ea04a407885fb0cde17f2078c12901da00bc0378113005e03b40c080f1092e04a2078c06f037203c42a785c5037d0606094802f00de01d40c085fb0bfa086c22084030cd610d41f18353041a0f4438b8670841b00140038008830304a4076802f00de01d40c081138806044c2a84181839e01bc30384410aed04a6076802f00de17fc2a9811386321bba076c02f01da044c0568360822701d401780ed022604a40c085fa825300bc05680ec8227105c16b874d0bfd03b608980ed0c9201d408980ed039e195a076c113005e0b5c03a80ed0806103c205840d0c0e12d4106838481db044c0178075039e181c22082010cba109c2bf830d01d9044e03a860b04021144017866505ae01d411386b9084e197418686ec805f01d401781290806103c205840d022617bc2f985f501721c342a4839b08221744106c6b504a2048c37d86290065044e0178129080601d408984f5041a1a843868067037a060424e80a90ba5083601781290806044c27a863b041913d631b86068227044c32b8113005e13d40f2464988060832089c02f0252103420583f707ea06e431d83630cda1a4c17b83c707921cd400381128c7700bc094840b081a09741fa81b9070e0e0c1ef83c707921b2c0028112825300bc03a8129039e17ca31bc5fb0e1a153a094c1290cae125c0174129805e01d424b812906c5097612e825b0c5b001c11f41298436111421a835305a20bdc27981290ea118960038561800a134a27ac18100e9125e0e7807487a70cdc1e88670856f0f8c33542b588821a02017c5ff0bee0ad433284510c161c342a985f70c1200bc18142b5860617fc03a82b50c161c342a98609005e114215ac5ff0c120adc2ed802708960ad43408552856f0b442f682f704c6100415b81b5064a006425b41cf888a1a6a0c0c44504c60f7c34e41298352)))) (q (q (ReplayFast.packedGroup 6 0x61c0c1804309fa141c281850508ce11e426684e1003a1a8425281f3016202cc096808701061944005806100ca08540dd801f063a0eec16c829b0285007e0d7821503d204ec02f83b702a60a043108473091a007a02fc1af042a07a409d81890742045c277846b02b1010e20d80d70cfa07fc0ee820f063a02bc02180b100bd035e20784190ada154c1dc81ea80bf0c7418b867d03fe06bc0a381bb03d209fc262813b091613a4036808308f611f4311841900be0b7400f83b902a6035c125839c80db0c7418b81ff00ca01b40f34215881e15b42a981f30331079e33e814f035e051c0f481bb0982115c06a83ad08320ee40f3856d0aa607ae154860483cf079c351856483cf0ee4351854b055217e20ddc5c102ca17320c4c45308d2056601c8142828f07cc2a981650a95050e0d781e90276167c0ac40af842a129416784a2804b073c107802502ce08c425580a10d421c8420c841b07660c34057806100e61184123837d037619ec0df80a6815f0acc0578188825b0c4c23b410d84f60a5c326403b857209f415e4025804a0acc107808308fa188c050865b0d42106416e824706fa051c0a1803b021a1cea01ec0a10835009603082b3041e009405980af007a08c425580a10e42106c1868188807b018405782b303d6106c27f850708ce021c09685550aca079c01e41eb80c20acc1868317031300f41cb8142815f0acc0d780ae828706bc0a386c70c0a1a1437a85f8807b0acc0d7853b02861594064803c828f160c2bd80c1881e0592012c061056606bc0ee820f004a1294286851b0d8e1b3c28c83970a15009602680c1028600940c486e2828714ec2b68555081e050a060c061056606bc10780af81821b3c2bf403d8a7615540f58147015e00f434142cf8a2a1242164c6cf0be50b1605d82bf80d2195411542b784aa041c1c3839f07ea0dcc03142b5849e18b2159c1f303e214f2154c1b3020e075c36e429d80ca117a140c3bb076e131213dc31302c109d61e3838284bf01e4004425385ca006411f425186e21cca0d0c1d7038a071c33181a081f30014003830081cb03e4072424588961caa072c1b501c900ce09280328197100c065423988861c4205ac32d016900561548014831b063402540c18202179a05bc0b70181073e05d81ce843b01cc20a42018662108a0ffc3130835079e11c830a83a314ec08284c282e3041c0b840fb81f6042e08080f7020a129a07dc555021603ea0e7c31f00d2169a060c0c108e106fe07f8690837b075c2b540fb81f612ca0ddc54d0afa00ec25f402380da008a0d3c0bb08ce19620d1c1ad03ae198c1ac81c68343005c1804199835a075c0e34193835e07a2011c0230111062e028835e821f0f0410640fd821e03f411f4181878202e2023c0470926062a0bbc0ff0222134a05ac3250169005600a826082eb0f0434141718222172a072c1190d7a0dcc0ba81e701c903d607a8199025d053607b873c826f03dc08285be8267090c1674115817e1c72084c183046103ce30983c504be006c2ee40ad83ae047c0d6837701ee05d2017c377005d0046008801b04e9018e03c83008003000429a80010212147c08f80f300c614cc1ca80ad0a55044e205840d000d01761e2805c8213000408483970a650426000836f01e60f7c22a839b0a5503ce000853881e30b2c37f40ed881a18d202ec36f0c2611541f583ed0ce6017415940a3800a001c25f407b832a183a038c75107d601741f6406f881a0972017c1210721009e19482488003009c000802f00de01c4017406f888e0d4410d81d9086a0fe4398804b0c4e068c24f402f800200bc30485b700f6180405185f300de0e9c377849d0c3a0c3423284ad0a06064c36085d701da181c1be841881db100c21f86890bc612a2051c02f000218241a8802705ea18e41328443058e06541b28321043901ee01780010c120d4401381b90146181c03d85f3074e127430e84650a061b0420c824707660e2c084874080f70bd4168863904ca095439684f305d20cac190807b0e260dc435640a3805e000430481b9087e028c08985f281d7100c21f843080cf0f7c1c9402f805e00040138057823e0f7c14086a2805f015c013811f0c1600bc2fb83a7093a187423285030d82106412383b306fa1d14302402f804e047c00080670bb600bc34a406785ea098c1c882d506ea0ddc124832b0489015e0008057080610fc1a881d080af1994013811f0002015c2fb806f074e1bbc033849d061a11943608247084603ac2ed81930c0a0dbc38d838681d70be413186bb04e60b541d182bf0491015e07883fd00ad019e1ab835c80af0cb417a82d1080200ae1bb82448003009c015800100ae019c2f985fb00de076437783170632181c2a782010882100c0b8406780ce015e000802b004e015c2fd811f07be1aec1c785d306de1bf202bc00100ae17cc1fd85b680af00040158027023e015c3a783fb015a17441ca80630be102b61ef86ba80af00ac2018027023e06e41ef86d10d960e3c1b7805680d702cc25240018056009c000806b0bf6086c0ec80eb0c0202b430384f5088a069411a81ff0afe18ac1dc869881d701ac2fd80270002076401580ad0c0e13d407981a5093e00c431440ad88060ad4334854e81530ff408f8391026e1c7a035c00100cf00ac013811f043607640e983f9039d) (q (ReplayFast.packedGroup 6 0x4c03a400d803e00342b6839700a61812009c2c705f2098c3648279005e004a029c05704ce007c02981aa80af007c00683030ad9003600f803f003e073c2a98417044e06b40eb800d03e6182405686cf023e08943088057082a05bc36f812e80af007c0e78553001a105c113869503e6075c0d6810701ca08740e440258c8e08aa00fc01f0176002c15f40238796080200fc001003e10f401280570a7e007c33280230b2e0f7c02e80ed012614a408f86d080af009429f801f066a19c401183c10a520d3c07583e107ce18541b44025804a1a82026c3c10121009600f843d035a081c3328617084a06dc19483c101f1007e00f802500021662012c01f004a014c021c0010b25009600f80410002110c005804304720b1c1d986ff02f60092021c58b0736015c2ab40418002165a01cc22103a5007e02f801f010e017c00f8551035a002c0de856b0e62012c0ca80390bfa031411584ad08fe181c318860e807318541a88443013a00e4020832307a9007e350804300a606b400f868d08860d4404280c10869007e00580530a4a12ac050841b061a0e6c092801f08860d44042819f08720f7c2eb404380a606b404480650aca075c398804b009a1a3402985170bbe1704021841907660ee42fc8107039206fc1ac4043801613f42838503054212c4266822b04521c1c0bf80b70086077a032c44300da0d44032406d88861c8c1a8868900da102c0588682811307cc02985a508860d4403280af0869017e0d6805f010e0222020c04106460272044c1bd0ad61ce40e2405f80a6017c0d1801f0111014e00580528113068c2b2405f8d42110c0d6805f06a20194042c223086e1854166806b013a0dac19182f90082102c089800507361282032c1ad044610dc30a809d06460104205842f0c360c2a02fc72306a210e4036843507be0f7406b402584520094255404188620f7407c80398666030a014c207001b06b40eb86428017003401f800d0016182c0148039083e19940d681a1008a15b201cc00d007e00340208039001a002c3058665040e1b6c214832904920034005860b0cca06b410381a10ada182436a8302808306b4006820f008100a6006803f001a083c005860b035a00a4022856d0d9e1822022c3c508a100a6006800b0c16199401485ff084a081c01cc553034e13442c44029835a00341078038801b0004006402387960cf4338400d808a0034011820f0051008e10786650d16008c06285bd040e017a011c20f0112199434581dd00160b5c11380ab01a60214186810d084210d41a4806506b6008a032c06509b9008e0d68022821b199416b843d0d1606dc0c78340815706b4103843d0db6032c219818f07ba03e202fc68b087a017a044c1ad0cca1a2c0eb86bd03420c04103810503920184041847d00cb188c35081ad0b12008a022c00b0b32002c1078045010e15aa022c1ad0d9e181a006c20f00160114005820f001a16ac37c85a8801b083c005800d0b3200a637c8596801b06cc005800d041e0b5c032820f0016021c2b581bd043e1af402584db032a1ce4014408787360e5c2ec86070bc2180a032c43d03ea10d42198427036e0d4c1ee8289028a0d0202fc435086606dc1a983dd041901160b2800d8806103c2d5400b8016003401fc0010b350036000800b007e103c205840d001a163428785930b0a14a406283170422084c14984ff0836141c28284b108ce13841af80c5046201441f7846f09b2131c04382b9015609ac15e403f8002002c0068593062e031410784ff0692165c1ef843a801b0004005820f00be0784206840b011214a2005c20f007e0fe4022810d041e002c108821300c9002e086800b0a221684006410d807e083c06040e98a0e12c4233822f04610306221840b081a0d4421c83df0182035e002811309a503060e780890d4102c6221835108720f841ef804b081610340eb86bd032a1584092808905060744014c029027102be2848089039e1502044c44306a201b6161833308720da41f0861480d71854199809c807f083c01f81ad008b00e42ff8609018a011439086cf0a0e15b4233822e807f083c01f821104260594032c1ad00461c840628317008a141c281850509fe119c26684e1055e007416c835f052a09a402886d2807f002c28885a100be00362d280c5008a059c032803f001a1c82022c58f008a12aa032c317018a129401e84ab09ba062c2c7405f841e0592021c141027e0c24086400b8016083c02185df018a0bf426e804581421c82021c0c10bd5009605084188017002c06281af041e00942078040804b002c06281af041e0094020c5ff0073182436782db0ad9009600580c5035e083c0b280238bf61b3c160401f81ce13e2005c1cf00150036283850508ce138400e806b0c65002e012820f00160114020816702d208c425584ad0c46028423f841908361c841dd83b9001a007c2e6840f0375007e11884ad08fe008c1cd84ab014210641dc83bb0cfa07fc2478281098211b425c8039049a055423080e90539003633e81ff01ae01b40dd808905ba1304006826d061d002e01281af041e002c11884ab095a028423f8419083607fc33e8721003a1a841dd83b903e6007c1cd80230dc6020c095812700ca010c20782590bfd010e0f481bb027611cc310401f803a083c06b806d0105002e01281dd041e) (ReplayFast.packedGroup 6 0x10940db8325021d00262ff85fd0002164c0048663040e07d408a85b30a62002c2f785fd080610f4000859303620b442008379016a108c1e5805f021d00260008593022a16cc298800b0bde097c0448008802f00240a68016822b00042c985fd03fa05342644113880a00a403a83b0803f01ac00f410d806a03b2038c03500e1040e2f7800b0a61016611b816d00b1021617b82f28007000426a824305060a2c25b81ad010a000a04ec09d000503fe34f800280db01b400140f58b92000a022c045000500ae015800281e71cfc00140f18d9e000a077c6cd000503ae320800281d303c4001407b80f6000a072c129000500be017800281c70f6400140498092000a06ec71b00050366382800281af12f400140d588aa000a069c67b0005032636a8002818b1b4400140c38df2000a060c67f000502de37b80028167177400140b18e02000a057c6cb000502b627d800281570d1c00140a98dfe000a053c6f1000502963798002812f1ad400140958246000a043c11b00050206090800280fb098c001407587b6000a035c3770005013e08f800280830e3c001403f8722000a01dc38d000500d61ef800280530dd4001402386de000a00fc1b50801000e0018040802f01e40e6401382ba05ac0a540038026000c10d86088007004c00181ad03aa072403384d3020a00fa001c535003e17cc0098003014e005c26481fd033a181a00bc003002e134a001c01f00260754001807d03f600a200fc01303aa06b400f82f70bae008c30381fd038e01e426986630685008e00f82f50bf6004c10b854f063614d405e82f70dd2141c282846709c20d7c2eb839506c609bc300808100c2014200fc023003e01e4269801303aa00a633186610cae15a2011c01f002607bc0fe81f9038616a4303857f00461674304807909a603540308013042e153c168853503aa06b42f285c70a36086c02b86bd01c615a4200808705560cac1c485fb0c0203bc01a40238046093c12d81030bad008e00f807909a60b4400981ad0c12086c043805701c6100200fc2d1002607540d681c905d20b9c15281ed00ea1822009c5b7014a18240d680150052004c32b856903ae1cc405681c5039201e42698119009600e409a802d0076082a009c609002617ec0118265003d00a630480130bf600a42b48609002617ec0d6809505a2013c035807909a60dcc158840105ca096c043406b809e01aa04ac2fb041101ae17382e90642097201fc0ab0ad1004e2db860900d602a430486650a6a00fc009800b0be600540eb80c5035a02541e583c100be189204ac6650c12108c359830d066e025c31286d9012a00961a4820f004900fe00585f3035a15a41b183970c020f1401f8255037e1a4c031823c815316dc3038535001617cc00e80150a9d01ae05485f3002a153c2db843d0c0e14d400ec01d00d6121a056c0f7020a134a055c39702ee1802052c0a50be5021e2068086815316dc052c00b0a69027e2dd85b7073616bc1cb82630dee16d204ec0a90d99025e17083fe812b102c39784328127095c15a4023865a0bec33284490c3e008c1e08093000e001411f824305c9024e17d8449065a0b1c355403d863e00f405e847d0cb1024616583f0811f0b4420081b104a501be0fe84c8802707d4204801280a306b40eb84ca806f070408880ff0486013a01ac0bd06360ee420e8507090a11e401a8037027a05f40ab4047850a0a3c1eb403b823203d200ec06f029e01ac2c781670636031437481150a0e141415780b308ce138400e835f00a2011c1f7846f07361364263803a80df01ac2c781670636031403781870dd2045427e8507055e02cc1508467090a00741f784a509b20ae417f81e302a2027a037c20f0e1a15bc06286e90afe06b436780e90aa901ae25580a10dd1006e1dc8418802b01dc04786eb035a01bc03b81c9053201dc0d6806f039200540f6824f035a01bc03b81c905a201d200ac077035a01bc0e4801b038e07cc047801504c20a1404b806b012101be04781ad00ee024c04a837305a20bac027806f08010256049808f00ee0b4424c82ea81270b44047807705ce0bdc0eb809183ca0c1c2b3408f85a206b41938339010a023c042808709a6193c07c408f80ee02241b182f70e6902260d681d70ccd021e20580d6810b01b407c8005000e0fd412086f280eb044c2a2406d881614b2035c077035a075c0cc81c9014a041407b813280cf036406e81d280af06b40ea81d28053041c17a801f00ae0992006c00b0af2003422185ef0002164400585f5035a075c03386e9083215241d98029020e07240df85a2801b002c006806580021642006c00b0bea15e40d681d70e62012c00685ef00ce019420c4067835a002c28384b10912083c16440658766023c014400d8016089c0d681d70e620d4402586d9001a0194105813703890196064806b013a0c8c05c405f812a0d4c148405d80aa06340984057856e0ff4336405384ba09d2022c11f00cd00fe1e98403078a009c35982e2805317d41dc85f0804f100c1de401f85ea0ab2009c1b30341003620787368017007c01f801f005215b4006860b0cca002c30480130bfe0314022822b09be154c1cd82070bb61b6c21486d5004d004e00f800d0c16182433282d70892008c029801301e61812014c01f001a182c0058029058a154a029c01f0c12))) (q (ReplayFast.packedGroup 6 0x3f41ae803f06ba03bc3328071021e032a00fc0fd00a1005e2ad855f002e081c022800b016201dc19d806f0c95005e3508665015a06b42af8085016200a41e083cb015e03e419282d3025a007c0158107002e09c4020c0a901dd00a60568425084607d419b83250d0600a408980c501c20102057c1ad07820f2c1f480f9015e0c9408386e0810b06b42af808501de03f403880cb007e0f2c07a80f8810b157c07786650182030c065855b041e0d2405f864509ca12c411180850459043e1e5810e810f021c350410780f2000a056c107015a04e2077c0010b3603bc099856c8243002c022411f8a6e002c2fa41178a56002c2e8410f81ea1a0a06bc5f101ae16d2023c2a705560b92020c14f0081005e0a780468023005c008400d829e0032086c14f0415041e1e6801081d307c400840e38336004205cc203002102de0fc801080d701ac25f40b381621642056c205002102761e380b281270284092407d814204a2022c539006a011403e852b072a0e6c29980eb0a3d011629c80b7008a00de29983970a3d00be04e800f8b3600dc2c581210d0e0bdc1a980ad005e14a404984d50c7a003c05c4037872a0e6c2ca80370aad001e03e81e4800b001c002824081af002c29940d185060a2c08b40ab809e038a04ec5910016148a042c17b01ad01061d6814902e60102037c3f7080a101c04982ea80d7095c03c82e880cf0b4408082e68087028408f40198086043a008c0190022075409b40118032160c10d80110aea0e6c2aa8063834a0272008c06b00c6019c253807d00de074c04a8011009501be0d6813680c70064031806f026d016602c823480df00642648521003201bc2c080850372056c18f81ad03a602542c18445006a065c21c810706921c92042c019000215bc0358057010a1554055839b0ae902ae05580190af200042b7821703aa04342c1849f088a03a4068410d815601ac000856f0032075404a81068157065c00c4085800215bc0d680f100d70064031c21b0b05014605080a88033000400c857500d6049c2bc856f0b060054042857d021a082c110840f015606b40eb80510d7a018a086c1270af215bc00c8575021a02ae1cd8554810b00641ca857480d701ac201858280d7049c2bc82d10ade00642ba81ad015604d200cc1270af202142c1840305a20bdc00c4039810201ac01c410d83ae198c0868198810b049c2bc856f010a14f400a8582810b16042b881270af20214290401980320cdc1928527005204b409bc0010add006600f8019094d04d61ca857c821b01e425340cd80920332083c05f019b033411d40478d62011a008c2cb0021036608082d101b1021600e808481df18440838539001617dc05a80770aa6018405d81ad03ae118c25686c5041e03ba083c5bb009e18440ed40b984f20a7c13b406581620192059c383053e0faa058c0b10172041c059810d026902e62b185f702be138c058c0b90be204dc20b80b10b6217dc297800d01cb0e5c2b140b18bee04dc05c8197006a105c05882a301ca0f5a09bc5f50bee199401a807101da04da092c0e70871036607382f2817303642b180b90bee00d434740d9824a036420841398cca109205cc0b9021b04342fb40cd819a012a09bc3cb030102e61e783c3017104d61df83c7017104ce228802300020e6c2cd85db012e02042b984b682630864025809500ad026e128809a821f0b4c081860c810b0b4403e810f010904b60d6840082430b4409040eb809e03aa095c007000a000a094c0e70195049e290800b0ae1048e17b802b00fa03241828092822b00d406a402785a201b40118026805b00b4025410f81fa010c087807d0192024c13940df81be034c08a412180fa021202dc00900b6045208fc0e70db1023e015808e80a70a1402940d186ae034208dc3570689045e1ab833e80130d9c004411586ca0022066c0cd0011043e1a6800882070c84004410185ea002207ec2c7001103d61a7800881cf0d4400440df85860022069c32b001102862218008810f0cbc004405f889e002202ec32d00110126223800880870bec004403f80ea1aa201cc07d007d00de01180fe801300dc27c8009079202cc07e80d2806f010c00480178202075c027805c8013002420b80010b2614c402485b3001617bc01c80370aca17fc02f801503ae082c00b40378a6201242d9800b0bde00042c9857b010e00dc08a4087801214c402485b3001617bc2bd84ab014210641cd83b30772174c2fc80230d2500e604380390aca0e5c2fc809706c100e60008593035e021c2ff81d7007102d60d684ce810f021c2fc83970169021e04380b5809e1592043c0e70bfd017e035808701e9012602485f90bfe02dc222803504360bc421c4049872e15941ca80490ba500de00a85fe804f1c5412e40098bfa00042c980090b6607f42258037004e0cf4194820d021e144a01bc0090b6617f422580010b2607f401b84270856101c0874027804e00242d985fd000207dc2c94027804e00042c985fd001216cc0fe8405080e083405a80378896135a013c5fd0002164c00485b303fa061400485b30bfa00042c9825f036207f426480df0c7d00262ff8103001217e40008593035a17f4201805f078a009c05a803705be13aa004c00909ed04562de8108819700d421840098002164c0eb800880bf17f42ff835d0196) (q (ReplayFast.packedGroup 6 0x20400a4005800a00040038009001e002c0064009800a003c004800b807a0112004c1b900fa02ca003c0010006001c007800d0242006a003c00f03aa027c003808509920614012802104660064004805f0026005c06880290065000e027802700050006007800100d200ac00d400180160004008858b0736155a008c04f00620764025801d00a900160248023002201440178004806b008c01a402b802200aa007c001001d000e0eb8002802b00dc26d400f801e06b400a40038156000a01bc06d000500be04e8002805b0914001402b81d6000a011c0230005009e04b800280431984001401d81ba000a00cc1110005005e0b88002802b000c011801100a6001431f4007814204c2001c007072e005c001801500fa00aa00bc007072e00042ab801580060214031400b8022065c010400980e60a32001c015002e0024001800700160e542ec801d0a55002e00580650cca002400180bf002202c404a820f0692009c0ca84af0082138415d4017805e002c090800d002203cc08380168007002c0038015005e000c02680190022005a001c02d003201ac05a80f7000500b61ca8116802f0b4417b80d502460ba200ac00b000e00042c381ad03ae00e41ca8071005a16ba005c0150cca011c022800b0002155c00b80650a3a10940db8174802b002401b80470ab615ac0058001011e155c00b8015038e007400c402b802e0092004c02b0012017c042803a805307bc03b8192801300a402b8029010e01e4017800880530134004c009000e06540288395002200a42d74039823a00e2021c00b0a3d002602880470086147c004800a80af0144004404d82420032004c02b0202037c03a812b0206002402d80988087011c28f80010016010c2ab4047872e001a010c07d01220a8c0574007800e00042ca4007800e180c01080ad0b69001e2998007004201f42da4007800e00842da8085005600ee008808a800f00842da8047013e0c6c05e84ff069200ec04283f500b2159c003806e808f00842da8025810a015a010c22701ae14cc0108047004a00ac02e801d0c061994026806508450096023853300420094033801d0c06199403f402585a2011c299808f00c2041c0128101003a180c33280a6804b02ec041847f095a08ac1078025003a180c332806501250096342809301be01ea010c0210206034c051808f00f60b4420083a90d0a02a2010c047017e00842b38533011e00743018325066e028c332830d05a210041bc83a9020e066421080248043011c18680210a6602fc08484af09c20074301835b0cca0d2403fc065016d011e11380d700fe159c04480470136028c06481e4811301fc2b3822701ae02e437081e480ff089c05c80b5020a03dc25f40398112074a010c2270072042c01080a50172023c0e540218072042c06081d7016a01840838533023202ec071812f00421af4107807f011a1b1201cc0c10ace0e6c01c85d48183089c06b40b98032035a057c0110432001405740b780220252047c1ad005d00960478025012902c6008808e805f000401740af802201f40474027890e009a03cc01900cd01d603c807480f701ec03c80a280770214049400587ea01ec03c8005007502b6225866500220214047406383b2018a021c019008501d603a80a98056025204cc099019d029605c86a080e701cc35040a1818e1a8204fc1fb0d41026e19c86a0812b10c40774093886a03ba047c43301dd022e21c80ee8113088c0774085843603ba03ec44501dd01ee20680ee80f3102c0774077881e03ba038c1d700f501be05280ee80db008c2b9406b80f2022202cc1ad01e1004e06d8012801b00342d8405783aa016402b4053850e014a034c1210019019621e80ee80bb0d4c0774035822a03ba006c00d011600340af8563004603fc0774011806a03ba006c5f101ca0044077852f001a10f4032401180021644008841080a30284077404980fa03ba01cc03905a20bdc0354047864e1a82021c08700cd00fe08f85b88057039c077402981fa0fc2013c02701dd002e2ad800b0ac5009e073840306ba032a00fc1170b5d006e04f855a803301dc350401581de15ac00c851f0016007400a4017802e03ba00cc1d50ab5005e28f80170ab607f42b580b7005200d400c85670772106428284e103aa086c28080950322065c1a485ad0199006601a80170ab6111400c81fd0052026400f8563004603b404e82d10036026c08d81c305cd006e07380430196037c1d24019803e158c0808029002e156c0fe856b0a3e0c6c05e84ff069203bc01a8190802f009c00b855903ea15ac0748029003e147c00e85630036159c12a801902c61a940698682804f157c00b8559035e007c2b183950ace156401180ef081e18fa00bc01f0ac6005c013805d007e005c00f81010ac5009e0d680ef03ba089c0148099021a005c00f85630202036407d82d10cf201b42af83950ace008c01387150712011c34140178052005c015856a802f03bc0248567060e099c113843d002d01260778403087a0f14038403f8cca023a015c01d0a3d00a6077801f002b158c00a86a0803f00a42ad81fd03f615ac350851f00d2007c07780e70092075410d8501087205e402581a9019900a6005851e803f0c640b0401b872a157c014856b01de00d400f817b0036141c2588229041e024a014c3950abe) (ReplayFast.packedGroup 1 0xa000401a8003001e00b4021839b003d0016000800f0006001401f856b070a06b404281d503a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2369179 : (runProg 5 (evenMask 217) (s2369179,get4 s2369179 0) p2369179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h64 h75 h91 h107 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u52 := (R (R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u116 := (R u52 Z2647 52)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have good : Claims4 f s2369179 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1542,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4153 u51 51)⟩,⟨(R (R Z568 u11 11) u44 44),(R u101 Z1889 101),Z3437,(R (R Z568 u11 11) u44 44)⟩,⟨Z901,(R (R Z2299 u41 41) u61 61),Z3875,Z901⟩,⟨Z1187,(R (R Z2566 u49 49) u58 58),Z4015,Z1187⟩⟩,⟨⟨Z141,(R u91 Z1592 91),Z3200,Z141⟩,⟨(R Z678 u30 30),(R u101 Z1933 101),Z3589,(R Z678 u30 30)⟩,⟨(R u91 Z958 91),Z2356,(R Z3941 u76 76),(R u91 Z958 91)⟩,⟨(R u120 Z1224 120),(R (R Z2722 u49 49) u61 61),Z4054,(R u120 Z1224 120)⟩⟩,⟨⟨(R u7 Z305 7),(R u101 (R u65 Z1698 65) 101),Z3294,(R u7 Z305 7)⟩,⟨Z775,(R u120 Z2049 120),Z3665,Z775⟩,⟨Z1032,Z2377,Z3964,Z1032⟩,⟨Z1319,(R u120 Z2781 120),Z4089,Z1319⟩⟩,⟨⟨Z440,Z1761,Z3331,Z440⟩,⟨(R u65 Z849 65),Z2150,Z3762,(R u65 Z849 65)⟩,⟨Z1123,Z2463,Z3989,Z1123⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R u120 Z2841 120),Z4120,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1547,(R u121 Z3138 121),(R (R Z4161 u51 51) u63 63)⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1895 101),Z3481,(R (R Z572 u28 28) u44 44)⟩,⟨Z906,(R u101 Z2311 101),Z3881,Z906⟩,⟨Z1199,(R Z2592 u122 122),Z4021,Z1199⟩⟩,⟨⟨Z179,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3209 u122 122),Z179⟩,⟨Z700,(R u101 Z1938 101),Z3614,Z700⟩,⟨(R u52 Z983 52),Z2365,(R Z3947 u76 76),(R u52 Z983 52)⟩,⟨(R u120 Z1228 120),(R u101 Z2738 101),(R Z4060 u51 51),(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z321 71),Z1726,(R u120 Z3304 120),(R u71 Z321 71)⟩,⟨Z799,Z2055,Z3690,Z799⟩,⟨(R Z1070 u69 69),Z2382,Z3971,(R Z1070 u69 69)⟩,⟨(R Z1338 u122 122),(R u120 Z2792 120),(R Z4094 u51 51),(R Z1338 u122 122)⟩⟩,⟨⟨Z453,(R u52 Z1830 52),Z3372,Z453⟩,⟨Z865,(R Z2167 u122 122),Z3799,Z865⟩,⟨(R u7 Z1143 7),Z2485,(R Z3994 u51 51),(R u7 Z1143 7)⟩,⟨Z1495,(R u120 Z2889 120),Z4129,Z1495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1555,(R u121 Z3149 121),(R u65 Z64 65)⟩,⟨Z609,(R u101 (R Z1904 u69 69) 101),Z3534,Z609⟩,⟨Z910,Z2332,Z3907,Z910⟩,⟨(R u120 Z1212 120),(R (R Z2644 u116 116) u123 123),Z4025,(R u120 Z1212 120)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3258 u123 123),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z719 7),(R u37 (R u7 Z1974 7) 37),Z3619,(R u7 Z719 7)⟩,⟨(R Z1018 u116 116),Z2369,(R Z3953 u76 76),(R Z1018 u116 116)⟩,⟨(R u121 Z1270 121),Z2748,Z4070,(R u121 Z1270 121)⟩⟩,⟨⟨(R u7 Z344 7),Z1750,(R Z3313 u124 124),(R u7 Z344 7)⟩,⟨(R (R Z806 u76 76) u79 79),(R u121 (R u107 Z2093 107) 121),Z3715,(R (R Z806 u76 76) u79 79)⟩,⟨Z1079,(R u107 Z2414 107),Z3978,Z1079⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2796,Z4105,(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨Z459,Z1855,Z3384,Z459⟩,⟨Z879,(R u107 (R u75 Z2214 75) 107),Z3823,Z879⟩,⟨(R u71 Z1165 71),(R u121 Z2519 121),Z4002,(R u71 Z1165 71)⟩,⟨Z1531,(R u120 (R Z2910 u116 116) 120),Z4134,Z1531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u91 Z1584 91),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R u65 Z70 65)⟩,⟨Z652,(R u37 Z1911 37),Z3566,Z652⟩,⟨(R u91 Z945 91),Z2342,Z3927,(R u91 Z945 91)⟩,⟨Z1220,(R u52 Z2663 52),Z4032,Z1220⟩⟩,⟨⟨(R Z269 u5 5),Z1656,(R Z3262 u123 123),(R Z269 u5 5)⟩,⟨Z765,(R u101 (R u71 Z2000 71) 101),Z3635,Z765⟩,⟨(R Z1022 u116 116),Z2373,(R (R Z3959 u63 63) u76 76),(R Z1022 u116 116)⟩,⟨Z1288,Z2771,Z4077,Z1288⟩⟩,⟨⟨(R u71 Z368 71),Z1754,Z3322,(R u71 Z368 71)⟩,⟨(R u65 Z840 65),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3754,(R u65 Z840 65)⟩,⟨(R Z1101 u30 30),(R (R Z2456 u44 44) u64 64),Z3983,(R Z1101 u30 30)⟩,⟨(R u91 Z1425 91),(R (R (R Z2831 u51 51) u56 56) u63 63),Z4112,(R u91 Z1425 91)⟩⟩,⟨⟨Z486,(R Z1869 u116 116),Z3403,Z486⟩,⟨Z894,(R u107 Z2254 107),Z3866,Z894⟩,⟨(R u71 Z1174 71),(R u121 Z2532 121),Z4008,(R u71 Z1174 71)⟩,⟨Z1537,(R u121 Z2941 121),Z4147,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1543,(R u121 Z3132 121),Z4156⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u101 Z1890 101),Z3439,(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z903,(R u101 Z2304 101),Z3876,Z903⟩,⟨Z1193,(R (R Z2588 u116 116) u122 122),(R Z4016 u63 63),Z1193⟩⟩,⟨⟨Z155,(R u91 Z1597 91),(R Z3205 u122 122),Z155⟩,⟨Z690,(R u101 Z1934 101),Z3608,Z690⟩,⟨(R u91 Z961 91),Z2359,(R Z3942 u76 76),(R u91 Z961 91)⟩,⟨Z1225,(R u101 Z2729 101),Z4055,Z1225⟩⟩,⟨⟨(R u7 Z311 7),(R u101 (R u65 Z1703 65) 101),(R u120 Z3298 120),(R u7 Z311 7)⟩,⟨Z776,(R u120 Z2051 120),Z3668,Z776⟩,⟨Z1051,Z2378,Z3965,Z1051⟩,⟨Z1331,(R u120 Z2783 120),Z4090,Z1331⟩⟩,⟨⟨Z443,(R u107 Z1799 107),Z3333,Z443⟩,⟨(R u65 Z853 65),Z2154,Z3763,(R u65 Z853 65)⟩,⟨Z1126,Z2465,Z3990,Z1126⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z2843,Z4121,(R (R (R Z1472 u25 25) u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1550,(R u121 Z3142 121),(R Z4167 u63 63)⟩,⟨Z599,(R u101 Z1898 101),Z3505,Z599⟩,⟨Z907,Z2325,Z3899,Z907⟩,⟨(R Z1205 u56 56),(R (R Z2593 u116 116) u122 122),Z4022,(R Z1205 u56 56)⟩⟩,⟨⟨Z183,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3210 u122 122),Z183⟩,⟨Z701,(R u101 Z1939 101),Z3615,Z701⟩,⟨(R u52 Z986 52),Z2366,(R Z3948 u76 76),(R u52 Z986 52)⟩,⟨Z1229,(R u101 Z2740 101),Z4063,Z1229⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1727,(R u120 Z3305 120),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z800,(R u120 Z2056 120),Z3708,Z800⟩,⟨(R Z1072 u69 69),(R (R Z2408 u43 43) u63 63),Z3973,(R Z1072 u69 69)⟩,⟨(R Z1339 u122 122),(R u120 Z2793 120),Z4100,(R Z1339 u122 122)⟩⟩,⟨⟨Z454,Z1831,Z3373,Z454⟩,⟨Z873,(R Z2168 u122 122),Z3801,Z873⟩,⟨(R u71 Z1158 71),Z2486,Z3997,(R u71 Z1158 71)⟩,⟨Z1496,(R u120 (R Z2906 u116 116) 120),(R Z4130 u63 63),Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1556,(R u121 Z3150 121),(R u65 Z65 65)⟩,⟨Z635,Z1905,Z3550,Z635⟩,⟨Z911,Z2335,Z3909,Z911⟩,⟨Z1213,(R (R Z2645 u116 116) u123 123),Z4027,Z1213⟩⟩,⟨⟨Z247,Z1653,(R Z3259 u123 123),Z247⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1988 71) 101),Z3620,(R u7 Z725 7)⟩,⟨(R Z1019 u116 116),Z2370,(R Z3954 u76 76),(R Z1019 u116 116)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2753,Z4072,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z1751,Z3318,(R u71 Z361 71)⟩,⟨(R (R Z807 u76 76) u79 79),(R u121 Z2096 121),Z3733,(R (R Z807 u76 76) u79 79)⟩,⟨Z1089,(R u107 Z2420 107),(R Z3979 u63 63),Z1089⟩,⟨(R (R u91 Z1389 91) u123 123),Z2797,Z4107,(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨Z483,(R Z1865 u116 116),Z3385,Z483⟩,⟨Z882,(R (R u107 Z2217 107) u123 123),Z3830,Z882⟩,⟨(R u71 Z1167 71),(R u121 Z2523 121),Z4004,(R u71 Z1167 71)⟩,⟨Z1532,(R u120 (R Z2911 u116 116) 120),(R Z4135 u51 51),Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u91 Z1586 91),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R u65 Z71 65)⟩,⟨Z661,(R u37 Z1912 37),Z3568,Z661⟩,⟨Z947,Z2345,(R Z3929 u51 51),Z947⟩,⟨(R u120 Z1221 120),(R u60 (R u52 Z2667 52) 60),(R Z4033 u63 63),(R u120 Z1221 120)⟩⟩,⟨⟨Z287,Z1657,(R Z3263 u123 123),Z287⟩,⟨Z770,Z2011,Z3641,Z770⟩,⟨Z1023,Z2374,Z3960,Z1023⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2773,(R Z4078 u63 63),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z1755,Z3323,(R u71 Z369 71)⟩,⟨(R u65 Z843 65),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3756,(R u65 Z843 65)⟩,⟨(R Z1102 u30 30),(R (R Z2458 u44 44) u64 64),Z3984,(R Z1102 u30 30)⟩,⟨Z1431,(R u120 Z2833 120),(R Z4113 u63 63),Z1431⟩⟩,⟨⟨(R (R Z487 u73 73) u76 76),(R Z1870 u116 116),Z3432,(R (R Z487 u73 73) u76 76)⟩,⟨Z895,Z2260,Z3868,Z895⟩,⟨Z1182,Z2541,Z4010,Z1182⟩,⟨Z1538,(R u121 Z2942 121),(R Z4148 u51 51),Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1544,(R u121 Z3136 121),(R Z4157 u63 63)⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u101 Z1891 101),Z3458,(R (R (R Z570 u11 11) u28 28) u44 44)⟩,⟨Z904,(R u101 Z2307 101),Z3878,Z904⟩,⟨Z1194,(R (R Z2589 u116 116) u122 122),Z4018,Z1194⟩⟩,⟨⟨Z158,(R Z1603 u79 79),(R Z3206 u122 122),Z158⟩,⟨Z694,(R u101 Z1936 101),Z3610,Z694⟩,⟨Z970,Z2361,(R Z3944 u76 76),Z970⟩,⟨(R u120 Z1226 120),(R u101 Z2734 101),Z4058,(R u120 Z1226 120)⟩⟩,⟨⟨(R u7 Z312 7),(R u101 (R u65 Z1704 65) 101),(R u120 Z3299 120),(R u7 Z312 7)⟩,⟨Z777,Z2052,Z3670,Z777⟩,⟨Z1054,Z2379,Z3967,Z1054⟩,⟨(R Z1336 u122 122),(R u120 Z2790 120),Z4092,(R Z1336 u122 122)⟩⟩,⟨⟨Z444,(R Z1814 u67 67),Z3337,Z444⟩,⟨Z859,(R Z2164 u122 122),Z3764,Z859⟩,⟨Z1128,Z2482,Z3992,Z1128⟩,⟨Z1474,Z2850,(R Z4122 u51 51),Z1474⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1551,(R u121 Z3143 121),(R u1 Z39 1)⟩,⟨Z602,(R u101 Z1899 101),Z3506,Z602⟩,⟨Z908,Z2329,Z3901,Z908⟩,⟨Z1209,(R (R Z2641 u116 116) u123 123),Z4023,Z1209⟩⟩,⟨⟨Z186,(R (R Z1630 u30 30) u64 64),Z3251,Z186⟩,⟨Z702,(R u37 (R u7 Z1962 7) 37),Z3616,Z702⟩,⟨(R u52 Z989 52),Z2367,(R Z3950 u76 76),(R u52 Z989 52)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u101 Z2742 101),(R Z4064 u63 63),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z334,Z1735,Z3306,Z334⟩,⟨Z804,(R u120 Z2057 120),Z3710,Z804⟩,⟨(R Z1073 u69 69),(R u107 Z2409 107),Z3974,(R Z1073 u69 69)⟩,⟨(R Z1340 u122 122),(R u120 Z2794 120),(R Z4101 u63 63),(R Z1340 u122 122)⟩⟩,⟨⟨Z455,(R u52 Z1834 52),Z3380,Z455⟩,⟨Z875,(R Z2169 u122 122),Z3813,Z875⟩,⟨(R u71 Z1161 71),Z2487,(R Z3998 u63 63),(R u71 Z1161 71)⟩,⟨Z1498,(R u120 (R Z2907 u116 116) 120),(R Z4131 u63 63),Z1498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1579 u27 27) u63 63),Z3155,(R u65 Z68 65)⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u37 Z1906 37),Z3551,(R (R (R Z646 u69 69) u73 73) u79 79)⟩,⟨Z915,Z2336,Z3911,Z915⟩,⟨(R u120 Z1215 120),(R u60 (R u52 Z2661 52) 60),Z4028,(R u120 Z1215 120)⟩⟩,⟨⟨Z261,Z1654,(R Z3260 u123 123),Z261⟩,⟨Z758,(R u101 (R u71 Z1997 71) 101),Z3632,Z758⟩,⟨(R Z1020 u116 116),Z2371,(R (R Z3955 u51 51) u76 76),(R Z1020 u116 116)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2758,Z4073,(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z1752,Z3319,(R u71 Z366 71)⟩,⟨Z811,(R u121 (R u107 Z2102 107) 121),Z3739,Z811⟩,⟨(R Z1097 u30 30),(R Z2432 u79 79),Z3980,(R Z1097 u30 30)⟩,⟨(R u91 Z1421 91),Z2798,Z4108,(R u91 Z1421 91)⟩⟩,⟨⟨Z484,(R Z1867 u116 116),Z3386,Z484⟩,⟨Z891,(R u107 Z2250 107),Z3854,Z891⟩,⟨(R u71 Z1169 71),(R u121 Z2525 121),Z4005,(R u71 Z1169 71)⟩,⟨Z1533,(R u121 Z2939 121),Z4138,Z1533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1588,(R (R (R Z3183 u30 30) u58 58) u61 61),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z675 u30 30),(R u37 Z1913 37),Z3569,(R Z675 u30 30)⟩,⟨(R u91 Z948 91),Z2346,(R Z3937 u63 63),(R u91 Z948 91)⟩,⟨Z1222,(R (R u52 (R Z2670 u51 51) 52) u56 56),Z4052,Z1222⟩⟩,⟨⟨Z293,(R u37 (R u1 Z1666 1) 37),(R u120 Z3292 120),Z293⟩,⟨Z771,(R Z2034 u56 56),Z3661,Z771⟩,⟨Z1025,Z2375,Z3961,Z1025⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z2776 u56 56),Z4080,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),Z1758,Z3325,(R u71 Z370 71)⟩,⟨(R u65 Z845 65),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3759,(R u65 Z845 65)⟩,⟨Z1103,(R (R Z2460 u44 44) u64 64),Z3986,Z1103⟩,⟨Z1447,(R u120 Z2834 120),Z4115,Z1447⟩⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R u37 Z1875 37),Z3433,(R (R Z488 u73 73) u76 76)⟩,⟨Z897,(R u37 Z2278 37),Z3873,Z897⟩,⟨Z1183,(R u52 Z2553 52),Z4011,Z1183⟩,⟨Z1539,(R u121 Z2943 121),Z4151,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1545,(R u121 Z3137 121),(R Z4160 u51 51)⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u101 Z1892 101),Z3477,(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨Z905,(R u101 Z2310 101),Z3879,Z905⟩,⟨Z1196,(R (R Z2591 u116 116) u122 122),Z4019,Z1196⟩⟩,⟨⟨Z161,Z1606,(R Z3207 u122 122),Z161⟩,⟨Z699,(R u101 Z1937 101),Z3613,Z699⟩,⟨(R u52 Z980 52),Z2362,(R Z3945 u76 76),(R u52 Z980 52)⟩,⟨(R u120 Z1227 120),(R u101 Z2736 101),Z4059,(R u120 Z1227 120)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1712,Z3300,(R u7 (R Z317 u5 5) 7)⟩,⟨Z798,(R u120 Z2054 120),Z3689,Z798⟩,⟨Z1058,Z2381,Z3968,Z1058⟩,⟨(R Z1337 u122 122),(R u120 Z2791 120),(R Z4093 u51 51),(R Z1337 u122 122)⟩⟩,⟨⟨Z452,Z1818,Z3339,Z452⟩,⟨Z864,(R Z2166 u122 122),Z3780,Z864⟩,⟨(R u7 Z1137 7),Z2484,Z3993,(R u7 Z1137 7)⟩,⟨Z1475,(R u120 Z2888 120),(R Z4123 u51 51),Z1475⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1553,(R u121 Z3144 121),(R u65 Z63 65)⟩,⟨Z605,(R u101 Z1901 101),Z3528,Z605⟩,⟨Z909,Z2330,Z3903,Z909⟩,⟨Z1210,(R (R Z2642 u116 116) u123 123),Z4024,Z1210⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R (R Z1631 u28 28) u64 64),Z3252,(R (R Z188 u67 67) u76 76)⟩,⟨Z704,(R u37 (R u7 Z1973 7) 37),Z3618,Z704⟩,⟨Z1017,Z2368,(R Z3951 u76 76),Z1017⟩,⟨(R u121 Z1268 121),(R u101 Z2746 101),Z4067,(R u121 Z1268 121)⟩⟩,⟨⟨(R u7 Z340 7),Z1749,(R u120 Z3310 120),(R u7 Z340 7)⟩,⟨(R (R Z805 u76 76) u79 79),Z2059,Z3713,(R (R Z805 u76 76) u79 79)⟩,⟨Z1076,Z2411,(R Z3975 u51 51),Z1076⟩,⟨(R u91 (R u75 Z1381 75) 91),(R u120 Z2795 120),(R Z4102 u63 63),(R u91 (R u75 Z1381 75) 91)⟩⟩,⟨⟨Z456,(R u52 Z1837 52),Z3382,Z456⟩,⟨Z877,(R u107 (R u75 Z2205 75) 107),Z3820,Z877⟩,⟨(R u71 Z1163 71),(R u121 Z2516 121),Z3999,(R u71 Z1163 71)⟩,⟨Z1527,(R u120 Z2909 120),Z4133,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u91 Z1580 91),Z3158,(R u65 Z69 65)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u37 Z1910 37),Z3564,(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨(R (R Z942 u27 27) u51 51),Z2341,Z3925,(R (R Z942 u27 27) u51 51)⟩,⟨(R u120 Z1217 120),(R u60 (R u52 Z2662 52) 60),(R Z4029 u51 51),(R u120 Z1217 120)⟩⟩,⟨⟨Z264,Z1655,Z3261,Z264⟩,⟨Z764,(R u101 (R u71 Z1999 71) 101),Z3633,Z764⟩,⟨(R Z1021 u116 116),Z2372,(R Z3958 u76 76),(R Z1021 u116 116)⟩,⟨(R u121 Z1279 121),Z2762,(R Z4074 u51 51),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z367 71),Z1753,Z3321,(R u71 Z367 71)⟩,⟨(R (R Z833 u25 25) u49 49),Z2117,Z3750,(R (R Z833 u25 25) u49 49)⟩,⟨(R Z1098 u30 30),Z2435,Z3981,(R Z1098 u30 30)⟩,⟨(R u91 Z1422 91),Z2804,(R Z4109 u51 51),(R u91 Z1422 91)⟩⟩,⟨⟨Z485,(R Z1868 u116 116),Z3388,Z485⟩,⟨Z892,(R u107 Z2251 107),Z3861,Z892⟩,⟨(R u71 Z1171 71),(R u121 Z2529 121),Z4007,(R u71 Z1171 71)⟩,⟨Z1534,(R u121 Z2940 121),(R Z4139 u63 63),Z1534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u91 Z1590 91),Z3199,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z676 u30 30),(R u101 Z1932 101),Z3570,(R Z676 u30 30)⟩,⟨(R u91 Z952 91),Z2348,(R Z3940 u76 76),(R u91 Z952 91)⟩,⟨(R u120 Z1223 120),(R u37 Z2710 37),Z4053,(R u120 Z1223 120)⟩⟩,⟨⟨(R u7 Z304 7),(R u101 (R u65 Z1692 65) 101),Z3293,(R u7 Z304 7)⟩,⟨Z774,Z2048,Z3663,Z774⟩,⟨Z1028,Z2376,Z3962,Z1028⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u120 Z2780 120),Z4086,(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R (R (R Z410 u11 11) u25 25) u41 41),Z1760,Z3327,(R (R (R Z410 u11 11) u25 25) u41 41)⟩,⟨(R u65 Z847 65),Z2148,Z3760,(R u65 Z847 65)⟩,⟨Z1113,(R (R Z2461 u44 44) u64 64),Z3987,Z1113⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R u120 Z2837 120),Z4118,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R (R Z567 u11 11) u28 28),(R u37 (R Z1888 u5 5) 37),Z3434,(R (R Z567 u11 11) u28 28)⟩,⟨Z899,(R u37 Z2291 37),Z3874,Z899⟩,⟨Z1184,(R u52 Z2554 52),(R Z4012 u51 51),Z1184⟩,⟨Z1540,(R u121 Z2944 121),(R Z4152 u63 63),Z1540⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2369179 ok2369179)
