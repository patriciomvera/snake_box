import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2295114 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136353669906516) (lf 155653) (lf 155653)) (lf 62126769446959) (lf 6376087579) (lf 9482770506746634698944)) (node (lf 1543675923) (lf 103916399599773) (lf 1144036915530088606) (lf 3309867)) (node (lf 102265185861787) (lf 1630279) (lf 132507057627309) (lf 3408225)) (node (lf 123705863938201) (lf 5839167571) (lf 140754200232120) (lf 136349643374616))) (node (node (lf 40134926082057) (lf 132503030849709) (lf 68725987057741) (lf 3522821)) (node (lf 10182981046450943836164) (lf 69823216705567) (lf 123710025113761) (lf 3178821)) (node (lf 8117288054694580748428) (lf 128106595147913) (lf 17047609518) (lf 3506535)) (node (lf 1384489) (lf 120960776315076) (lf 208915598884972) (lf 116559507521576))) (node (node (lf 95118293082253) (lf 12819308695) (lf 123709890928845) (lf 3490065)) (node (lf 18143619751945) (lf 140200551866527) (lf 196820501119014) (lf 3293515)) (node (lf 12819095707) (lf 6241755205) (lf 141303419347177) (lf 3252619)) (node (lf 1342130966160048171) (lf 118761685827734) (lf 14093884496544902398014) (lf 1736788))) (node (node (lf 2214731785) (lf 136901614182553) (lf 69825498701855) (lf 3522845)) (node (lf 119309428072601) (lf 9445602264933595545776) (lf 62129722712109) (lf 3408215)) (node (lf 53330676293661) (lf 53331750395977) (lf 1666398940255895602) (lf 3539325)) (node (lf 1433647) (lf 119311307448473) (lf 141304358969537) (lf 116561118134336)))) (node (node (node (node (lf 4630585349) (lf 136353804124246) (lf 4630585349) (lf 4630585349)) (lf 35737416605713) (lf 14967070875) (lf 3187075)) (node (lf 1812127763) (lf 139101174472877) (lf 53332689952801) (lf 3178801)) (node (lf 51129505521685) (lf 1638599) (lf 7584211051) (lf 3514795)) (node (lf 106113677861009) (lf 5839151123) (lf 8523849851) (lf 94568469331996))) (node (node (lf 110511187435657) (lf 106114751766697) (lf 51132995575837) (lf 3211529)) (node (lf 17044108140563) (lf 106115691405487) (lf 9445746397716005126304) (lf 3227975)) (node (lf 1302559) (lf 8560262138234951729288) (lf 62129856716849) (lf 3211631)) (node (lf 26940786647049) (lf 120960574849172) (lf 141304224653533) (lf 136350717116456))) (node (node (lf 112161729937549) (lf 1507478) (lf 123709890863261) (lf 3227927)) (node (lf 1261021641035644936) (lf 35738356162593) (lf 132506789159081) (lf 3211601)) (node (lf 14966841503) (lf 7315496973) (lf 9445818464107210014928) (lf 3449251)) (node (lf 26941055082509) (lf 136903762043093) (lf 140203773386943) (lf 2031736))) (node (node (lf 5436088337) (lf 11585104751532957909034) (lf 12913288357932669026334) (lf 3309861)) (node (lf 7969822186296669536392) (lf 9445602263833815416992) (lf 8389533805) (lf 3539287)) (node (lf 53330676293649) (lf 62128917192721) (lf 1040503) (lf 3441023)) (node (lf 7449468971) (lf 136904298930329) (lf 141304224751857) (lf 136352327729216)))) (node (node (node (node (lf 4630814725) (lf 136355548954736) (lf 4630814725) (lf 4630814725)) (lf 62126769446953) (lf 68725987057755) (lf 3285391)) (node (lf 15944596496403) (lf 1135011022429847708) (lf 12986944728738600452128) (lf 3350935)) (node (lf 10478164982626875817996) (lf 40136939708425) (lf 7584210991) (lf 3424613)) (node (lf 7084274890716363292816) (lf 46734814781461) (lf 8523833451) (lf 117658213859356))) (node (node (lf 109962438312073) (lf 132504104607917) (lf 105181121531399715726917660) (lf 3195149)) (node (lf 1252047977422446610) (lf 12953575583) (lf 23891640388) (lf 3424585)) (node (lf 2080595991) (lf 181426532859980) (lf 13577312605488510795824) (lf 3375473)) (node (lf 1333091880732491784) (lf 52232641372183) (lf 140754468700348) (lf 105564659515436))) (node (node (lf 1302673) (lf 12953526425) (lf 139103053717661) (lf 3408153)) (node (lf 101715094462613) (lf 1441187619047604256) (lf 136355079848104) (lf 3293523)) (node (lf 35736342749209) (lf 15906513101) (lf 9445818464106941382832) (lf 3187075)) (node (lf 11068532859376786292772) (lf 123709622509721) (lf 1153061708313116862) (lf 109963645616186))) (node (node (lf 11879456909) (lf 12752224443) (lf 123710025195679) (lf 3326247)) (node (lf 32437673631771) (lf 5704851525) (lf 68727060930605) (lf 3178845)) (node (lf 88521357631641) (lf 123709085556937) (lf 25233924214) (lf 85772107743256)) (node (lf 91277957943850287122169894) (lf 9150562459341049888920) (lf 141304224686273) (lf 117661166649416)))) (node (node (node (lf 40133852209157) (lf 91882494582086001678942224) (lf 68725718605853) (lf 3416479)) (node (lf 46731190542357) (lf 69823350956091) (lf 123710025212065) (lf 3473729)) (node (lf 86322065875085) (lf 1477224663142154248) (lf 8523735087) (lf 3359079)) (node (lf 3020201989) (lf 1531270608053633044) (lf 8255135803) (lf 138548935098396))) (node (node (lf 42334217805837) (lf 132503030800529) (lf 123709890977949) (lf 3260687)) (node (lf 117658348617879) (lf 12819325103) (lf 195720318058532) (lf 3162443)) (node (lf 6375858207) (lf 5436448837) (lf 132507192107241) (lf 3482023)) (node (lf 1044936280432255112) (lf 12618104422856248573974) (lf 69826975096895) (lf 136350985551916))) (node (node (lf 1187857) (lf 16711622809) (lf 69825498701915) (lf 3522841)) (node (lf 119307280507017) (lf 141300197744829) (lf 13355992209000642732074) (lf 3473749)) (node (lf 35736342732825) (lf 15906611405) (lf 974899) (lf 3416479)) (node (lf 129754184654988) (lf 123709622493385) (lf 141304359002337) (lf 131953878499386))) (node (node (lf 11879587985) (lf 12752216218) (lf 140202699612375) (lf 3457321)) (node (lf 102815008792731) (lf 11953868503918762827780) (lf 7315497005) (lf 3277151)) (node (lf 123705863954585) (lf 123709085524113) (lf 3080313) (lf 105563317338136)) (node (lf 26941189365801) (lf 6241869907) (lf 141303956119745) (lf 138551887888456))))) (node (node (node (node (node (lf 17314234372) (lf 138552693194836) (lf 17314234372) (lf 17314234372)) (lf 35737416605737) (lf 104576584825608357357961242) (lf 9482770504547611443392)) (node (lf 1812111379) (lf 139100906021037) (lf 1843297) (lf 3391789)) (node (lf 119857371906203) (lf 5839069255) (lf 139104127393965) (lf 3440993)) (node (lf 106113677893777) (lf 6107603027) (lf 136904768684216) (lf 138548666662936))) (node (node (lf 9740205143287027277828) (lf 106114751783081) (lf 53332555702301) (lf 3547567)) (node (lf 117108525703317) (lf 11732417495893935505438) (lf 9445746397716005191888) (lf 3195205)) (node (lf 8117414157133615939732) (lf 8560262142083443769540) (lf 1974385) (lf 3359083)) (node (lf 26940786663461) (lf 990910679573102740) (lf 208915598884956) (lf 117659019165736))) (node (node (lf 112710479126669) (lf 12752191638) (lf 139103322218709) (lf 3195157)) (node (lf 10330320810210796666888) (lf 17114325167) (lf 196820500791334) (lf 3342667)) (node (lf 14966579355) (lf 7315497029) (lf 132507057856721) (lf 3375481)) (node (lf 1342130966965370923) (lf 122060220711062) (lf 14093884496544365527102) (lf 1753174))) (node (node (lf 3288473609) (lf 1116998273120665752) (lf 69825364451415) (lf 3178785)) (node (lf 6789122479188201341064) (lf 9445602264933595545760) (lf 8389501035) (lf 3424599)) (node (lf 35736342700049) (lf 62128917192781) (lf 8523817079) (lf 3359103)) (node (lf 3288719399) (lf 136903762026649) (lf 141304358904033) (lf 117660629778496)))) (node (node (node (node (lf 1409392645) (lf 138552827412566) (lf 1409392645) (lf 1409392645)) (lf 62126769446957) (lf 122060556427418) (lf 3195139)) (node (lf 3422740499) (lf 139101174472861) (lf 53332555735073) (lf 3309873)) (node (lf 10477894764999764770828) (lf 1753287) (lf 69826572574827) (lf 3539297)) (node (lf 123705863905425) (lf 6107586579) (lf 8389615723) (lf 1277980))) (node (node (lf 110512261177481) (lf 97318390276241) (lf 68725718556701) (lf 3227913)) (node (lf 47830433718291) (lf 106115691405471) (lf 9445746397715736690848) (lf 3342663)) (node (lf 2214846487) (lf 8560262142083443769480) (lf 62129722499121) (lf 3244399)) (node (lf 1333091880732508196) (lf 990910679573102740) (lf 141304224653501) (lf 138549740404776))) (node (node (lf 112161730035853) (lf 12752191638) (lf 139103322218653) (lf 3277079)) (node (lf 1261025489527685128) (lf 1441187619047604256) (lf 136904835670185) (lf 3244369)) (node (lf 1318945) (lf 100344827939109294114897932) (lf 9445818464107210014896) (lf 3473785)) (node (lf 59926672416805) (lf 119311441764505) (lf 140754603065566) (lf 2064508))) (node (node (lf 5436219409) (lf 11585104751532957909018) (lf 12913288357382577635358) (lf 3211559)) (node (lf 7969822190145161576584) (lf 1613893) (lf 7584194637) (lf 3359067)) (node (lf 87045020344130017658339344) (lf 12396644407632368042000) (lf 8523800663) (lf 3473791)) (node (lf 4228243495) (lf 136903761928345) (lf 141304224751841) (lf 138551351017536)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138554572243056) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62125695639569) (lf 53332555816989) (lf 3293443)) (node (lf 46730922074131) (lf 1564735) (lf 1585320401457250336) (lf 3375425)) (node (lf 10478164980977407000588) (lf 44535120437257) (lf 69826572574767) (lf 3457381)) (node (lf 24741763391493) (lf 51132995510293) (lf 8523833435) (lf 123155772080156))) (node (node (lf 1155085) (lf 132503030833297) (lf 105181121517887267174711324) (lf 3162383)) (node (lf 10671562903) (lf 17114341567) (lf 23891640356) (lf 3457353)) (node (lf 4228112411) (lf 1794253) (lf 13577312605488510795824) (lf 3408241)) (node (lf 101166882300040) (lf 12618104422856248672326) (lf 1153060608667254972) (lf 116559775957036))) (node (node (lf 1433745) (lf 16711688377) (lf 139103053652125) (lf 3424537)) (node (lf 119307280507029) (lf 1441187619047604256) (lf 7449976939) (lf 3375445)) (node (lf 53328528793625) (lf 14832738501) (lf 9445818463007429755056) (lf 3219847)) (node (lf 11068532859376786243596) (lf 136903762043081) (lf 140203706269886) (lf 116560715481146))) (node (node (lf 10805715081) (lf 104466222637210) (lf 140202833862871) (lf 3375401)) (node (lf 50031738724379) (lf 4899512325) (lf 62129722466349) (lf 3195229)) (node (lf 106113677910173) (lf 132506252353741) (lf 25233924214) (lf 92369177608216)) (node (lf 12819243183) (lf 9150593986187843141784) (lf 141304224555201) (lf 123158724870216)))) (node (node (node (lf 22541666230281) (lf 91882494649641645491191824) (lf 53332555767885) (lf 3449251)) (node (lf 46730922074117) (lf 69823350956079) (lf 123710025179345) (lf 3506497)) (node (lf 103914654638229) (lf 1477224663142137864) (lf 13503584177088541573166) (lf 3408231)) (node (lf 1315075283132653572) (lf 1531274456545656852) (lf 2072701) (lf 94569274638376))) (node (node (lf 9887797112474236461060) (lf 132504104607889) (lf 139103053766869) (lf 3293455)) (node (lf 1253401) (lf 12819325087) (lf 195720318058532) (lf 3195211)) (node (lf 10805829783) (lf 6241787981) (lf 132507192107217) (lf 3539313)) (node (lf 1044936280432255112) (lf 122610110881943) (lf 69826438225983) (lf 1523770))) (node (node (lf 1140957193) (lf 106115288604825) (lf 53332690034719) (lf 3195163)) (node (lf 101715631349909) (lf 141300197744817) (lf 1941613) (lf 3490133)) (node (lf 53328528777241) (lf 14832738445) (lf 1007699) (lf 3441021)) (node (lf 1062952877965025420) (lf 136904298930389) (lf 141304359002305) (lf 138550948364346))) (node (node (lf 14027071633) (lf 106115557187757) (lf 140202699579551) (lf 3506473)) (node (lf 120407194837147) (lf 117111747322053) (lf 110016824881924623630434348) (lf 3318163)) (node (lf 123708011454623) (lf 132505178546321) (lf 141303956185305) (lf 116558433779736)) (node (lf 35737416622125) (lf 8255152219) (lf 141303419248833) (lf 117661971955796))))) (node (node (node (node (node (lf 872488965) (lf 123159664394326) (lf 872488965) (lf 872488965)) (lf 26941055115281) (lf 14967087323) (lf 9482761497348356702400)) (node (lf 3422724115) (lf 139100906021021) (lf 53332690051153) (lf 3522861)) (node (lf 119859250970779) (lf 179226167279687) (lf 131957301805228) (lf 3473761)) (node (lf 123705863938193) (lf 5704933395) (lf 1153058409375531192) (lf 139648178307096))) (node (node (lf 9740205152083120300036) (lf 132503030849705) (lf 68725987057693) (lf 3383707)) (node (lf 10470228117) (lf 11732696719070832476190) (lf 8302034753247350751392) (lf 3227973)) (node (lf 8117414157133615939724) (lf 7969930299079227113608) (lf 62129856946257) (lf 3457387)) (node (lf 22542605918217) (lf 120960776315028) (lf 1711436586065690716) (lf 123156577386536))) (node (node (lf 112711552868493) (lf 1556664) (lf 123709890928797) (lf 3277077)) (node (lf 10330320810210796666888) (lf 17114325151) (lf 136905372803273) (lf 3457357)) (node (lf 12819095703) (lf 5167947789) (lf 141303419347121) (lf 3408249)) (node (lf 1417261) (lf 123709622509781) (lf 14093884494345342271550) (lf 1835104))) (node (node (lf 5435957257) (lf 1531963) (lf 69825364418591) (lf 3326241)) (node (lf 7969714099905612644488) (lf 9445602264933595480224) (lf 7315742765) (lf 3473751)) (node (lf 53328528744465) (lf 62128917192777) (lf 991351) (lf 3383707)) (node (lf 4228259887) (lf 136904298930377) (lf 141304358904001) (lf 123158187999296)))) (node (node (node (node (lf 4630618117) (lf 131956428636256) (lf 4630618117) (lf 4630618117)) (lf 62125695672337) (lf 1810525) (lf 3227907)) (node (lf 5570224147) (lf 139100905906333) (lf 1585320401457348688) (lf 3359035)) (node (lf 85837127537679366701088780) (lf 1646665) (lf 62129856929839) (lf 3375461)) (node (lf 123708011454617) (lf 12470404365078758055954) (lf 8389615707) (lf 102265050841116))) (node (node (lf 110512261243017) (lf 132503030833321) (lf 68725718491165) (lf 3326217)) (node (lf 47830836387863) (lf 140200686117051) (lf 9445746396616225063072) (lf 3375433)) (node (lf 4228128799) (lf 745549) (lf 1657386792662171728) (lf 3285391)) (node (lf 1333088032240467976) (lf 1761367) (lf 140754468831452) (lf 1409068))) (node (node (lf 253969) (lf 1556630) (lf 139103053717709) (lf 3326231)) (node (lf 1261025489527668744) (lf 175926223028272) (lf 136355549880520) (lf 3342673)) (node (lf 18144022470681) (lf 14027432133) (lf 8892402629997261095088) (lf 3506553)) (node (lf 59926672416781) (lf 123709622509769) (lf 140754603065534) (lf 2080894))) (node (node (lf 82209907429036952849055752) (lf 11585104751532957843482) (lf 123710025195735) (lf 3227943)) (node (lf 7969822190145161560200) (lf 46734412161093) (lf 7584194605) (lf 3391835)) (node (lf 87046200935750735069642768) (lf 12396716465226405969936) (lf 974935) (lf 3506559)) (node (lf 7449468967) (lf 9150593986187843240136) (lf 141304224751809) (lf 139650862661696)))) (node (node (node (node (lf 1122313) (lf 139654083887216) (lf 1122313) (lf 1122313)) (lf 62126769446929) (lf 68725718605909) (lf 3326211)) (node (lf 46731190509587) (lf 35738356244527) (lf 1585320401323032608) (lf 3408193)) (node (lf 10478164982626875768844) (lf 1477224663142154308) (lf 8523735147) (lf 3506533)) (node (lf 3020234789) (lf 1531274456545771588) (lf 8523833403) (lf 131951865233436))) (node (node (lf 42333143965709) (lf 106114751733905) (lf 123709890978005) (lf 3211535)) (node (lf 14429659287) (lf 140200686117039) (lf 195720318058532) (lf 3490121)) (node (lf 4228112407) (lf 1786060) (lf 1657386792661942320) (lf 3441009)) (node (lf 127555698294953) (lf 12618104422856248672278) (lf 139104060407996) (lf 117659287601196))) (node (node (lf 1433759) (lf 12416524441) (lf 1826911) (lf 3473689)) (node (lf 88520954929289) (lf 175926222913568) (lf 7315742763) (lf 3391829)) (node (lf 53330676293663) (lf 15906480325) (lf 1007735) (lf 3375485)) (node (lf 103365905588364) (lf 119311441666201) (lf 141304359002361) (lf 117660227125306))) (node (node (lf 11879456905) (lf 104466222637210) (lf 123710025162911) (lf 3408169)) (node (lf 50029859659795) (lf 5704884293) (lf 8389501005) (lf 3277149)) (node (lf 123705863954589) (lf 132505178579089) (lf 25233924214) (lf 1245208)) (node (lf 16040583343) (lf 1794139) (lf 141303956250849) (lf 131954818023496)))) (node (node (node (lf 40133852274697) (lf 97318524526761) (lf 68725987057749) (lf 3482023)) (node (lf 46731190509573) (lf 69823350956063) (lf 141302345490649) (lf 3522881)) (node (lf 121506572181645) (lf 110514274869385) (lf 140203907735727) (lf 3424615)) (node (lf 3154452519) (lf 121510599237829) (lf 68727732019293) (lf 1376296))) (node (node (lf 9887797121270329483268) (lf 8855234388183685070992) (lf 121510733455517) (lf 3326223)) (node (lf 18143619768341) (lf 17114325179) (lf 7449665575) (lf 3244363)) (node (lf 14966595743) (lf 7315529805) (lf 132507192107185) (lf 3359091)) (node (lf 32438747504683) (lf 122060287959238) (lf 14093884496544902529118) (lf 1572928))) (node (node (lf 2214731789) (lf 136902151184553) (lf 69825498701911) (lf 3391773)) (node (lf 119309428007061) (lf 106115557105825) (lf 7584194667) (lf 3539285)) (node (lf 35736342732817) (lf 8707854109071898083468) (lf 1007667) (lf 3473789)) (node (lf 129754989961356) (lf 123709622493337) (lf 141304358969585) (lf 139650460008506))) (node (node (lf 14027202705) (lf 106115557187741) (lf 1144037465621479582) (lf 3522857)) (node (lf 120409073885339) (lf 13691846853) (lf 139104396091597) (lf 3342687)) (node (lf 88521223381137) (lf 132506252353681) (lf 140754200363224) (lf 123155503644696)) (node (lf 35737416622121) (lf 6376087635) (lf 9482770506747171700960) (lf 123159530176596))))) (node (node (node (node (node (lf 2483101701) (lf 131955757547606) (lf 2483101701) (lf 2483101701)) (lf 62125695672361) (lf 14832853147) (lf 3162371)) (node (lf 5570207763) (lf 106115557073053) (lf 53332690051105) (lf 3359023)) (node (lf 1286173) (lf 14362935495) (lf 1957999) (lf 3490145)) (node (lf 123708011454621) (lf 6107619411) (lf 1153058409375531192) (lf 92369446043676))) (node (node (lf 92919001391241) (lf 132504104607919) (lf 68725718556749) (lf 3178761)) (node (lf 1237015) (lf 12953575611) (lf 9445746397716005191840) (lf 3211591)) (node (lf 8117414157133615890572) (lf 8560226109437932765320) (lf 62129856946225) (lf 3309933)) (node (lf 26940786663433) (lf 118761551593620) (lf 208915598770268) (lf 131952670539816))) (node (node (lf 112711552966797) (lf 12752191638) (lf 139103322218701) (lf 3211543)) (node (lf 1261025489527685140) (lf 1581121) (lf 136905372803241) (lf 3178833)) (node (lf 14966579351) (lf 7315628109) (lf 141303419314353) (lf 3424633)) (node (lf 26941055131685) (lf 119311441764553) (lf 141304358756543) (lf 1966192))) (node (node (lf 3288604689) (lf 34638576115755) (lf 12913153249393756520478) (lf 3227941)) (node (lf 7969822190145161576596) (lf 9445602264933327044768) (lf 68726792478765) (lf 3490135)) (node (lf 53330676293657) (lf 53331750363153) (lf 8121147479) (lf 3408255)) (node (lf 7449485359) (lf 123709622395033) (lf 141304358772929) (lf 131954281152576)))) (node (node (node (node (lf 4630683653) (lf 138553498501216) (lf 4630683653) (lf 4630683653)) (lf 35737416572945) (lf 53332555817045) (lf 3252619)) (node (lf 1220629) (lf 864795044787617948) (lf 1585320401457348640) (lf 3277119)) (node (lf 10478164982626875818004) (lf 44535120453701) (lf 8523751535) (lf 3391845)) (node (lf 123708011454609) (lf 1744981) (lf 8389615675) (lf 109961632350236))) (node (node (lf 92369178460297) (lf 106114751766673) (lf 105180088500219139439820828) (lf 3178765)) (node (lf 1252017190694215698) (lf 12953575599) (lf 7315431461) (lf 3408201)) (node (lf 6375612447) (lf 876635) (lf 1657386792662171696) (lf 3309935)) (node (lf 1333091880732508168) (lf 47834326425623) (lf 140754468831420) (lf 102266124582956))) (node (node (lf 148437157003280) (lf 12953526441) (lf 121510330736797) (lf 3375385)) (node (lf 88520954929301) (lf 175926223028256) (lf 131957033337000) (lf 3277139)) (node (lf 35736342749213) (lf 14832771277) (lf 9445818464107209818288) (lf 3539321)) (node (lf 11068262641749675245580) (lf 136904298930391) (lf 140754602934462) (lf 105565599039546))) (node (node (lf 10805715085) (lf 94905178124557991190806554) (lf 140202833862875) (lf 3309863)) (node (lf 1269787) (lf 5167980613) (lf 68727060930637) (lf 3440987)) (node (lf 87046201075363972919820304) (lf 12396716473473078755344) (lf 2039929) (lf 3539327)) (node (lf 7449600047) (lf 8265118743802991411352) (lf 141304224686305) (lf 116561655005256)))) (node (node (node (node (lf 22541666164741) (lf 138555109113976) (lf 22541666164741) (lf 22541666164741)) (lf 91880723694654925561987088) (lf 51133398294557) (lf 3350935)) (node (lf 15944596496389) (lf 35738356244511) (lf 123710025212121) (lf 3440961)) (node (lf 103914654638235) (lf 1477220814650114056) (lf 69826438324271) (lf 3539301)) (node (lf 2751766533) (lf 1531274456545771540) (lf 8255266875) (lf 136349911810076))) (node (node (lf 24740957888517) (lf 132504104607913) (lf 139103322218715) (lf 3244303)) (node (lf 14429708439) (lf 140200686117023) (lf 23891312676) (lf 3539273)) (node (lf 6375596055) (lf 1679437) (lf 1657386792527724592) (lf 3457393)) (node (lf 127555698237576) (lf 12618104419007622332438) (lf 2089087) (lf 131952938975276))) (node (node (lf 11678236816) (lf 16711622825) (lf 53332690034775) (lf 3490073)) (node (lf 119307817394327) (lf 106115691421873) (lf 8255299691) (lf 3424597)) (node (lf 18143888220177) (lf 13758931085) (lf 974931) (lf 3391869)) (node (lf 129754989985965) (lf 136903762043033) (lf 141304359002353) (lf 123157785346106))) (node (node (lf 14026940553) (lf 12617998490) (lf 140202833862815) (lf 3424553)) (node (lf 10404369013426501148690) (lf 5704818693) (lf 8389500973) (lf 3211615)) (node (lf 106113677910169) (lf 132506252353737) (lf 25233924214) (lf 102264782405656)) (node (lf 1450033) (lf 6376104027) (lf 141303956250817) (lf 136352864600136)))) (node (node (node (lf 40134926016521) (lf 106114751783085) (lf 53332555767837) (lf 3514795)) (node (lf 10182728842672787832836) (lf 69823216705583) (lf 123710025179297) (lf 3547567)) (node (lf 6936696433977169445004) (lf 114912455614601) (lf 16108085422) (lf 3457383)) (node (lf 161631296618535) (lf 121510330671253) (lf 1711436586065690716) (lf 102265856147496))) (node (node (lf 9887797121271134789636) (lf 3959840787) (lf 139103053766813) (lf 3440913)) (node (lf 13745439023113) (lf 140200551866543) (lf 196820501119046) (lf 3260747)) (node (lf 10671579287) (lf 5436448781) (lf 132507192074417) (lf 3391859)) (node (lf 58827831877675) (lf 122060287959190) (lf 14093884496544902529086) (lf 1638472))) (node (node (lf 5435957261) (lf 136902151184537) (lf 53332690001951) (lf 3490077)) (node (lf 101715631349897) (lf 7121298999747529801888) (lf 68727060930667) (lf 3359063)) (node (lf 53328528777233) (lf 1712209) (lf 679987) (lf 3506557)) (node (lf 1062952877965025420) (lf 136903762026697) (lf 141304358969569) (lf 109964048269376))) (node (node (lf 7674638256168252833928) (lf 139101174472891) (lf 1144037465621446814) (lf 3195179)) (node (lf 120409073901723) (lf 14228750533) (lf 139104396091565) (lf 3375457)) (node (lf 106113677893785) (lf 1080978823225868432) (lf 140754200363192) (lf 131951596797976)) (node (lf 62125695688745) (lf 8255168603) (lf 9482770506747171569856) (lf 131955623329876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20662098457091d 0x206e1b184230929 0x207621f84530669 0xb9240fc51d0b99) (w 0x15a410c287030e 0x1a22411c18502ea 0x1d12344c6330ea2 0x209e3ab88258eb2)) (q (w 0x20ae2d088298ae6 0x1af2416c58f0b41 0xc198860d0e82 0x20c63ac86d4905f) (w 0x10ec419c44d0669 0x20de311869c906b 0x183241cc7390e25 0x18d2306c0030c1e))) (q (q (w 0xc027860b0ea6 0x20ee3a486968c1f 0x20fe167883d8e8e 0x131c2bf48418aee) (w 0x21163b287189087 0x40420548478e1a 0x212e01381b29093 0x1602426c37d0951)) (q (w 0x214612c884f87c6 0x1a54429c7590ead 0x59c16785a310ab 0x21663ac869490af) (w 0x1b6a42dc855059d 0x59c16746db8c3e 0x15dc311874e90bb 0x2186212848e90bf)))) (q (q (q (w 0x18f602786170c79 0x1d4431348638d56 0x219602780250c66 0x15a39ec73d0ac1) (w 0x10ac2d148678316 0x21ae3ac865090d3 0x16ba436c7650d25 0x1d24371486f89b6)) (q (w 0xed4439c76910e3 0x21de0ac82d490eb 0x1d0a43cc45d091d 0x1c64260487b908a) (w 0x21fe3a4874690fb 0x912440c0a7048d 0x29c12448838526 0x1d8a443c3b5110b))) (q (q (w 0x58416848898eca 0x22360b0848e9117 0x1d2438e488f883e 0x21b643687628e3b) (w 0x16f4448c8890e61 0x214c39948938a5e 0x225e3ac8700912b 0x226e24788998eae)) (q (w 0x1c1a44ec3e30b05 0x227e34d87078e12 0x215416a48a1891e 0x229622885b09147) (w 0x91412481450171 0x18d43a986ba914f 0x1424454c04f0662 0x1d9439848ab8a22))))) (q (q (q (q (w 0x22be1e48580915b 0x1542458c8890dfd 0x17b43e448b3846e 0x1c4245ac7bd0f96) (w 0x9843e447118e92 0x22e61bb832a916f 0x19722c3c3eb0b0d 0x20c43a2485990b2)) (q (w 0x19fa45ec3991177 0x8dc3db467f8ea6 0x8b43f347b18f62 0x1b523d8c7b10452) (w 0x22fe24a8897912e 0x196a341c7590d05 0x107c1cd465b8ea6 0x1a7642f869c9183))) (q (q (w 0x15cc42fc83d05a5 0x23161c083989187 0x125430dc61b0e05 0xca41a682fe918f) (w 0x13fc2d743298656 0x232e26585829193 0x1ccc466c7590e1d 0x234629b84bb119f)) (q (w 0x1c3a469c22300ad 0x188c3304825904a 0x235615782428cc3 0x1b6246bc7090ebd) (w 0x15a46cc7130e72 0xacc2e648db8556 0x17b62f6858091bb 0x160a46fc2550491)))) (q (q (q (w 0x1ce43ae48e187be 0x23962ad85a291c7 0x168a473c41f0229 0x1a7416a48e98b1e) (w 0x23b627b85a091d7 0x20f416a48ef8b12 0x23ce12a81b691e3 0x1c4c2b9861d0e95)) (q (w 0x23d627f85ac8c3b 0xf7c47bc2570b05 0xd541a985ac91f3 0x136c20685ac91f7) (w 0x19763ac865c91fb 0x91a47fc2890b61 0xa9c1214901857a 0x22b645687189207))) (q (q (w 0x15a482c41d0929 0x1d5215bc2b5056e 0xa4c12149079112 0x242e30e84b69213) (w 0x24361bb83e70959 0xe92487c44b0302 0xa2c2d8491188a2 0x12b248ac4511227)) (q (w 0x7cc0d9437186e2 0x246622585b0922f 0x70a48dc4c50af9 0x70e0e781d309aa) (w 0x189631287630b81 0x16c23b1c2bf04e1 0x87402b491d850a 0x247e22e85c0843b)))))) (q (q (q (q (q (w 0x1b0a154c2a911b5 0x185e32683310c2e 0x2442326c2bb048d 0x11cc2e748db8146) (w 0x15a491c5d91243 0x16c2160c2bf0582 0x3f413b49258baa 0x187e30f865e924f)) (q (w 0x9c232fc4db0b59 0x1aec19849298572 0x24ae287852c8d77 0x24b607c82bb04e5) (w 0x2322497c5150b79 0x1d2436b49318bde 0x1702499c75b0daf 0x170a2aec5590aba))) (q (q (w 0xc522e1c5c50aaa 0xed22e2c31700ca 0x102423e49358702 0x6940cf41438286) (w 0x24e62c485a0926f 0x85449dc3690a6d 0x24fe3a9860a927b 0x2506287845d0b85)) (q (w 0x182630486b90661 0xcd235cc5630ae5 0x89c02b494389fa 0x89402b42278476) (w 0x251e0a582ce928b 0x16824a4c46d0779 0x1cb4347494b904e 0x13c152894d8c72)))) (q (q (q (w 0x25462038102929f 0xeaa36fc7650dbd 0xea21d5c44307b6 0x228c2d049538876) (w 0x1c3c259495582ce 0x256605a824892af 0x194a433c17910cd 0x2576165895b9076)) (q (w 0x1c2432b495f818e 0x31c4b1c74d12c3 0x258c06449658af2 0x4124b1c0210af2) (w 0x184435f4967827e 0x1afe37a86118662 0x6ca4b4c4c90aa5 0x15942bb40d581aa))) (q (q (w 0x2d412a824692d7 0x9641f4858092db 0x25c601080cc92df 0xf5c2c0497382b6) (w 0x2d4123497584be 0x25e612c824492ef 0x23124bdc2f10735 0x13b4259497d85e2)) (q (w 0x260620f897a92ff 0x12ea4c1c167018d 0x2d41e0498585e2 0x26264668674930f) (w 0x1952435c86b0da9 0x12da33cc6790e72 0x564167470f8e1e 0x1af635e83309317))))) (q (q (q (q (w 0x155c25b88d90731 0x1c3c30c87450aee 0x26361b284948e1f 0xb4c4c7c83b0d61) (w 0x26461b281670636 0xb4c41dc83b0ced 0x227c24a49938362 0x265e04c8972932b)) (q (w 0x19da478c8f10af1 0x20ec0d846778e92 0x15dc45d83969333 0x12ca4cdc5670702) (w 0x267e2b8899d904a 0x23c230cc61912ad 0x1d44319495782c2 0xdb44d0c04f0d8e))) (q (q (w 0x186630c86949347 0xbac18b49a589da 0x26a610188f0934f 0x255a4d5c303097d) (w 0x18d402749ad8416 0x26be10588f08c6b 0x194a311c6230cb1 0x13a42d046538e92)) (q (w 0x195e46b86568cb3 0x153a389c8e30e25 0x125246bc4bf0a0e 0x1c4c25848e382b6) (w 0x1a26344804e9363 0x87c02b4217842e 0xc0c26149b3845e 0x168444a8536936b)))) (q (q (q (w 0x26e61e78580936f 0x24cc1cb49bb8bf2 0x26fe17884b0937b 0x16124e0c55b072d) (w 0xe5a4e1c4c507ca 0x236425849c5883a 0x271e1c082f10732 0x15e4463c8c70e8d)) (q (w 0xa4c12649c986ca 0x271449985a29397 0x252e4a585789267 0xd9c18c49cd89d2) (w 0x274621d840a939f 0x15f24e9c4db0b69 0x18024eac4c507ca 0xcc24ebc581098a))) (q (q (w 0x10942d146c38d86 0x19ca4edc58f13b3 0xf3c1df49dd908a 0x235612788d493bf) (w 0x1b8a4f0c4fd0b59 0x1b8e247861b8c36 0xc541d986df0d59 0x22ec1ca49e38606)) (q (w 0x18ae3a0862a9177 0x27963a387490e69 0x1a924f3c5670ae1 0x181c00146a58e82) (w 0x16242e046078ea2 0x27ae3ad859e93d3 0x27b61c384570765 0x29c4f7c455077d))))))) (q (q (q (q (q (q (w 0x27ce41485a293e3 0x9124fac5890ac6 0xd9429b49f78566 0x92e059824a93f3) (w 0x15e24fdc381076d 0x1d5e3ab87590e8a 0x168c4fec55b0729 0x1d643ad86d513ff)) (q (w 0x1b563a387450e92 0x1fa3a3c2b305cd 0x209c4744a01804e 0x20a42d34a038aea) (w 0x281e36f8742940b 0xefa075c0b501d5 0xb1402b4a09816a 0x8d44694a0b8586))) (q (q (w 0x283623983bc91a7 0x283e15882af00ad 0xd4e1a9834f0645 0x154c508c3590669) (w 0x285627b85a69427 0xe5a50bc40d13e9 0xe4425b4a198702 0xe0445d85748723)) (q (w 0x15c10f82e49177 0x1d9443e4a1b856e 0x18e6396863890fb 0x1a82396c94d009d) (w 0x16242d1494d8c12 0x287e2838534943b 0x1d443314a2186be 0x13c0b586638c66)))) (q (q (q (w 0x123418783b282d7 0x198e331804e9447 0x22a21c8c3910729 0x9c2512c46508c6) (w 0x13240da4a27857a 0x28ae128824a9453 0x162435c88270b3d 0x280e2b18a02945b)) (q (w 0x1c663b28719097d 0x168a517c2550489 0x2d412649bd937a 0x28ce20285ce9463) (w 0x15a51ac251048d 0x88c1718a3782e6 0x11541de4a39846a 0x28041ad804a9477))) (q (q (w 0x2806444874286b7 0x15a13ac0fd04e9 0x1cf2110c2330442 0xae412242338eca) (w 0x189622a86248e7b 0x167a51ec46f0b9d 0x1d943464a3f9052 0x1d2c41c84ba8d1b)) (q (w 0x290e22a85d29483 0xc5a522c5070981 0x182c0014a4785e2 0x29263a980110c17) (w 0x174a151c72d0545 0x191a396c5350a0e 0x13a49fc003127e 0x143c26046398c72))))) (q (q (q (q (w 0xacc2f282e69497 0x174451084a8949b 0xade15b85e708ee 0x278a4e1c5f51385) (w 0x185400149e38ada 0xe30980028c2b 0x13a009c6210025 0x18cc02746138c6e)) (q (w 0x13e31d804e8c43 0x1b2319c64100d9 0x1a1c0f8406d8c7e 0xcc6360833083e3) (w 0xe321a5c6c50695 0x1b441c646378d9e 0x18ee3768402871b 0x100a31fc6eb0805))) (q (q (w 0x1c9426c44038dde 0x136639184d88c83 0x7c22b0c73f0ac1 0x1d9431f41f18eca) (w 0x13663b284d88c7f 0x1c7a343c7390d65 0x1ce439b46b38e72 0xd2e39c834a8d83)) (q (w 0x1ad2320c7390c81 0x1c2437346b58e12 0x18ce38486328d8b 0x158231dc7590c75) (w 0x1d2435845618eb2 0x1a1634f86848d63 0x4a33ec69f0cf9 0x1d4431040138d3e)))) (q (q (q (w 0x18c63a986308c43 0x1a8a321c7530c85 0x1d4c379469f8ea6 0x182e3a9860a8d47) (w 0x1aa235dc7530d75 0x1d0432446a98e82 0x199e3a086668c93 0xa336c7410cd9)) (q (w 0x1bec02740038df6 0xcc637d8330809f 0x18b21c6c6fb0719 0x1a44332462d8d22) (w 0x19c634886708ccb 0x269230ac6910c29 0x101c13b4691832a 0x10b42c586bc880f))) (q (q (w 0x1b3e2d385a10832 0x1b46014837b00fd 0xb92373c2bd04f1 0x26ca375c2310bf6) (w 0x9ec12882df0496 0x8ac0d946ed854e 0x2cc15c8057004e 0x872377c249048a)) (q (w 0x18f437e421d8456 0x4bc1fb846700ce 0x27a416782cd0b46 0x1d14444883710a6) (w 0x8ae2c487430e9e 0x1bce1be85e30aa5 0x1bee10084df1151 0x1c261be85e30959)))))) (q (q (q (q (q (w 0x1c7e2128161021d 0x8f2391c1950361 0x82c29b423d80a2 0x1cde0ca897e8e4b) (w 0x12ca39cc2070a6d 0x11542e7473f832a 0x1d2610182cc8e83 0x201a3a8c9890361)) (q (w 0x150c29b881508e6 0x136c25684a706be 0x1d4e1b188a88a87 0x1d6601082111321) (w 0x26123b2c3d30af9 0x22d447f497f89da 0xe141cb48ff8f7a 0x26964a187b69323))) (q (q (w 0x6c22a1c5430af9 0x122429b4a218042 0x6c0b280cc949f 0x116423088a894a3) (w 0x295627f85b294a7 0x1ac43b44a578512 0x296e17884b694b3 0x29762b4850f0b7d)) (q (w 0x1aea48fc56b123d 0x233c4c24a5f8a16 0x11541af84a894c3 0xb344368a5c94c7) (w 0x1b0a532c5950532 0x2342533c40f0836 0x234610384ed06ca 0x1f12534c65f0965)))) (q (q (q (w 0x17ac1698a6b82ce 0x165414c85bf10da 0x17543e685690a1e 0x165452e4a6d8422) (w 0x29c62ca891e94df 0xe5a536ca6d0ee9 0xef2539c099083e 0x14ba53ac0b708fa)) (q (w 0x29b445a48cf919e 0x29de36f864e94db 0x29e634a883114e5 0x17a43e38a6d0f75) (w 0x59c0ac879294db 0x1f1449087cc8f27 0x59c149829914f7 0x299253ec2d5059a))) (q (q (w 0x107c3c54a7f8422 0x1eb422a828d091e 0x12cc28381950b96 0x233410881670a5e) (w 0x1c1c34c86c10d2a 0xf3c2a14a818d36 0x16b426d8a810f8a 0x1a643608a7f0f9a)) (q (w 0x8441d685b114fa 0x1efc530852e8a87 0xd4425683e5032a 0x136c23787ad066a) (w 0x16b42e7828d0a0e 0x1f343e2878b0b9a 0xa4c14c816702b2 0x298610882cd05aa))))) (q (q (q (q (w 0x2a062ca8299123d 0x1e2c14686910f59 0xe0434a883114e6 0x1a4653085430f86) (w 0x12b41af865f0a6d 0x264146878a9507 0xbc40ca83990f5a 0xf943df80210362)) (q (w 0x1b0434887c51506 0x1a5c34c88310cee 0x1f0c1c08a610d2a 0x1dd410885430b62) (w 0x134c30b45438f76 0x3c407983490162 0x31429b85350112 0x188c360810f022a))) (q (q (w 0x125438587050cc2 0x56c20f802106ca 0x29cc46c84b2818b 0xc6230bc4ed032a) (w 0x1b7c35883b314c6 0xc0c2b687310e6a 0x1f1406287be8d23 0x2641d683cf07a6)) (q (w 0xe0430b87c4818b 0x23743e646178f86 0x298e283850f14c3 0x1a44531865f0a5d) (w 0xf943df80210702 0x1e2c06287c30c2e 0x160410385b10516 0x1eec47f82530f5a)))) (q (q (q (w 0x29b43ba85430f7a 0x150e418897a818b 0x265c04c841f0ca2 0x1a4638b84b68c2f) (w 0x12dc531c8cd0d5d 0x266453e4a83862e 0x1eb453ec203032a 0x8430b878b051a)) (q (w 0xf3c1e987c50f7e 0x1eb2542c5b10afa 0x1efc0108a7d11ea 0x12da53eca85098a) (w 0x6c433a8a85919a 0x2a1e3df802105e2 0x2a261b686090d8d 0xb5434a88cd14d1))) (q (q (w 0x2a1c1f287c502ce 0x23d43d68203032a 0xb5247ac7c70afa 0x12dc05e8a698346) (w 0x23341db84c30732 0x1b7c42288371062 0xc5c35686b70d5e 0x84178856d0606)) (q (w 0xe0447a84c50f7e 0x23d63e38a7d0f86 0x1f0c53ec3cf0f89 0xc5c1cd8303083e) (w 0x12dc38a86b50db6 0x2643df802105e2 0x15fc3c58195098a 0x94c14587ad0b02)))))))) (q (q (q (q (q (q (q (w 0x16c447a87bd11fe 0x29b406287bb0f8e 0xa7430940c58eea 0x22242e148f58536) (w 0x29d41e048ff8d26 0x29d6055860c94db 0x2a1e05680ab0c1d 0x932545c2530afd)) (q (w 0xac44d94a8d814e 0x94c547c2e905c6 0x2a4e304862e9523 0x74c0e8803b037e) (w 0x25364a682f8952b 0x1f0254bc2991315 0x224429740c5818a 0x2a6e26d873e9533))) (q (q (w 0x1702449c50f1125 0x13742974a9d8542 0x12242e14a9f8a16 0x103c1cb4aa18a6a) (w 0x13742594aa38706 0x124c29485c2954b 0x2aa61af8492954f 0x2aae28785690b79)) (q (w 0x296a062c0c50f91 0x3143e54aad919a 0x2abe1448a8e818b 0x29ba558c2f10731) (w 0xa642e04ab38532 0x2ade27586bc956b 0x183a062c0c50f39 0xbd435d4ab98a26)))) (q (q (q (w 0x2af61c282329577 0x12da55fc1970c16 0x2afc55dcaa51576 0xe6417b860a957f) (w 0x2afe55f855f047e 0x165414f85130b7d 0x14bc1b18a5e9583 0x13cc35d4a5f8a6e)) (q (w 0x26c30544f389c2 0x118454e4ac38126 0xda43194ac58b2a 0x5ba563c01b0426) (w 0x4bc2e04ac98cc6 0x4dc54e4acb825a 0x24fc0584a9d8b2a 0x294455f8634927f))) (q (q (w 0x20c43a786231546 0x2b142ca8745119a 0x1d0c4448ac10f8a 0x18fa566c5630aea) (w 0x2b3e1c1840f08b2 0x182c31a8165158d 0x1e2c14581270066 0x23c04c80930136)) (q (w 0x1f1c5628ac1159a 0x1ef42f985f10f8a 0x15d43a188890e9a 0x2afa019c0c50ac6) (w 0x8fc55e4abf9546 0x7f431c864b0162 0x59c540898305a6 0x2af614c85951112))))) (q (q (q (q (w 0x2b1e1c183f7072d 0x119c4cd83411189 0x18d431c86bb0df2 0x17bc3e38ac10a16) (w 0x188c41b8abd0f8a 0x1704563874f0b7e 0x16543a188890532 0x158c2ba87451062)) (q (w 0x54409b80c6957b 0x83c0b182d2959b 0x188c5668abc95a3 0x16543a188890b82) (w 0x1d3c41b829915a2 0x18d255ec5630aea 0x2b4e2ca85bf0a32 0x1f1410885ef0f8d))) (q (q (w 0x2b4c0a8846105a6 0x2af4049809b0c16 0xcc14c85c115a2 0x20dc3a188890b2a) (w 0x3142b185750e9e 0x2b2c54e80c68067 0x176c3de4a9d8b2a 0xa541664abd8f9a)) (q (w 0xa5c1674ad383fa 0x8444784ad582a2 0x1f1c56cc16715af 0x2af42ec85d70f8a) (w 0xce06280330f9a 0x18d42ca8563157d 0x2b1c2334abd919a 0x105c563863e957f)))) (q (q (q (w 0x1aea31fc38301e6 0x143c29a4adb89ca 0x19c3a586c115bb 0x188c00d80cd00d2) (w 0x2b7e2b185750e9e 0x23141cb83410861 0x1bc437c84670702 0x1bc656386210c72)) (q (w 0x10c630886f50861 0x2b861cb83410731 0x2b8e1b1841b0919 0x14ba572cae10d75) (w 0x7ac0f781ab095e 0x1d342bc4ae783fe 0x21fc2bc4ae992c2 0x84442f857895d7))) (q (q (w 0xcec19c839a90bf 0x2bbe1b6849495db 0x123a578c0b10195 0xa643a44af3881e) (w 0x18d428686bc95eb 0x10c257bc60b0c1a 0xe142b0443195c2 0x5841674561847e)) (q (w 0x297c1b4863495f3 0x57c24a4a5f8a6e 0xce019877495f7 0x2bf600d81630199) (w 0x172a019c0330f75 0x140c19a4aff88aa 0x1d24581c7ad1603 0x12a42e6846f0526)))))) (q (q (q (q (q (w 0x14bc3e2835f0a0e 0x2c1626d82110a6e 0x1ef4144873f0f59 0x2b64583c5ad09b6) (w 0x2c262bc8745119a 0x81c297850711b9 0x2c143de82890f5a 0x2c243e685ad09b6)) (q (w 0x1b043a788370b62 0x1ef2582c5790e96 0x58c3074ad995b2 0x20c455e4b0991e2) (w 0x188c54e8adf0e8a 0x22242b18ac10e9e 0x2b2255ec5790e86 0x142c4b886bb0c7e))) (q (q (w 0x14dc2978aed06d6 0x18f436686350b2a 0x142c1c08ae49593 0x17042df8ac708ce) (w 0x18fc2798ac8958f 0x2b240fb82e489e7 0x2b262d984db0f7a 0x1eb43c5820709e5)) (q (w 0x2b243de82890516 0x2af456382930532 0x2a7431a863d0dfa 0x20c43a7862315be) (w 0x2b043a586c10e8a 0x15e43a188890b2a 0x2bd43d644f38ac6 0xa2c14687bd157b)))) (q (q (q (w 0x13cc04c878b0b62 0x15e43a78837160a 0x5c1a28a9489e7 0x6c40e984b702b2) (w 0xfd4101819511e2 0x13f427f83350f5a 0x1a1426d8afd0f8e 0x23343a786230cfa)) (q (w 0x233458385790e8a 0x24d254ac5790e8a 0x2a542d64ac78ace 0x2c22279c4f30b62) (w 0x2b4c3a48203052e 0xa2c14687bd0f5a 0x1d3c41b878b0b62 0x26c04980990af2))) (q (q (w 0x233454d44f389e6 0x6c0ab80cc952b 0x18d456d873e82af 0xcd427e87e69593) (w 0x2b7e10281b095b7 0xcc06284f30f75 0x84416640338eea 0x13ce0ac89ae818b)) (q (w 0x1f024d7c4550b81 0x8fc30640338066 0x24c054896495cb 0x1436286852e960b) (w 0x2a72019c0330f95 0x188c3a188890ac6 0xe4c5774a9d8e9e 0x6c2577c2f505e2))))) (q (q (q (q (w 0x2c2583c017032e 0x2a340654b098ac2 0xade15b8a1a9617 0x283c2e084551099) (w 0x1b7c1db484d8526 0x2c3610a88ea9437 0x1e6a587c2991081 0x20f4166479b8416)) (q (w 0x2c4e019879c9623 0x167a58ac58f1399 0x1a456e4b1789de 0x2b7600d8213019a) (w 0x16fa217c6bf085d 0x8418b46bf8a16 0x2c6e42986589633 0xa642df4b1d8e8a))) (q (q (w 0x58c16a4b1f8ac6 0x16fa591c20f1643 0x2ac41745178a2e 0x3342e0801708ce) (w 0x22a40b7829f12ca 0x1d3c31187431112 0x19942bc8a9d0ac6 0x5be35d86f70d86)) (q (w 0x1254246815308d5 0x1aec36486f706da 0x2a8c4cd8a5112f6 0x1d14418874f0c46) (w 0x19962bc874d0e0e 0x20b254ec3830729 0x2c962bc874510a6 0x86a393c3310e4d)))) (q (q (q (w 0x138c2d0421b8d16 0x2b9657282688d17 0x1d3c3118add02dd 0x5be2bc874b0d82) (w 0x5bc049809b0c29 0x2c7c26988a882df 0x1f345698ad51646 0x1f142fd85e30f7a)) (q (w 0x1f1c20e8347082a 0x214c58a85a10b46 0x1d3c3a28889106e 0x1f042c785790e86) (w 0x163c58e4add9626 0x2b2c10788a8962b 0x2c7c16782cd09a6 0x178c3c285630532))) (q (q (w 0x10543be8b150efe 0x16842d1841d068e 0x222441b885315a6 0x163c3a1874f0e8a) (w 0x27d23bcc96b0ef2 0x1df43c28b1d883a 0x2c543bf85fb0bca 0xbdc0cb84b68efb)) (q (w 0x25aa3c2c8cd0eff 0x2b743bd87790efa 0x7bc45447799626 0x162c2c6842702a2) (w 0x16842d382d5059a 0x20dc108852f1646 0x1b043a288530e9e 0x1f3c3bb85790e96))))))) (q (q (q (q (q (q (w 0x10742f187d68efb 0x1f6449c85a70fba 0x1d144298b130efa 0x1df63bc87d30af2) (w 0x2b760fe829b0599 0x22a40a8829d059d 0x1f5c2f187dd15ba 0x2c56591841d082a)) (q (w 0x1b240b38aef0cc9 0x16342f186bb0fae 0x27d42d186d50fba 0x138c27a87d9162a) (w 0x1c1c3a2885309d2 0x1d3c41b8b230e9a 0x59c16a46658af2 0x2c4a58ac20315df))) (q (q (w 0x1f3c3bb87d30cca 0x1f5a332c77d0ef2 0x169c3ee841d0bce 0x15e43a288531272) (w 0x2c743ee477789d2 0x1f642fd85e50fae 0x1f4c58986650eee 0x7fc28646658ef2)) (q (w 0x1dde2c788688a1b 0x1de60f681e70355 0xada3bec35f0959 0x123a117c1f7045e) (w 0x22a215bc12b026e 0x2c8c5698ad509c6 0x16843de8415084e 0x1d1441b88530b46)))) (q (q (q (w 0x1f042c785790e9e 0xacc11788208faf 0x1b0c163816e845f 0x5bc11787cc82df) (w 0x137c27887ad050e 0x1e2c2d0874b0d82 0x1f1421384150eee 0x214c2c785a3083a)) (q (w 0x21320b7c5790e8a 0x1bac15987cd0ac6 0x1bae2c788ec845f 0x1f762bc874510a6) (w 0x1f743d68287045d 0x10743e2816f0f8e 0x214c3bb85a30f16 0x15e43a187451112))) (q (q (w 0x2c4c33287d70b1e 0x5be3dd87750f82 0x27ca117c20312a9 0x1b5c1ca4665883a) (w 0x12409347d78eb6 0x213621589f49043 0x23b62c7821112a9 0x59c10888a30b45)) (q (w 0x107442b49558b1e 0x14bc0d184c090af 0x2f42474b1f8ad2 0x15ac22e89c5076a) (w 0x2552593c41d0702 0xd8c4554955883a 0x22ae29b852f06d2 0x24161b481651209))))) (q (q (q (q (w 0x1eb2594c21110ed 0x1f32595c78b050e 0x1b7c36b8707164e 0x167c3aa875b0ebe) (w 0x1f5c2d14b27883a 0x25c23ebc383082a 0x12b2596c09902b2 0x2cbe2fa837707ca)) (q (w 0x1cfa598c3cf0af9 0x13a44764b3389ee 0x15ac22e85bc91db 0x20e43ae85a0966b) (w 0x2cde59984f71073 0x24e459cc8950a5d 0x2246448852c9677 0x18a259ec8a30b4d))) (q (q (w 0x20ba59fc2f90d3e 0x1cfa5a0c3870712 0x25c0664b4389ca 0xbf41d04b45802e) (w 0x2d260ce88a8968f 0x1602431c8630609 0x27c42474b4b84a6 0x27c64b08707018e)) (q (w 0x130425f819d10c5 0xc1435486bc90c7 0xf43188634969b 0x2d3e08781150266) (w 0x2cb432986971651 0x2d4e4368ab296a3 0x1a1c25f85250629 0x231436986d9108a)))) (q (q (q (w 0xbc42b68303138e 0x2d561e78a0c8a4b 0xc225abc2571371 0x2d662fa857d098a) (w 0xc124a2c2391289 0xf241de4b5b8d4e 0x2d7e360869896bb 0xc6a5b0c155059d)) (q (w 0x266416a4b638042 0x2d9647d82fc9333 0x28825b3cb5f05a9 0x1a1c3824a218422) (w 0x2da62ea85808e0b 0x32a5b5ca991669 0x16c233cc1b10cf2 0x17325b6c4430bd6))) (q (q (w 0x1b143904b6f8baa 0x2dce2f58b3096e3 0x29de1da8a77018d 0x31a5bac8350b61) (w 0x21ae0ac839710d6 0x12c446cc8d90729 0xecc2ad8b3496ef 0x1c8438e86c50ed2)) (q (w 0x6942614b79897e 0x1a1c35984b7062e 0x2dee37086e5119a 0x16c2440c881018d) (w 0x22b425f4b7d881a 0x2dfe0b382d2915b 0x16c25c0c831072d 0x13b42974b838876)))))) (q (q (q (q (q (w 0x2e1e44f82d2970b 0x173422a82930926 0x22b429a4b898b96 0x2e2e2628764915b) (w 0x16f23a9c3690ea5 0x10ec1d24b8d8b26 0x2e460fb81b2971f 0x2e4e3b788370599)) (q (w 0x294a5cac5931151 0x143c52e85c30b22 0x2ade26e8ab6972f 0x2e6614d820105a5) (w 0x12fc5cdc8450d59 0xe041d94b9d862a 0x2e562c88b94973f 0x14ca44bc8970729))) (q (q (w 0xb525d0c2d316be 0x18bc01d4ba3842a 0x21d42e14ba58c42 0x9141248293014e) (w 0x1d4c1a3848c90eb 0x142c2c988a914be 0x247c0aa81690a26 0x1cd43b482d30b86)) (q (w 0x124a381c6970e06 0x2d941d04a5f86ca 0xb825d3c44316cb 0x13a449c4ba99366) (w 0x2eb61798a869757 0x91226bc4d70465 0x84416a4baf8b8e 0x26ae28789aa9763)))) (q (q (q (w 0xc244c34bb38ad6 0x2ede28784be976b 0x19240574bb98ad2 0x186e30d83b29777) (w 0x2ef62cf88990919 0x22b25dfc081015d 0x24e2288c3030a22 0x22642d348ad920e)) (q (w 0x2f061e988ca920f 0x22a25c0cb810e01 0x56c4304bc386c2 0x2f1e1b2892a978b) (w 0x27a244cc8990b45 0x226c2d14bc99112 0xe0420e89329137 0x144c28588a89267))) (q (q (w 0x2f362c585a09797 0x1bee10086fb1152 0x23825e6c4df1799 0xa744544bcf8996) (w 0xeec1234bd18536 0x283c5d443bb8b9e 0x23725d4c18302e6 0xf7c48d453f8a7e)) (q (w 0x2f5620683a497a7 0x1b625ebc2571085 0x115c4544bd98d66 0x186c2464bdb88be) (w 0x2f7642986e08c37 0x2f7e107816905a9 0x1c6c5f0c8310729 0xd1c20886bc97c7))))) (q (q (q (q (w 0x168a5f2c5a30b42 0x2fa62088be78b1a 0x16344f68bdd0b45 0x12c4531831497bb) (w 0x2fae2ee857e94c7 0x2a6652e850f1531 0x18325f6c08f0185 0x322061c0c30122)) (q (w 0x233425840c99586 0x2cc62fa8b3097df 0x123a5f8c4e3105d 0x284a458c5c11162) (w 0x1d459784ab080a 0xddc195802f00e6 0x123a017c3e50bea 0x2fce0b38073883a))) (q (q (w 0xee25fac2eb0741 0x21b442e4bf78606 0x2fee2638bea97f3 0x20c420e88e51389) (w 0x1be423548e590a6 0x2ff62ef857c938b 0x16825ffc4cb0611 0xe92273c58b09ce)) (q (w 0x23345994c018792 0x301638c87429807 0x182c603c66b033d 0xf9c1ec816e9813) (w 0x19403084929817 0x18c0328536981b 0x28de0c18a36981f 0x304622984fd0b69)))) (q (q (q (w 0x1302609c4ff051d 0x261a60ac1e703c6 0x4e43094c178796 0x79424a848f00d6) (w 0x3b409d80e89833 0x306e1498a2e81d3 0x209e35c88271271 0x1a8417c4c1d89d2)) (q (w 0x10645f346078c0e 0x307e2ed85ce97cf 0x123a610c0d30491 0x267a611c41308b2) (w 0x162c34545598ab2 0x30964e0859e8d17 0x26be2ad89af0815 0xc0c2b5845d16f1))) (q (q (w 0x225e44b848c96f3 0x226a613c58913b1 0x1d40db4c29884a 0x10ac50c4075836a) (w 0x30ae4418a5c836f 0x1702616c41d0b45 0x4fc05c4c2f9212 0x30ce0b389709863)) (q (w 0x30d63a9852909b1 0x123261bc5691495 0x214c383859f0a56 0x2ef261cc7670eda) (w 0x30e459a85290a4e 0x123a294c58908ba 0xce425c4b819702 0x30e627484b2977b))))))))) (q (q (q (q (q (q (q (q (w 0x15fa40fc2b5103d 0x100407b4c3b8baa 0x11742878874987b 0x91243ac3810ada) (w 0x10ac4de4c3f857a 0x13a459d4c418132 0x16242748a989677 0x58420f8b809533)) (q (w 0xa6c28c85be9703 0x17a45eb4c438ad2 0x2dae2878b6a988b 0x107429788950b3d) (w 0x220c54c489589d2 0x31261538244988f 0x20e627488391871 0x9125b8cb71076d))) (q (q (w 0x30c43734c398586 0x241e48384948dcf 0x27fe418885313fd 0x241e2128161120d) (w 0x2bfa2d2c9b10b49 0x211425f83b90a0e 0x1b1438a49b18dbe 0x127c24d807e95ff)) (q (w 0x127e15e85cc8937 0x16f2290c5210aa1 0x17dc5eb4c4b8b12 0x9240a28244989b) (w 0x247c2ad83b2828b 0xbcc4174c4f88ba 0x1a2c5f24c5185de 0x31561b3849298a7)))) (q (q (q (w 0x315e1b381690929 0x169a26cc1bf09b1 0x2644c04c5990a6 0x56c20f88bf1303) (w 0x316e2878b78917f 0x2d1a51cca3905c1 0x2d745368333080a 0x31761e4830914db)) (q (w 0x229a62fc2890f59 0x317c3e54c618176 0x2d32631c4e909da 0x16d25a6c45d08b2) (w 0x14ac61a495192a2 0x1efc62d87c28a57 0x131c2fa8584986b 0x319e263858498cb))) (q (q (w 0xe625f0cbe10d5d 0x10142404bd997b2 0x31ae2f488c898d3 0x295a435c42b10d5) (w 0x2c044d24a578be2 0x2b3e2c98ace934b 0x207a4eac5f513a9 0x16343eb481f8bca)) (q (w 0xbe262802e8faf 0xca377c2550ddd 0x93c62440338342 0x31be2b6871898db) (w 0x224a31fc5990c7d 0x15b428848938ad2 0x2ea61438ba88a23 0x26ba627c56b189d))))) (q (q (q (q (w 0x151c29f49af8aae 0x151e10a86fa8a7f 0xdb237dc45d0e05 0xce431086c70a1e) (w 0x4d4247848d00d2 0x288c48f81ef126a 0x1b5c1ca875f0e0e 0xe042b5845d0eb6)) (q (w 0x1d544448b350dbe 0x1c0e20e85890b46 0x234245dc5671175 0x26443548d1832a) (w 0x288e21d85ac90d7 0x31961f4826118c9 0x2612638c5010669 0x198c0b649859312))) (q (q (w 0x198e30e873e82db 0x22a2470c4c511c1 0x24e42d184f50822 0x169a4c4c5890d16) (w 0x1a4a639c4f50842 0x2c25e4c85d1792 0x2c263ac6390c96 0x31de06580cd0102)) (q (w 0x309263cc0810195 0x1cba612c83110a6 0x6c065472f809e 0x7bc2de4c7b82ca) (w 0xbc44684c7d8b82 0x233e28788ce91a3 0x15e263fca01123d 0x30943a2499d933a)))) (q (q (q (w 0x24c4c84c258af2 0x249e14089269323 0x1f12640c01f139d 0x16825fec7cd17fa) (w 0xd642d84c838aaa 0x32162ea83598b5e 0x321e17d844f0741 0x16d2644ca5d0f8d)) (q (w 0x316c3f64c8b9602 0x1f963f287e70fbe 0x1fb649380470669 0x204c646c589123d) (w 0x8443ce4815902a 0xc2c1924c8f8f8e 0x204427488169923 0x20f641e80c49927))) (q (q (w 0x12da64ac2bd0f99 0x143c59d4c97904a 0x326e2748a2c9933 0x77614087ed03b9) (w 0x1a5c39a8aa105a5 0x327612c89589543 0x2ee455583011475 0x9c264fc8451112)) (q (w 0x2c043e54ca18526 0x31220eec92703ba 0x15ac3e14b0184a6 0x2a6654c87cc9947) (w 0x2a62493c9270669 0xa043e381d503ee 0x329627487c69533 0x1fb45138a9903b9)))))) (q (q (q (q (q (w 0x14040ed41dd8502 0x32840ee41db8442 0x1fb4493892d03b6 0x233c25941dd8502) (w 0x233e3e684e90fdb 0x14b2493c135018d 0xf3c1834a2786ca 0x1cf402b430787ca)) (q (w 0x95c1224a99828a 0x32a661a87c4994f 0x1f04655c9bf0f7d 0x17ac48c4cad919a) (w 0x32c612b81b4995f 0x22a2659c15911d5 0xa641674cb58412 0x32e62fb8a8a996f))) (q (q (w 0x15da65dc8cd137d 0x27d2520c2f11482 0xbc436a4cbd884a 0x18f2660c41d197f) (w 0x13dc4154cc382d2 0x331e03588a8998b 0x332622582850b65 0xb4a665cca10599)) (q (w 0x33363a788371942 0x18d2667c5bb097d 0x29c1dc4cd19586 0x33565af853499a7) (w 0x335e28782111675 0x2e0266cc14b1625 0x28725c0c38108ba 0xa141384cdb881a)))) (q (q (q (w 0x337e14685b499bb 0x2aaa5d5c8531755 0x2c442bc4ce18ab6 0x24d2672c21119c7) (w 0xcec4544ce788ba 0x33ae153827099d3 0x2eae2b98bab0e89 0x33b6277842d0b4d)) (q (w 0x251a677c4ef0b4d 0xc0c1d94cf18526 0xc334819a99e7 0x19a64448c2a8007) (w 0x13a45d98847137d 0x30ae1278244908f 0x2bea67ac00710c9 0x5a45d14afb86d2))) (q (q (w 0x190628586409747 0xe9267bc4db0961 0x19b447a4cf98146 0x33f614185b499f7) (w 0x1cca66accd505a5 0x33fe2968cbb9976 0x1302680c5eb1371 0x19240584d03833e)) (q (w 0x123c19d84929a0b 0x34260a182729a0f 0x6e2038c071024d 0x229203bc07700fa) (w 0x10dc19a407d850a 0x27662aa89d89a17 0x11aa686c68b1151 0x11aa687c49507ee))))) (q (q (q (q (w 0x9044ef4d118dfa 0x344e21d8b6493bf 0x2bba68ac1670195 0x2ebc5ae4d178416) (w 0x32a5d7cbcf0612 0x10fc19a4d19826a 0x237268ec5b11a37 0x2ea45484d1f8a72)) (q (w 0xeee15983ba9523 0x11ec5d4c51d00ad 0x348650585cf0b9a 0x204a691c0a70195) (w 0x292692c5d90bc6 0x1d5c2d1411b8236 0x34a61b6848c9a4f 0x932643c3c7190d))) (q (q (w 0xd0418a4d2b857a 0x34be07e83349a5b 0x253a698c5551399 0x17642e54d338272) (w 0x140c22985b49a6b 0x1eec57a87b89a6f 0x23da3dcc285051a 0x34e605a83c117fe)) (q (w 0x3b259ccb390b41 0xa402b4d3b82fa 0x34ee0148d3a9a7b 0x28361e78b591419) (w 0x12c269fca0b145d 0x15546164d4191fa 0x350e14185ae985b 0x228e0b088a313b1)))) (q (q (q (w 0xb3a6a2c3cb11b5 0x2d44814d478526 0x6240bb80569a93 0x352e12a89588313) (w 0x226a651cca30f99 0x155420e88570b72 0x207409145b982ce 0x353e2c48c289a9b)) (q (w 0x354657c886d1501 0x9226a9c5e90afd 0x142c53340d781ae 0x2a1654287668a17) (w 0x35563d187030f41 0x12ea6a7c1611a9d 0x162433244bb8e26 0x35660aa848e9aaf))) (q (q (w 0x2334418839112f5 0x2af43dd439185e2 0x15d43a788370f3a 0x25ee14682850f9a) (w 0x16d455ec4ff0c05 0x20dc1018cca9ab7 0x1eba665c5750e9e 0x1f6a6aec7b51502)) (q (w 0x16c26afc80b1502 0x7f41694d5b9ab6 0x2e7a6b0c61311ea 0xa745b04d6388ba) (w 0x124c10789a29acb 0x1aea6b3cad71a0e 0x35a62478d07081e 0x35ae0a7815d0c25))))))) (q (q (q (q (q (q (w 0x31526b6c20f11e9 0x22145634c5582be 0x1c26b7c45d0dbe 0x92406b8a9901a6) (w 0x163c332407184aa 0x357c4778d5c81a7 0x1d0c3a2888910a6 0x19966aa87aa81af)) (q (w 0x200a54cc20305a9 0x30a2673c80b19ce 0x10fc0914c2982c2 0x357e0a183c29aab) (w 0x2be46b8c2990f75 0x35326bac78b1ae7 0xc244bd83c30286 0x37607080dd07aa))) (q (q (w 0x1eb2070cd5f04ed 0x1e2c0b081439532 0x35d407082830787 0x15e43a7883701ba) (w 0x9243ce83d50612 0x5a432488f481bb 0x266c563848f177e 0xa743a186df08ba)) (q (w 0x1eca070c74d0e0e 0x84437d47b39996 0x1ed63a487b48df7 0x341c249820f1511) (w 0xa143d9497b85a6 0x2b843258bbe8f67 0x2b745dfcb950c72 0x1bec4bd815502d2)))) (q (q (q (w 0xe042c88593158e 0x22243da891f08ba 0x20c43838ccb8dbe 0x1d143a6887f106e) (w 0x15d43d987430e9e 0x77412682930f3a 0x15bc1f6830d0176 0x2bd43dd47b381ba)) (q (w 0x5540b48bbe9a9b 0x1464563897b177f 0x156c2c885930a1e 0x2a0448f85c30fa6) (w 0x222436f87c308ba 0x20c43a788370e86 0x15d43a687070e8a 0xfb418680bb1396))) (q (q (w 0x280435c4d5f8ade 0x1e8c6bcca811aef 0x3743d98d5f0f3e 0x20dc181897a8f67) (w 0x25ee3a687070e9e 0x25ec0a58d2f0245 0x247c62785910b26 0x222436f87b508ba)) (q (w 0xa143a788370e86 0x148c27f8c111942 0xa142da85b10c06 0x3572091c4510146) (w 0xa346ad47b59a9a 0x48c3da4d2f88a2 0x20dc3a188890ade 0x15e4697879d0e9e))))) (q (q (q (q (w 0x1ece06e856f0f66 0x1eb43c5820312ad 0x14645df897a8f6b 0x247c2e185910b26) (w 0x20c43a188891282 0x2efe1c0845d0e8a 0x117456382831942 0x1b7c6b187430dbe)) (q (w 0x1d0c3a788371aea 0x1ed63da87c30aea 0xc0c3c74d2f8f82 0x1bec4bd81610f1f) (w 0x247c62785910b26 0x1d0c44486df10fe 0x341c36146fb88ba 0x58428a89ed0c7a))) (q (q (w 0x1e2c5bc830318aa 0x1bec14e829b0f7e 0x1b7c38387c308ba 0xf842bc87430e9a) (w 0x1ecc06e80bb1a5e 0x5b206ec7cd0f3a 0x3743e2406180c2 0x1f041f087be81bb)) (q (w 0x1b7c1dc8ac70606 0x1f0c22e85790e86 0x1f3406e80b5014e 0x1f0206ec7bd0f8a) (w 0x1ece3e583cb1aae 0x23d2070c41d01c1 0xee45ddc3891776 0x1efc18183b31902)))) (q (q (q (w 0xa7407087c107c2 0x1ecc3e1845d191a 0x1d3436f88890d6a 0x1e743e586b90e86) (w 0x37606e80bb0f9a 0xb34167820f02d9 0x1ef406e87c481c3 0x1ece4368cb681bb)) (q (w 0x1c1c45483610919 0x2f743af815502d2 0x162422e8a1d1136 0x34be1788b7a90db) (w 0xc0c1d98d4d8f82 0x356e3e0845d0702 0xf8c6aec7c30f7e 0x1f343ce83d707d6))) (q (q (w 0x3763e280dd0f92 0x358a6afc3031ac5 0xc0c0b0841f0dc6 0xbc446c84b68dc7) (w 0x2ad62ca8ab491b3 0x3741c78d4b07d9 0x35ee46f80dc9aeb 0x13246bec9450371)) (q (w 0x2f426c0c02d1aff 0x2b8c2e185910b26 0x3604403850f1556 0x1b7c4448707158e) (w 0x360e02c87430e9a 0x2b1c39e8ab50fa9 0x1b7c12a8d8300ae 0x2a826c1c7431112)))))) (q (q (q (q (q (w 0x220c28782551722 0xb412a8d81100e 0x21fc4448d8308ba 0x15d2550c5750e86) (w 0x36165638d83940e 0x2cc1ea80a71541 0x2a8606e8d751af6 0x1f226bac92900ad)) (q (w 0x1c0c3e54aa19542 0x355c4054d878f86 0x2236206888c9b13 0x308c2de85150d85) (w 0x341c3c88b950c7a 0x2e5449788a89b17 0x6ea497c29b00d6 0x16d430185450a82))) (q (q (w 0x6ee2288285114a 0x156c2ca83b50fa9 0x1f445fb87d48a83 0x22242a085c10532) (w 0x15062ba87430dbe 0x15062a0845d0f85 0x3594167829b1b15 0x1fc43c8816118aa)) (q (w 0x124c6838cc68a8b 0x58414e851511d6 0x1e3c2e085bd1886 0xed41dc855b070e) (w 0x222441b87070a8a 0x1d0c3a7874d0dbe 0x2e444ab45458aea 0x6ec2a2845d0f22)))) (q (q (q (w 0x1ffa0ddc3ed0a82 0xed42ad8aab1afe 0x15d43a186df1112 0x6ec1f087fb08ba) (w 0x29c05a80b301b2 0x2a8406e82551af6 0x5a455485488377 0x1ffc26d88a90992)) (q (w 0x359449c85070a2a 0x1c1c6258aab1886 0x1044444883710a6 0x1d3c3a2874d0842) (w 0x16242ba89f50e86 0xf843fd880308ba 0x281c1dc43ed87aa 0x1f0c2a2c3030ae2))) (q (q (w 0x306c167478f8f7e 0x27d43a78487106e 0x1e3c22e880b0aea 0xfb46bd80a7016a) (w 0x2a8406e81bb0bfe 0x2e5428a8b348377 0x3154683829b1152 0x1bfc1678d651846)) (q (w 0x117437486df106e 0x198438543ed82c2 0x108c01a8d070222 0x196c35d863901ee) (w 0x2bc28a86470c96 0xe2414e829b166a 0x27b41d98c4f0ab6 0x117418183ed0772))))) (q (q (q (q (w 0x31545dd403582c2 0xb3c6b283b90766 0x1db441b86c50e0e 0x117418180350ede) (w 0x6ec3e4403582c2 0x13243268d7c815f 0x29c44a087cf0fce 0x2224484802d04aa)) (q (w 0x30ba0ddc5730e86 0xfb636f83b30ab6 0x19363f18d850fd1 0x1f841f085450fbd) (w 0x29c05a87e30c9a 0x151605787e91af6 0x151422e89590fc5 0x2be06e8255015e))) (q (q (w 0xfb22a2c7070e99 0x2bc3e243ed9112 0x19366548806815f 0x1b8a3c7cc350f8d) (w 0x1efc3e0878b08ba 0x131c32646e38f86 0x6e44a2864c8f9f 0xfac1eb82550f9e)) (q (w 0x21ba326c0d90166 0x1fd417884b1050a 0x15ee2bd84c7102a 0x10340aa8bc30c35) (w 0xa14181807105a2 0x7dc4a288150fea 0x164c28c857b0372 0x247c4a085c30b22)))) (q (q (q (w 0xe0406c83eb0526 0x1b8446686e9106e 0x1eec39e805700b2 0x24d443887691502) (w 0x2cc12a80a708ba 0x35f2038c255048a 0x316c3ff857b898e 0x95432680710fde)) (q (w 0x2bc1f183eb01ba 0x1c66bd80d90166 0xf8c1f583d70dc5 0x1f92038c0af00e2) (w 0x36403887e30af6 0x37412a8d7b0166 0x1c605783eb07ae 0x203230dc2551841))) (q (q (w 0x2032326c4c71766 0x19340dc8945176e 0x3644fd86e50d66 0x1ff412a80a70166) (w 0xfac3f9830307c6 0x2eca06cc3d7100a 0x19361c082f117b2 0x2bc03880d90491)) (q (w 0x6ca038c0dd04aa 0x1ca428d40af843a 0x1d142748c5881b3 0x1c603887cc81bb) (w 0x354a371cb9b062d 0x143c38c47cf898e 0x9340a483be8fa3 0x1f8622c8af28fab)))))))) (q (q (q (q (q (q (q (w 0x16a42d584ff1041 0x15442a685ff09fa 0xc7c12681f303ea 0x39401483211a7a) (w 0xa4678824c8053 0xf0418087d10f8e 0x15d43a1874f106e 0x1c45da80b50f92)) (q (w 0xa603880b50faa 0x1e2c0f9c9ef111d 0x15d43a687070052 0x1f0c03880b50f92) (w 0xc7e4e58bbe8053 0x2b1c6b180bb0f3a 0x15d43a1845d0dbe 0x1e1a190c7c90052))) (q (q (w 0x1d34383888f0f6a 0x11741d685751b0e 0x1eec3dc82708aa3 0x2a0440b87a90f2e) (w 0x1da444787030aea 0x21c441b86ff0e86 0x9041da86e90dbe 0x11741c08321014e)) (q (w 0x27bc2e040298052 0xa601487bc8643 0x16442618ae11691 0x5540b483210ab6) (w 0xa4c1e082d30602 0x1d0c4448845049a 0x20c4551874f106e 0x332a190c5750e8a)))) (q (q (q (w 0xc8414987c31abe 0x7743d68203049a 0x34404780710176 0x20dc3a186df10fe) (w 0x1c1c3a288310e9e 0x1f0a190c5750e9a 0xc842a8878b03e6 0xa406880710176)) (q (w 0x1e742ba874d0e0e 0x17044f787c283e7 0x1eec2ca82991502 0x15d43a1888903e6) (w 0x1f2401480d100e2 0x52c07240298f7a 0x34f42c8859312f6 0x1bec48f8941189e))) (q (q (w 0x222436f82930576 0x1f0c126845d0e86 0x7ce141892900e2 0x124a190c75711dd) (w 0x5a416a855180d6 0x312c6b285151152 0x222441b87071886 0x1d3c3a684210822)) (q (w 0x11744f389f50e86 0x206449745a98b12 0x359416784931a0e 0x1d3444488370e0e) (w 0x279c47587430e9e 0x20fa2d5c16108ba 0x584126896b0526 0xe9420288328bff))))) (q (q (q (q (w 0x20dc1e146fb877e 0x15e43a7812303e6 0xa43e080710df6 0x272c4f441f38f3a) (w 0x1f0a1e1c3bf08aa 0x1d0c44483c30b52 0x1c40f987cb12d6 0xe94446878a83e7)) (q (w 0x11743e0807119ba 0xf0e3a687070f86 0xf0c37dc5a90f95 0x2d412087c30af2) (w 0x1eb20f9c02903e6 0x9062d885b5157a 0x34405185ff0f15 0x7ce01487c103e6))) (q (q (w 0xc7423e813d01c9 0xefc1d283a7080a 0x1f0c05a83c10612 0x1c43e087bb1af2) (w 0xefa072c1f30052 0x1f0c57c86930c4a 0x165414c8d790f16 0x3443e087bb0146)) (q (w 0xa403881f301ca 0x114466f40298f92 0xa601487bc81a3 0x1eec6bc89590f85) (w 0x358c053831e81cb 0x1f0c3ce845d126a 0x2ec35c87430dbe 0x1f243e0802912b2)))) (q (q (q (w 0x5846b3895683e7 0x2b746b2878b006a 0x20dc38387c308ba 0x15e43a7874d0246) (w 0x256413281f30176 0x16ac3c340358052 0xd448887a30247 0x1c4014895903e6)) (q (w 0x256437d87c2863b 0x1f24014831d063f 0x1f0c01a8122863b 0xc74051802912b2) (w 0x1f24014831f03e6 0x48e10187ae806b 0x1f2401a802901c9 0x35b416a40298f7a))) (q (q (w 0xd656e8d6b059e 0x1f0a014c0290f89 0xed2072c7bb1502 0x21d43e141f3826a) (w 0x16042f487c10f8e 0xa40388c9d04b2 0xa464e8d5c863b 0xa418e825913ae)) (q (w 0xa412c858300e2 0xa464e866500e2 0x34ec6ba431d863a 0xc7e0518285125a) (w 0xf0e44488831281 0x9c42d5c2830f59 0x14bc14984ed0bff 0xf0c349873105a2)))))) (q (q (q (q (q (w 0x1f0c18f878b02c2 0x1e3c3e3850f191e 0xc7e12c88510bd2 0x1eb4068888b0f15) (w 0x224c41b84db09da 0x3942ca82990ede 0x1f1c22e831f0f76 0x21442f487c3191e)) (q (w 0x1c4014831d193a 0x28c5ea886c81a3 0x145428c8c290f16 0x162422e8b790606) (w 0x305c3e587c30f7e 0x34430088e10612 0x964038831d10a2 0x27bc55540298052))) (q (q (w 0xc045dc871d0ed2 0x1b7c66983ec81a3 0x1f1401487bc863b 0x15c418e87428053) (w 0x1f0c181845d063f 0xc244c387c90f7e 0xfb6014825500e2 0x1f042b88d6f0e85)) (q (w 0x236c12a87c90f86 0x189601480711a96 0xa2332c87b0ae1 0x13243e346fb9a96) (w 0xd7c1e1832b0e3b 0x1d0c3a687070926 0x1e2c22e81610ae2 0x1bec18587c90f86)))) (q (q (q (w 0x1c41f6802d0c4a 0x1fba1e1c02904aa 0x15c21f6c3b90606 0xc0c18f46258a8a) (w 0xc7c0dd87de863f 0x1f9a0ddc25508ba 0xed46c0855b1556 0x222446f80a70166)) (q (w 0x1f7c2b887430dbe 0x1f8c12a845d063e 0xf0c3f480291a96 0x1d5e6c487fa8787) (w 0x237c05385a919cd 0x1d5c35c87430dbe 0x15c405780d68b53 0x3b40be80570e7a))) (q (q (w 0x237c05980a304aa 0x15c39e854081af 0x2cc06b8027005a 0x1c42d488df014e) (w 0xf0c37d802904aa 0x202c65e879081af 0x1e2c6a787ca8a83 0x35c2a0845d0b53)) (q (w 0x1fda06bc3c30df6 0xee464983031b02 0x1db442986c51272 0x1cf43dd8a810ece) (w 0x117412a817d00ae 0x205c46f80b3014e 0xee44398c8c8a83 0x1fdc51783030526))))) (q (q (q (q (w 0x9542a080ed005a 0x1c0c40080a308ba 0x150640b88df014e 0x11742a08d4f0f2d) (w 0x35c40b8d4b1012 0x35e1e1802900e2 0x1f9c2b88a011555 0xc7c05987df1b02)) (q (w 0x352c3f1845d0376 0x1fac2c4802904aa 0x35e1e180d70fd2 0xcd20ddcce10769) (w 0x15062d883c38876 0x1bee6a182830a06 0xfb206bc0d70f89 0x2a043b686c5126a))) (q (q (w 0x89465843ed88ba 0x296418d4225898e 0x201c17883651566 0x8941f687fb0fe2) (w 0x2cc02b873d0f76 0x95406b88df014e 0x160a112c0291a96 0x2cc6be43ed97fe)) (q (w 0x1e3c26386c591be 0x1c469c88cb04aa 0x1c6014825501ae 0x2f3c6a584c70f1d) (w 0x8923abc255113a 0x1c400a8027005a 0x1f1406b80290eae 0x1a1c3a540298f7a)))) (q (q (q (w 0xa601487cc80e3 0x286a06bc20b11d5 0xbc464b4225814e 0xbdc25b475792d6) (w 0x154603385508ecf 0x35523c8c06902d9 0x216c50e47b581fa 0x1f460aa8cc28f73)) (q (w 0x1f56107815d05a5 0x1f7e1088b8714bd 0x125227dc72709f5 0x1174447472780ca) (w 0x17a46088d1c8fc7 0x1f9e14687ac8fcb 0x1eb43f9cc6b0f8d 0xd6468d47f78fce))) (q (q (w 0x23fc16947fb8b62 0x218a400c2110a1e 0x1a4c1b28369108a 0x117423082d319aa) (w 0x40a402c50f0422 0xa3452a48098282 0x17042c98bca9017 0x2e542df480d8b86)) (q (w 0x2f8418a48159796 0x143c43e431585e2 0x13ee19e84fa902f 0x20660b084250f71) (w 0x9da410caf90f15 0x1ae2404c2711012 0xa143da4833907e 0x20fe44f888e8f6b))))))) (q (q (q (q (q (q (w 0xb4c42dc06b0929 0x11846ac487382d2 0x1f0c5e087be90f7 0x13b41b287249117) (w 0x12e638884b88e4b 0x11f4199843b168d 0x2f045ae83c1028e 0x1ed419a43ed87da)) (q (w 0x164c22c85c08f6b 0x224e05389ca911b 0x142a44ec5030b69 0x9c43dd450b8c2a) (w 0x2f02452c2930532 0x11845e548cb84ae 0x20542308aa691c3 0x2e8247fcb9905a6))) (q (q (w 0x20544068201090a 0xd8c24a480d9796 0xbd41cd49098836 0x86634482189223) (w 0x23da344c1dd0f75 0x1a9417c492d8996 0x20064028800925f 0x3323fdc2850ff5)) (q (w 0x10ac3dc497b802e 0x261e13a83348f73 0x32d24e5cc0d0195 0x23842e049d789ce) (w 0x182431348e18b7e 0x27be47080250b22 0xdb4012862d0d99 0x3340328aed0626)))) (q (q (q (w 0x1302316c39b092a 0x1b346944a0783d6 0x1d9250dc63d14a6 0x13f42d947658996) (w 0xa43ba4a5988a6 0x188c561898294e3 0x18d432480b10e9e 0x2dfc43981fd1ac2)) (q (w 0x117443d874f106e 0x1d343838167091e 0x1d144188991114a 0x80c12048738aea) (w 0x90445282d28483 0x1d3c41b8873081a 0x29c40b387c90aea 0x34146b042418f8a))) (q (q (w 0x2e04063899110f6 0x59c04c841f02ae 0x20c43a78623106e 0x15d43a687070e8a) (w 0x90454c87e690e7 0x1d3c41b88730f16 0x1f140b387c90aea 0x2014247424194e2)) (q (w 0x59c5bf869b0e0e 0x20163e381a1191e 0x22943e381671001 0x90453887c50fca) (w 0x1f0c5c587be90e7 0x2642f48b810c2e 0x201640287c49543 0x1fb409f84db12a1))))) (q (q (q (q (w 0xa643dd8273049a 0x323c3e388050526 0x21cc3c5841f1542 0x90453881a10f8a) (w 0x1efc010872290e7 0x222433b80e51716 0xa643a486930d2e 0xa143f387bb0406)) (q (w 0x80c5a740e58bd2 0x2b74591800d068a 0x4541cd82d5059e 0x194c32e88310d2e) (w 0x1f0a4a8c0990ca2 0x2cb43df8b8b1702 0x1e2c04c841f12a2 0x3960b385e901ca))) (q (q (w 0x1eec2ca82991911 0x23d40448d049543 0x260c402810f10f6 0x26420f81570fc6) (w 0x1c1c55082850f16 0x1a6c444865d0ca6 0xb5434986950d2e 0x90443980e5191e)) (q (w 0x29c43e281670342 0x229441987c881cb 0x9063e28a7102ce 0x2016169821511fd) (w 0x82c316c00d0c59 0x26420f88c1022a 0xa14141878b0f5a 0x20cc47582990f76)))) (q (q (q (w 0x198441887070482 0x1d3c3a2874d0c46 0x1f140b387c90d72 0x222a120c0e514e2) (w 0x263422e887384ae 0x2a9e0b388ff891e 0x2a9c385883710b9 0x186442e4aa78f8e)) (q (w 0x10343e285b509b6 0x1e741208c45154e 0x18663e28a7101ca 0x59c3f1898d10e5) (w 0x229430c47e3883e 0x1f1c1058a648c33 0xa143f387bb188a 0x18b41cd4a658f3a))) (q (q (w 0x20c43298707022a 0x1a5434b869b0cba 0x2640b38523059e 0x227c167462d883e) (w 0x1e2c31687c70fc6 0x18b63ce816714ca 0x82c4c1895b15dd 0x1eb43e380a70132)) (q (w 0xa0c3e782470f16 0xa643dd8257050a 0x90430c862d0526 0x29c43e280e50f3a) (w 0x906101872281cb 0x1aec31085910a2d 0x145e1b686c90d8e 0x12e619c833d0971)))))) (q (q (q (q (q (w 0xe4c17b88650199 0x19760b388328c33 0x145e18988e10a2d 0x20ce16a8859021d) (w 0xe6c4e08aed0a2d 0x22244188653019a 0x1f8434986950d2e 0x20c44e04517892a)) (q (w 0x21ec458870110b3 0xbb4012489f88c2 0x299600482111796 0x8541b4899505a5) (w 0x1c1c39380cc932b 0x1c9e34b869b0ca6 0x59c528820f12b9 0x59c44f851692bb))) (q (q (w 0x1c9c28bc69b0e0e 0x22fe1b288be8e4f 0xe62218c4311381 0x355c3e44a718ab6) (w 0x162442b4aa78f96 0x2af63838bf29553 0x167c44a875f0b76 0x225620e858909d2)) (q (w 0x12e627a84b913d5 0x12ee17884bb0b3d 0x12e4454836d09c6 0x10742c487e1092a) (w 0x2a9a25cc63d0d9a 0x215c3ba49eb81ca 0x2a9e01487cb0b12 0x2a361c08a8d0769)))) (q (q (q (w 0x1d8441b8bdf0971 0xa6c14e8523143a 0x1f2c0b3841d0f3a 0x1f1c64788948973) (w 0x12e63e587750972 0x1f2c20e85891131 0x2a9c1498ca70972 0x26c4bd44b98052)) (q (w 0x39425c89ea912b 0x32a072c5b7058e 0x2bbc4c881a918ea 0x20dc31186d71646) (w 0x1c0c50e87610eb6 0x2aa20d4c167083a 0xb1c01487751106 0xa740d444b98b6e))) (q (q (w 0x39412b879d0536 0xb1c25c80290eea 0x27d43e441a98b6e 0x1dd4554841d0352) (w 0x6a62db82c70052 0x1dbc3118cf50199 0x2e644c68909100a 0x12e60b389950a2e)) (q (w 0x16fc0668a650735 0x1c0444486231062 0x116425c86ff0e16 0x188431382d31162) (w 0x59c4ca85171732 0x1c0e0b387268973 0x31c0448a8718e9 0x64c101883314a2))))) (q (q (q (q (w 0x1eb404c841f12a2 0x229414282830f16 0x1eec14e829b02ce 0x95c44141938532) (w 0x1dd40c9879d0e4f 0x20844ae85168327 0x145e0838099083e 0x59c3f288010f8d)) (q (w 0x3940c985170f16 0x6a43e580290eea 0x1f9a400c5b7058e 0x145c3c58801032a) (w 0x6a43e581930eea 0xb1c2db802901ca 0x1c0442c84b88a2f 0x26420f87e3113e))) (q (q (w 0xa3f1c79d02ce 0x1dd428b80930136 0x16dc16380e50052 0x1c0e381885c9003) (w 0x1c178893d13dd 0x1b044d780cd0732 0x1a6444488310ca6 0x217434986950d2e)) (q (w 0x16d426d833501fa 0x1c0c206840f0836 0x1f8c3c581671a6e 0x1e743168c450f8e) (w 0x6a43e581930a2e 0x1eb407280290eea 0x1c0e40085b7058e 0x12e60b3889f0971)))) (q (q (q (w 0x2f2c43284dd144d 0x297c43947e39152 0x1c3f18461015a 0x1c1c36080c7019a) (w 0x1dbc3b6876b0c46 0xb4c5cc821511c2 0x1dae2ca879d02ce 0x1dac34988891541)) (q (w 0x165425c840f0836 0x1f1c40087030f76 0x1e740728193188a 0x6a43e587750a2e) (w 0x12e62db82c70052 0x23842c8861514cd 0x23fc48487e11112 0x2174349869b0e0e))) (q (q (w 0x145c3ce8c450f8e 0x6a407287cb0326 0x1dd404d809302ce 0x1c0e16385b70052) (w 0x1c0c1b4850b0a65 0x23fc34c86c10416 0x12e442e869b0e0e 0x145c3ce8c450f8e)) (q (w 0x6a407287cb0326 0x1dd404d809302ce 0x142e16385b70052 0x182452f86270049) (w 0x2384406859108c2 0xda428785328e07 0x142c06680070e06 0x242447f840d13a6)))))))))) (q (q (q (w 0x194c36087070fc2 0x1a5c34c869b1112 0x12e442e820b0d26 0x1e743168c450f8e) (w 0x1f2c07281930a2e 0xa43ba81670352 0x239a003c2c70b6e 0x1eb43c581c90132)) (q (w 0x1eec141828511d6 0x198432e8299114a 0x1c3e485750e9e 0x6a43e5877502ce) (w 0x16dc163802901ca 0x3960b18634800f 0x2202003c0070f89 0x7ec4eb41938c46))) (q (q (w 0x65427687ec8353 0x142e27489be8973 0x16ec2b88c6f0e85 0x168a28bc31f0606) (w 0x25140da4533882a 0x18b61c08cf2836b 0x19763ad8711137d 0x1b1601684c90d89)) (w 0xe52381c4c91171 0x3b5c42905ea 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,198180376320032772),(3,1008876143438897217),(9,130868728892618215167950853),(20,1144037463540572278),(23,75264524615074624495222936),(25,66498742336049359281422377),(26,14611262528082074214429),(39,222654191878160),(48,29015916919841163728584713),(54,126940162754778232313184264),(56,3088713),(57,12987070831177568526368),(58,127555698237585),(59,1044950024864473233),(62,1153060607123480733),(87,828757450534666376),(97,983009017180687201164110921732),(98,1441214007528112169),(100,14500401896562293391368),(104,65289927255440468283965553),(105,4612231018859996028987),(106,6789194545579070529687),(107,4464643552720510623776),(108,14462814868921438257198),(110,207266331369564),(112,6490608777303409500866889977659416),(114,14462540113055049826329),(116,7969822189595405746312),(117,7969961814928219381896),(141,103914654597269),(145,6862963450293881544745),(161,1441246443120959520),(162,1507487),(171,10330361344806667583505),(181,19344510362924130330935312),(182,29015916919841163728584720),(183,544757697216952384430357291049),(196,106114550341785),(201,15975736152918889537556),(212,940872212109508208661860032542),(218,1085495065894527134),(219,12544348967910376710164),(221,945889557857612062424340029462),(225,742854090684827965437199548428),(237,8892253984817318969484),(238,12550774941),(248,124825649438156246720266278),(249,103367511432038389123637279),(267,19344621101943065130811408),(268,33851730937318615227285520),(269,122105640140007374858846224),(270,97318390276254),(272,132503030833310),(274,15237690713304847761478),(275,132504104607902),(277,7646782895129943963369342866276398),(279,309521886043776919736875819033),(281,1860053724232826930),(286,8855234388183685071007),(288,1333101226849804296),(293,104465953972377),(314,986392784616775837),(337,2361467000100271407120),(340,106115691405456),(347,1585320401322631191),(352,140200551866512),(387,136904298930375),(394,3394583760616230035526),(398,124828379849051617574445126),(399,55615273720268096669409353),(400,69827377963053),(404,8560262144282467025032),(408,222658218901580),(421,128452353245149422426816524),(425,8560284664479895593158),(428,140754468577468),(429,4482927558662444386088048768786577),(440,77379554481080115515695264),(454,14942268070955837972498),(456,1878051627853226020),(469,9335174021313602289812),(477,9445881502955711504568),(481,139103053717708),(502,5152358512251300075353120095797417),(513,126941712488478997090025498),(515,121510733250747),(535,32040076413534074370097180),(536,56494705144215067146147937672832974868),(589,68010305578557651431817352),(591,140754603065531),(604,572019278304616489),(605,37783433354950489835905060),(619,15237542090670196015154),(620,124826092376219787238793261),(627,208915598762029),(633,4464621008332752396313),(637,37480832969676654895570988),(645,1603350194404630601),(646,13577312604388931788841),(648,4169356017811304349743),(651,55615273720268096199532607),(656,77380624486820779138613422),(658,508954592353525780),(660,38388006967742994066366513),(661,68623870016171696092851109714976915486),(665,1711436586065551445),(671,1148550411768570033),(672,1153060607123620028),(673,1878051627853226004),(674,3088737),(675,940872212958121492495670321182),(680,1585320401456996369),(684,66527701655588),(686,1720444882952634419),(688,15385134061505196023827),(701,9187564017383965442184),(707,9445854489603344892057),(722,563017030879117380),(724,9297861644516982505537),(725,139100906020908),(732,38388006994764591360647193),(737,1720444884026638398),(738,1477220814650114065),(758,1139547609419489464),(767,139100973129772),(771,3099395317541934088196),(772,213862125879372),(773,26373931012),(774,26642366468),(775,207182076741550084),(776,220459195646028),(777,217706389553168),(778,27447672836),(779,3579051196402905620505),(780,381131704951085179257718816844471825801232),(781,119308354265237),(782,23958855798),(783,3514653),(784,213858098855952),(785,3547417),(786,23690420342),(789,3252489),(790,12618104422856248696905),(792,3219725),(793,129660245848911147956273160),(794,215507366297616),(795,14757800630218742456338),(796,220455168622608),(797,126035018123768025208995866),(798,224853215133712),(799,124834135071054884078067732),(800,128453054356550356233445418),(801,3219733),(804,3252503),(806,4685981949314579636244),(809,3449113),(811,3121433),(812,208915598884977),(813,3219739),(814,209464213545033),(815,140754468700269),(816,3547421),(817,545000433345994793),(818,24093073526),(819,3252517),(820,1860087809697595505),(822,3252519),(824,3350823),(827,3449129),(828,14508622630536774728990728),(830,3547433),(831,3219755),(833,3416365),(834,3547437),(835,3481929),(836,11611119674),(837,25502392427),(838,3383611),(840,28991586340),(846,21542936694),(847,3219781),(849,3219805),(850,3252549),(852,3252551),(856,3449161),(857,3481959),(858,3514697),(860,25233973369),(861,216061149134924),(862,217710416576588),(863,115457101795695841719967806),(864,3481969),(865,224307486343244),(866,1085478023464296601),(871,1783634368037486621),(872,72845197015620544632070284),(874,1697925785170124868),(875,3449173),(877,3514709),(879,3383639),(881,1616832403098599432),(883,1148535565274251415),(885,208915598368813),(886,869297544030847129),(887,102815948415129),(888,56494705077362980072706904352641679376),(889,77077913394053208400593041),(893,1153060607123480749),(897,72846082639502610793832584),(898,2892105),(899,3514721),(900,77077913344507014825640081),(903,544982288719708180),(904,3449189),(905,3121509),(908,227057070882886),(910,128106594902128),(911,85838345315541998721253396),(913,1333091881000968200),(914,13577312598339336282157),(915,16711491647),(918,111230584243927054409138224),(919,201763470950416),(923,195720653414441),(924,13577312604387119833129),(926,12550865071),(927,195720317870121),(928,140754602672223),(931,9445881489759491457184),(932,1441187619047579689),(936,1607811458002092040),(937,34156065550755547924774942),(939,66526158331940),(940,279803768023152512159233417241),(945,140200350539951),(946,1153058408234557609),(947,195718774292485),(949,1531270608053706781),(955,1711436583582261277),(956,1333126515751460900),(958,9445746396616224669777),(959,195718774333445),(962,229253878980613),(967,1080981571735904353),(968,29017208250474767954706456),(969,1008892082800304153),(973,6346436628220253446184),(984,797230050293841964),(985,1724948480633823264),(986,9334971338436092600468),(988,38388006841624610300231709),(999,1139547611097137321),(1000,1842025578270933025),(1002,11806208975237504278545),(1003,68725584339012),(1006,68727597391917),(1007,279803768797938281253171437600),(1010,1139547611097170077),(1011,139100905775148),(1017,1139547607540277360),(1019,1139547605459402796),(1021,140754468429981),(1028,119859385426076),(1029,9445872508950931677341),(1034,63473212956937401439810727507025707024),(1035,1860056473012150310),(1036,4686035998006323953693),(1037,12987016787980898795549),(1038,16980353181),(1039,140203907358895),(1041,123706736386205),(1042,3088741),(1043,69827377963116),(1044,25569468534),(1045,563017031751745644),(1046,208915598770235),(1047,477431043624943620),(1048,3416405),(1050,16980353237),(1051,3547457),(1052,68727664943140),(1053,2629929),(1054,1697919186288230441),(1055,11843246596168138367005),(1056,545000430460452896),(1057,1153058409979248809),(1058,3383655),(1059,4686036006803893559369),(1060,8191345281054069211292),(1061,828759099802067089),(1062,572025880273657885),(1063,1153058408100200601),(1064,140754200207513),(1065,3416445),(1066,3121473),(1067,37783433305407044301864985),(1068,1878068670753316884),(1069,12986944727636202749969),(1070,1441205211435089945),(1071,4464621008333893345312),(1072,12987070831177568092189),(1073,886400735498681953757652303888),(1074,21762362033678585266511876),(1075,123706736386201),(1076,1711436586065502237),(1077,37782068178780597851987990),(1078,172884213976857684588979751622333895811118),(1079,140754468438125),(1080,3449175),(1082,6788973838406708289621),(1083,1441187618107924505),(1084,12987079838376689066016),(1085,12987079838376688885791),(1086,227057070882854),(1087,3449209),(1090,1507351),(1091,12618401673626264461394),(1092,3383679),(1093,1121497473627111496),(1094,14093884494344469831742),(1095,12986944728738130567197),(1096,1724940787072729168),(1097,516119),(1098,10330559509787811454981),(1099,29319919527918515348176964),(1101,4612235510914550038560),(1102,1139531665762648237),(1104,1445708813008863264),(1105,4612222000113721409565),(1106,103362616369215),(1107,14362804376),(1108,3911115109377417396240),(1109,111225344855148634541785118),(1110,210565000568940),(1111,1153058408234655928),(1113,77380144857964063808299177),(1114,141295566651456),(1115,101716168220792),(1117,544986138285875268),(1118,1697903794266341396),(1119,4169401056556356968473),(1120,12544222866020157857812),(1121,4464643526332030255136),(1122,1531271707766587412),(1123,1697910392007295008),(1124,1153060609002537133),(1125,136903627710633),(1126,3416421),(1127,1143983032412536868),(1128,4169401056556357099561),(1129,106114751733918),(1130,106114617516182),(1131,886442448273181220496038871110),(1132,414377900465791012),(1133,1139529467276009625),(1134,140754603065537),(1135,11342651542),(1137,12986944727638283100185),(1138,1878069770600488980),(1140,208915598639163),(1141,545000430460338208),(1142,37783101264002722010832921),(1143,208915733127213),(1144,66524815949856),(1145,127554691473544),(1146,1783495275789672464),(1147,136904768684201),(1148,1121523864859910313),(1149,140754468577477),(1150,140754467790941),(1152,140200283406486),(1153,106115422945430),(1154,106390084321065884673318929),(1155,4612172460518827106333),(1156,12987016787981436035104),(1157,66528372883492),(1158,77380144799410671112683673),(1159,77380587593328782958895257),(1160,1531274456545730580),(1161,1153060607593291933),(1162,1153060607123529885),(1163,860288695642955912),(1164,1153060607928795293),(1165,1153058409979510985),(1166,1153060607593242781),(1167,14093884496543493054526),(1168,1153061707440644286),(1169,1148557008301646014),(1170,1148557009912299708),(1171,10330460425648139870228),(1172,12617998511),(1173,1657394489444892752),(1174,136903694819497),(1175,14647093138680357363716),(1176,1139543211976917165),(1177,4612235510914080219156),(1178,12618104422856248696854),(1179,1324083581831913481),(1180,208915733127276),(1181,13577312604388260708369),(1182,13577312604388260847633),(1183,387326062171930628),(1184,14093884491595690729534),(1185,139104396091610),(1186,132503030800542),(1187,175932665503806),(1188,1013430327178879174),(1189,68727665008748),(1190,32039855012065095822385156),(1191,4648863265240255807504),(1192,5699671563204527966104521546113049),(1193,1139531116543770772),(1194,309519165554800374005033672729),(1195,544988885588246557),(1196,14429913241),(1197,2629913),(1199,19647332181193240051105812),(1200,3514649),(1201,4464440851152175808532),(1202,544953148775776276),(1203,119859250946199),(1204,77380144848943669944123561),(1205,3080313),(1206,118210252054681),(1207,140754200305817),(1208,10330505466592283009044),(1209,84628386370159656615223316),(1210,1153058408234492057),(1211,118210252177561),(1212,16711663769),(1214,1531271707766628372),(1215,13134590733973237112868),(1216,12544222866020493402137),(1217,10330613566177009647636),(1218,1337628468661788708),(1219,918838790206218397),(1220,114852638899387776645709840),(1221,1441187619047448601),(1222,12987016787981905764384),(1223,2695489),(1224,1531274456545304595),(1225,19647332181198188591710216),(1227,84628386424220445135052825),(1228,2398292924906760044552),(1229,544986138285875220),(1230,8121057316),(1231,66528373211172),(1232,185270796533776),(1233,33852911664062715025145872),(1234,1139541012483276844),(1235,1477288984572379144),(1236,544971292059967520),(1237,13208440778807485063241),(1238,4464621025926280749085),(1240,124831036756658983583399958),(1241,106114751766686),(1242,1612353543623745574),(1243,4612235519711582486576),(1244,1153058408905760952),(1245,1121520016703365304),(1246,4612235508165166907412),(1247,195720318197833),(1248,1531291499445788692),(1249,1121528813467541688),(1250,14757962764753532796958),(1251,486436594216673300),(1252,4464621025928092917792),(1253,871594416043372443829702672401),(1254,68727665008753),(1255,12101501001654192971784),(1256,1139532766214004890),(1257,139102986403949),(1258,136905372737737),(1259,7707625161601091245357957453815838),(1260,1711436585864273949),(1261,1711436584387567645),(1262,2941225),(1263,9187491980683735720121),(1264,1153060609002799309),(1265,3468379744110322982980),(1266,3088753),(1267,25233924183),(1268,14093884498194169839678),(1270,12618104424505784590406),(1272,1062217843633652317277527416852),(1273,563017031751745628),(1274,69827377963100),(1275,17114341560),(1276,13577312604388260913200),(1277,12618104419007823659030),(1278,1531291499445788740),(1279,1878069770264944708),(1280,3137913),(1281,572025880273715259),(1282,563016481794523228),(1283,1612353545167167535),(1284,122060287959193),(1285,17114325136),(1286,1148554810352214231),(1287,12953575568),(1288,15906611418),(1289,77380144830936419401334960),(1290,208915598639149),(1291,121504558719097),(1292,1531274456680013844),(1293,479138676391006790313075052178859580702736),(1294,208915733127260),(1295,1657456062095818800),(1296,89464679944441726964629529),(1297,1153060608667246805),(1298,38387305910397901178519568),(1300,1085478023464353961),(1301,106115624067225),(1302,572025880273846364),(1303,12752068761),(1304,14429962393),(1305,1153061707172241598),(1306,106115624018070),(1307,106114550341789),(1308,77378373754336014710939805),(1309,118761685827679),(1310,1153061707440677054),(1311,4612235524110300315740),(1312,4464643549973073960996),(1313,140203706007647),(1314,196828621357094),(1315,1477227411921223688),(1316,216058665672722),(1317,1612358493506773030),(1318,9408924951217289167008),(1319,111225344855148634877329441),(1320,10330613552982870097937),(1321,38387305919409498479771664),(1322,9445872508950931800237),(1323,1139543211641413805),(1324,9445872508949925167261),(1325,195718774595620),(1326,1720444884832100414),(1327,12987016787982039982112),(1328,140753461846142),(1329,486432745120645188),(1331,1837526928593756245),(1332,11806208963692498034720),(1333,123149664657433),(1334,628948803854358431068067528902),(1335,1720444884227702843),(1336,1531291498975887380),(1337,12544222866021097381913),(1338,1787976882499805188),(1339,292182262238213470250569220116),(1340,11843246591220134420505),(1341,1153039714858549344),(1342,136903762042976),(1343,572019279445581865),(1344,14093884482798926438459),(1345,328801260268716040),(1346,25703252004),(1347,3209940648153760006148),(1348,33853834064321745101848592),(1349,140754200363201),(1350,12618428695224028684373),(1351,9445602263833815392416),(1352,77380439803183069062865053),(1353,147891428212812),(1354,229264079560745),(1355,11806488200064876650521),(1356,1441187617906696224),(1357,195728974913577),(1358,1531274456948449348),(1359,1657394489444884528),(1360,1720507011534151745),(1361,1531277205727518740),(1362,195720653922340),(1365,1720444884832100446),(1366,229253879242788),(1367,9445872482560236691616),(1368,1531270608053674004),(1369,1720444884227727419),(1370,14093884494344268292155),(1371,217710886494298),(1372,38387564236841187176218628),(1373,14500744185531498930212),(1374,129661906276588252981370905),(1375,866660789736636187310775582740),(1376,14093884494345543311407),(1378,14093884494344469569567),(1380,881440511606244374413081559056),(1381,14093884496544901898271),(1382,10330604558978157584404),(1383,15237582615369187237914),(1384,11806208975237504245777),(1385,1441187618846269481),(1386,1441187618846138393),(1387,544997681681211424),(1388,7084094721988296515609),(1389,9335119974268373172288),(1390,1441221704109383721),(1391,10920675176161690656776),(1392,1531270608053706772),(1393,12987016787982040080461),(1394,119997472701503478547431428),(1395,111232096385982215399792681),(1396,2302073),(1397,3448953),(1399,1441205211434975257),(1400,693330445517260283031622664200),(1402,11806488200064876781609),(1403,279807999890746471420082126852),(1404,1441205211435089949),(1405,12987016787981905403921),(1406,10330469437794794242065),(1407,2924887),(1408,16711688379),(1409,139104127500332),(1410,4464494889400304607251),(1411,1333091880732401669),(1412,8458453136261180555422734139768855),(1413,1261112351416066056),(1414,4464643552720510517265),(1415,4686017995152686538784),(1416,207262304419888),(1417,66498742336053757865033852),(1418,11806353092075116109849),(1419,14020088513050473889869),(1420,12101392913613734617113),(1421,229256563998833),(1422,572025880273756245),(1423,911232072460877353597398229029),(1424,1441187618107891729),(1425,1441187617638129681),(1426,68727597793339),(1427,628911323390328132887504396313),(1428,11806425149668885504025),(1429,106115556016156),(1430,84627943648315082530856985),(1431,9187564039927376715936),(1432,1121528813937500375),(1433,195721458720809),(1434,14093884496544365551703),(1435,68727664386089),(1436,4612235519711716933680),(1437,572025879736991792),(1438,4612172457769041264672),(1439,9777152703221035737092),(1440,477429394827739140),(1441,195720250761257),(1442,10330361346456203501573),(1443,990910679573168328),(1445,140754200232129),(1446,38387305919409498479984711),(1447,386576056485756745253679241136164585996292),(1448,34155290679404314486874137),(1449,1445725306958127163),(1450,1148554809278390470),(1451,1153058408905760937),(1452,1121528813467664583),(1453,215510050996295),(1454,1121518367436087494),(1455,3023169),(1456,1441205211435089951),(1457,12101424440460393652249),(1458,9445872497405791477960),(1459,202864257794080),(1460,1148557009912266936),(1461,38387896287284599458553904),(1462,1139547610023633084),(1463,1148557009912447166),(1464,13245293717513747087382),(1465,1139547610493493463),(1466,140754468643004),(1467,486439342995816516),(1468,572017632325853257),(1469,12654997899457654718505),(1470,140754468438109),(1471,11806353092076257017881),(1473,1153060607526346940),(1474,1657386792661680173),(1476,633902377916202205592668209184),(1477,1153058409979502793),(1478,14093884494345342271579),(1479,1139531116745236628),(1481,210560839303216),(1482,4686026979260921790480),(1483,945824577578204346107044413456),(1484,11806488226453558517792),(1486,4353927041339829567556),(1487,12618104422856248696902),(1489,1441214009675620369),(1490,22971287808256118655918084),(1491,9445872500154570547400),(1492,1148550412170936464),(1493,572025880273928305),(1494,26296830112026610878308368),(1495,77682892871232035357130921),(1496,1441214007527940128),(1497,1612358493171015753),(1502,1603340846408245284),(1506,12987070831177568067609),(1507,13577375657532561563721),(1508,314474553264218049226805329945),(1509,38387564236874176417480720),(1510,208915598811243),(1511,1121513418694000809),(1512,38387305887873854989656080),(1513,1153058409979486409),(1515,140754200436905),(1517,32040113316027771239383056),(1518,37783285731458304661184582),(1519,1441205211434917905),(1521,1616842849465811012),(1522,14611532742964030554209),(1523,208915598630941),(1524,208915598680155),(1525,1148554810352271544),(1526,10330847735215691055112),(1527,27985281092),(1528,4612176960269894959108),(1529,106390084249006641368277017),(1530,120960776314949),(1532,1724931987959431193),(1533,1148554810351878313),(1534,1121523865060622432),(1536,1121517267924459668),(1537,229256563367977),(1538,207265861582918),(1539,215507366379559),(1540,207187575708991492),(1541,4564086920030553555682251527626793),(1542,1585320401456734217),(1543,1657386792527208457),(1545,76473450488727500792217756),(1546,196820500619311),(1547,118211795796121),(1548,119696643086575925438324768),(1550,69827377963121),(1551,1148557008100139198),(1553,12987079838376621506589),(1554,4612231013362102345748),(1555,1711437685778554909),(1556,4612235510914549817373),(1557,12953567401),(1558,1711436585864274005),(1560,117658147291287),(1561,84628386370172851560062996),(1563,196821105123366),(1564,17114267823),(1565,1148557009912398008),(1566,10404391531424638001170),(1567,17114292408),(1568,4612235504316674449433),(1569,1720444884831707183),(1571,828732158814068784),(1572,12953542840),(1574,136905372475561),(1575,115465033918153988346789950),(1576,477431043424034834),(1577,1783634368037601377),(1579,12986944727637813633041),(1581,572019281593294921),(1582,9372067508911399936200),(1583,139101174472748),(1584,14362804249),(1585,106115556581485),(1586,1121528813467279513),(1587,9445854494552153850025),(1588,1144036915731415198),(1589,1139547611097170093),(1590,12953542825),(1592,132507057733805),(1593,208915598680141),(1594,3173047162755119988752),(1595,84635064150056186893508616),(1596,10330320810210729549832),(1597,10330613552982870114321),(1598,14093884496544902397999),(1599,13909417055806397538366),(1600,12101501001654193168401),(1601,208915598860396),(1602,1148557009912176828),(1603,968391031631978653),(1604,1720507007574687806),(1605,1139531666635063469),(1607,131952670154801),(1608,7969957324525483360392),(1610,12819325054),(1612,69827377897520),(1613,572025880273887324),(1615,15237983500609625473137),(1616,12617998399),(1617,17047404663),(1618,16107151469),(1619,16711663785),(1621,195726492401749),(1622,229262403108972),(1623,1139547610023428253),(1625,4464643526331090575385),(1627,1441221704109482016),(1628,136905372795073),(1629,202867143778377),(1630,572025880273756189),(1631,1697925785170124873),(1632,1697925785505669193),(1634,563017031751745581),(1636,9445872506202488266909),(1638,13909691811115647238176),(1639,13208440778806276964415),(1640,3136153674607835127824),(1642,34156213048133198765490208),(1643,572025879736623145),(1644,66498742336053757327933473),(1645,208922041376893),(1646,139100973129885),(1649,66524816064560),(1650,544997681681383465),(1652,32039965719553882877837328),(1653,12953551035),(1654,1711436585461456925),(1655,1711436585461579853),(1657,12618104422856248672329),(1659,23892697156),(1660,990910679572783257),(1661,1328631713425252368),(1662,1139540462862295213),(1663,4169459615996702228553),(1664,1139547610023649464),(1665,13209192879945054273576),(1667,1585320401457225760),(1668,9371954918369281933499),(1669,139103322218700),(1670,114852564954773949977444368),(1671,7140274776597630169522229465055262),(1672,15053110669932885622814),(1673,9445872496856035664072),(1674,10330613566177009647624),(1675,11806425167262682292249),(1676,10330460425648139870216),(1677,139103053643933),(1679,9445881516151327760577),(1680,1153061708514386064),(1681,1261090910939324424),(1682,1157565307067269232),(1683,68727665008732),(1685,17114292374),(1686,12101482991104444407878),(1687,12654997906054925828137),(1688,68727597883505),(1689,4649007383177916170256),(1690,1148557009174143198),(1691,1139523418284466333),(1694,905319193217540233),(1695,140199075192976),(1696,1603422221811556420),(1698,1139528917520195737),(1699,175934678769696),(1700,968380035307602073),(1701,14429790361),(1702,12655421262561840513065),(1704,38386973832963681820303389),(1709,64077754444048156668272681),(1714,1441221706257014815),(1716,118789948762400101063368736),(1720,102263104741439),(1721,11806753946530302402589),(1723,25703735417),(1729,23019331702),(1730,4464643542276626882582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2295114,get4 s2295114 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2295114 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db652e8a0112d5 0x39c07680b31a79 0x2e123f0c3e710ce 0x13b465d47e38416) (w 0x13dc32e47ed8fc6 0xc2c381465d91de 0xcd422385ac8e07 0x89412448019286)) (q (w 0x896181897d0da6 0x1a420dac4c90369 0xdc0cc80190026 0x6667d819e8027) (w 0x1ee201bc85510d1 0x195c063424982b2 0xb3c09780e08caf 0x335c3e340e195ba))) (q (q (w 0x840d746918f3a 0x1a4634887ca8f73 0x2882402c2590ee9 0x2544596480d930a) (w 0x1602410c1590856 0x25bc3ba483384b2 0x219e00385f510ab 0x1a42097c12f02d9)) (q (w 0x195c434416d90ce 0x1c6232bc1590132 0xc5c31686ad0b76 0xbc41c783031a9a) (w 0x128c23a81da90cf 0xcd41b98449008e 0x20843c541db8502 0x1f0c1e7894903b6)))) (q (q (q (w 0x8432e87ad10ce 0x17d414c87bb0f7e 0x2a1a410c309000e 0x20dc3c28c431646) (w 0x1ab435b86af1112 0xc0c6a6831713f6 0xbc40108589071e 0x222451d89e88d6f)) (q (w 0x28743458ce890cf 0x2c8c56a8add0636 0x8434986ad0eaa 0x1a2417887d710ce) (w 0x1c35b87c3079e 0x19743d682490f16 0x5b434888210f7e 0x2a1c06442498612))) (q (q (w 0x20dc3118b230c6a 0xa0413a81da8193 0x17d414982990f76 0xf945ac802e83b7) (w 0x1c34882490cbb 0x5b63ce816d0176 0x168c3ad8711096d 0xbfc1a98b2e8493)) (q (w 0x270c191832b01be 0x37e1bb83e5098a 0x1f2a1a9c5f512dd 0x17ac42a416d82da) (w 0x1ade003816d0d23 0x16ca3ebc44b1239 0x342a410c44b051a 0x1b8a42ac5b106b2))))) (q (q (q (q (w 0x1f1c3e18bb30606 0x6543f385b08dc7 0x2474589814b1332 0xe3c5a8878b0896) (w 0x323c01080bb0b36 0x2a5a433c5eb0f8e 0x16ca439cb2d12b6 0x1a440c4470a06)) (q (w 0x1efc35b816d10ce 0x23346a0839a90cf 0x26459686511062 0x220e17887d70f16) (w 0x157c27d84d504d1 0xe6431f84b10636 0x1a3441888cd0d0e 0x193c3288655038a))) (q (q (w 0x41c04c8b2d051e 0x9a61788021058e 0x6543918aad0ce9 0x24c226ac0210406) (w 0x1fdc3d6878b04d2 0x1654291859b09aa 0x17ac44187bb0532 0x219c3df816d000e)) (q (w 0x12e43d642698d6e 0x215414187c7191e 0x29fc3e344d58bd6 0x1c26a87bb09f7) (w 0x2d6406f416d82da 0xf941c7816d0cba 0x336206fc00704d2 0x37c3ce416d8896)))) (q (q (q (w 0x9a61f2892c81bf 0x16fa26ac66d033d 0x21144448a4b0032 0x32643aa82150402) (w 0x143c27485891272 0x1f2c06f81a10033 0x3960a880e48abf 0x2f5a2afc55f0f8d)) (q (w 0x1c06f86558bea 0xe04112455f8abe 0x9861308774844b 0x1a4600386910abd) (w 0x2ecc32680bf16e1 0xe0417887c70dc6 0x9a43df87c30606 0x37c5ab800701be))) (q (q (w 0x2f5a05fc0070bd6 0x37c34880bf0bd6 0x257a05fc0070abe 0x1ea206fc1590132) (w 0x16243e389cd19ae 0x2cec10880188abf 0x2fc2af464d8a1e 0x13d42cf455f8f96)) (q (w 0x7743ec4691884e 0x26c01280ca8d6f 0x20dc07085c08dc7 0x3863a1874f1112) (w 0x10c235bc2990d6d 0x144c37844318ab6 0x10c23d4c5bf0b82 0x1832218c5910b26)))))) (q (q (q (q (q (w 0x2fc3e447d9812a 0x1bbe37787ac90ab 0x1eb2433cbab10a9 0x22663c5888383ba) (w 0x854169489f909a 0x222464448b182c6 0x1adc47787b69173 0x15d43ca874510a6)) (q (w 0x2fc4338811109a 0x275c03382188d6f 0xb34167846503ce 0x222441b89e90b7e) (w 0x16242ba87430e9e 0x1e5650e8415084e 0x1e5416681e70455 0x1d3c41b80070906))) (q (q (w 0x22242df874510a6 0x15d4115c5890e86 0x20442af81a10d6e 0x31a2afc0bf10ce) (w 0x2e5235bc1590132 0x157c3e5479595c2 0x170456687a88abf 0x156c3ca47a98862)) (q (w 0x44e1a281128f2b 0x8543dbc15d05a9 0xe0c20b84029023 0x10a4089839a8807) (w 0x2afc2de84031796 0x44e31c86f90f2a 0x1f62201ca310f85 0x2a7c4544795813a)))) (q (q (q (w 0x266c57084170fb3 0x20c420187950702 0x15cc3a586c10e8a 0x1dd414e829b11ea) (w 0x1d3c41b87b70526 0x100e42a8c8f0ae6 0x2b84085800d0079 0x1efa006c381118a)) (q (w 0x3404787e10a2e 0xa0c494827301de 0x1c16a820b0f5a 0x1d3c33088370526) (w 0x18c44f387451062 0x145e14e829b0c6a 0x14bc29a833d06d5 0x1884363850f1356))) (q (q (w 0x1e5416485168f2b 0xa7414d80070906 0x1d2c3608743108a 0x1d3c41b881113ce) (w 0x9544b687c313ce 0x100c3dd82930eea 0x100e42a82990abe 0x15cc3a1819f102d)) (q (w 0x274c29b45178cda 0x112c3c582850f22 0x1b04647878b05aa 0x15cc3a7874b106e) (w 0xa6c2af80070906 0x1eec2018855053a 0x33743b847918532 0x100c2af8293145e))))) (q (q (q (q (w 0x15ca201cd710f22 0x1dc605f8781107a 0x8040a785170c25 0x20dc16682cf042a) (w 0x2fc3c085730e9e 0x15cc3e445178ee2 0x20dc64782cc8ee3 0x2fc3e485730e9e)) (q (w 0xb3410586ee8f03 0x1f242b9874f106e 0x100c28b8781017e 0x1bbe1ab82fc8a2f) (w 0x3522183c30716b1 0x15b44da478184a2 0x18b62b6862c8f23 0x35423cac28d1a6d))) (q (q (w 0x6840b747e18532 0xfb61e483ec82df 0x302a40bc569102d 0x159c659483d8342) (w 0x23862088bdc90cf 0x10c2009c2f30025 0x15ac43644318b12 0x198e2b2866290db)) (q (w 0x4a25cc2070971 0x19c0974013812e 0x4be2e082cf059a 0x148c3dd85951911) (w 0x215435c87431112 0x145e29185170806 0x21564448ab30f75 0x1b04473c50f0fc5)))) (q (q (q (w 0x226447fc5730e96 0x247605f85170f92 0x24b614282830f11 0x8043dd8595025d) (w 0x2fc3e48d77059a 0x1c24185230806 0x1dc2097c91d0a2e 0x4bc34b887f017e)) (q (w 0x105c2148814825f 0x4be2b4812e8807 0x157a28bcd3d0649 0x20322afc5230ad2) (w 0x8540894771832a 0x2224003848310fe 0x20dc5cc86610e86 0x20c404c874f02b2))) (q (q (w 0x158c09785750e8a 0x100c50c4113853a 0x1ea2406c099015a 0x1c241855f0b36) (w 0x22243a288310c46 0x1d3c41b88b10e86 0x1ea609785630aea 0x564594879b05a9)) (q (w 0x24762b480be8f37 0x64c3a749498f92 0x15bc2b1857504c6 0x2ec16382931292) (w 0x64e097809902b2 0x64c4a4885f0f39 0x3da0c9c12f02b2 0x3408940f7882e))))))) (q (q (q (q (q (q (w 0x16ac318827301de 0x23ac10a820b0c6a 0x20c433080990abe 0x1d3c41b8b990e8a) (w 0x25240ac85630aea 0x3614e8293025e 0x44e098808918e9 0x2034201899118e9)) (q (w 0x189c4df80248263 0x2b841cc86090012 0x156c2c885930a4e 0x4c456685c10b86) (w 0x31c00688b105a6 0x20c44668b99019a 0x1d1444488370c46 0x158c2ba87430e9e))) (q (q (w 0x2640c981a11292 0x3282006c12f02b2 0x157c006878b050a 0x54455c87e28263) (w 0x220c458820b05a6 0x1ea4049809b0f16 0x1d2c41b86c10262 0x25242b185750e9e)) (q (w 0x35c4006c12f001a 0x16543b68948825f 0x36097800d0f76 0x21a2097c4f50961) (w 0x15a400c41319052 0x6c418985368033 0x233433b86c1096a 0x65434a86970d32)))) (q (q (q (w 0x4ec05c419389da 0x32044c78bde842b 0x2de4470851517a2 0x108443643998606) (w 0xc0c5bc83990a2a 0x25243e043998536 0x323c62387c68807 0x1f1a1a9c25906a6)) (q (w 0xd4c0d08c650032 0x1f2c2f5885086a7 0xb1c2b4802906a6 0xd4e3ba84030b6e) (w 0x18b2201c4ff1041 0xc0c36f8845199e 0xb44b687028a4f 0x954362455f87ce))) (q (q (w 0x1b1610787b68c4f 0x36e06d80cf0485 0x1bbc17e835503b1 0xd4e1a987c883b3) (w 0x8ba381c00d0f8d 0x24743e0422f89ee 0xd453a80ca8f53 0xbcc3b088370c46)) (q (w 0x842c48249143a 0x2f444f447b782b2 0x222425f8515144a 0x32a406c569108a) (w 0x20343278b45150e 0x83c3db8419085a 0x840ac899903fa 0x2fd412444198606))))) (q (q (q (q (w 0xe1c1d947b78b12 0xcec53143b387ee 0x10ba406c2ef09ea 0x21141d984bf0a2a) (w 0x1202410c5690dbe 0x12b425183f502ea 0xc64345835f085e 0x203441086ad0eaa)) (q (w 0x10643c584450f6e 0xe3c2db87c30606 0x2f4220cc0210906 0x188c5f647b789ea) (w 0x28741758761074e 0x3002124c5890492 0x924406c40d014a 0x20a605d810702b2))) (q (q (w 0xe844f482eb1509 0x20a43c5844503b6 0xf045ae80a708aa 0x1f1c01085f50832) (w 0x2cdc1ed87bf0f5a 0xc242b4864d0b12 0x10841078bd083b7 0x26645e4889b0a2a)) (q (w 0x59c22e8b7911c2 0x15a43e183030f8a 0x29b220cc0210b12 0x10643df48298792) (w 0xc242db81db1052 0x20dc534879083b7 0x10663aa8761108a 0x2dec30680ab076d)))) (q (q (q (w 0x12bc27a86bd1682 0x10642d0868b17ce 0x21b6181819702b2 0x1ac40a5877d0631) (w 0x1066181875b0832 0x13d418b88210d59 0x10642d085a3095e 0xc0c436878b088a)) (q (w 0xf6c3e387c30bea 0x19342c4838f0906 0x2f2220cc0210ad2 0x1f0c3e2845d0732) (w 0x1ea40ed85690832 0x30c01a439986a6 0x30e0ac88370c46 0x30c3b0880d0b45))) (q (q (w 0x30e2c480bb020e 0x1e2c22281d90741 0x1eb43e382210186 0xf0441480a7016e) (w 0x16dc01083990792 0x15a43268589166e 0x1ea40ed81970612 0x30a2061c7bf06a6)) (q (w 0x1e720edc58908ba 0x2bba1ccc7c70caa 0x1a4c37f8bd10aa2 0xc745e485150842) (w 0x59c12b88e11136 0x1e74181845d16f2 0x641cc87c30f8a 0x30c2c483530ad2)))))) (q (q (q (q (q (w 0x1e742638b30863b 0x6418488290f8e 0xc743df43998b6e 0x30e06187a90732) (w 0xc7624987050631 0x1f2a1ccc2031331 0x31841a940c38186 0x328c05f441984ae)) (q (w 0x1b1c1b745f58f82 0x1bbc1d4436f8c42 0xe660ca83988753 0x26f2061c0c30f91) (w 0x185232ac4150706 0x1b1e4b888950126 0x28742738347085d 0x2fc3e043479272))) (q (q (w 0x1f5c0ac878a8e0b 0x1f1401085eb0732 0xf6c5d3477d8f3a 0x1c14410c5eb101b) (w 0xe62382c5b71946 0x1c143d280210f26 0xe62382c29319ba 0x59c414c79d0042)) (q (w 0x1df2382c70510db 0x1c143df477d90da 0x9cc618824c8e0b 0x1c1405d85ab10db) (w 0x20343d247058526 0x1eb42d587f2901b 0x1df63e0877d001a 0xf2462e85eb174d)))) (q (q (q (w 0x1c143be85b70fe7 0x1f1a382c7270f7e 0x1f0412b800d0f9e 0x1f3e12b8d008e4f) (w 0x1eea1f6c25707d9 0x30c1a982990e0a 0x17d62db85f48e0b 0x1f7a458c8290b55)) (q (w 0x1f0c3e2845d02ce 0x1efc470c7c70f3a 0x2dd24a4c5f51042 0x17a43fd87931162) (w 0x1efc2fa88211292 0xd3403d837e8ff7 0x23c25384a30756 0x194c2e080cd08aa))) (q (q (w 0xb4c34986971112 0xd3622183db0bd6 0x128c1d5837305f9 0x17040668455011e) (w 0x1a4c34b88890ca6 0xdfe22183db0bd6 0x129c22a8b930b81 0x1654108834d0296)) (q (w 0x1f1c22183db0bd6 0x16dc65180210bea 0xb3a1a6c8e10f3a 0x1e2a1bfc59506fe) (w 0x20dc57a83ab8fee 0x129c22a85c10ede 0x110c1bf814b02b2 0x2fc2ca87c107b6))))) (q (q (q (q (w 0x17a429185b71946 0xeaa1bfc021069a 0x1f143f085eb9052 0xdfc2918a6b0f86) (w 0x120c406437f869a 0x2fe454045f58bd2 0x1e842fa87a50edf 0x2fc1a6837f0f46)) (q (w 0x1eec3df85b71946 0x1c1406183530ff6 0x1fbc00687f4869b 0x30c2678b7286ff) (w 0x24f45e545f5869a 0x12bc360846108b2 0x264c3ef8cd505de 0x59c1b287590d32))) (q (q (w 0x3410887fd16fe 0x1fcc1bf87c70042 0x1c1406185f50b6e 0x1f021bfc353069a) (w 0xf3c2b480bf174e 0x30c1bf85e9069a 0x17d63be87be879f 0x1eec3e088730bd5)) (q (w 0x1efc3e281670bea 0xdfc29180c306a6 0x16dc1e78c5d079e 0x30a1a6c79d069a) (w 0xd321bfc34d0e4e 0x7418c43cf8832 0xf3c3e783ec8bd7 0x30c2db834d06fe)))) (q (q (q (w 0xd3614c876e8187 0x9aa1aac3550b69 0x165407884610aba 0xdfe04480c681e3) (w 0x1eb2061c0c30f91 0x1a52140c78b0502 0xfb616683cf9636 0x32620e0c1c115c9)) (q (w 0x30c1348523191e 0x9a432e455d8f96 0xd4c05d855d0f8e 0x2d7c3cd455d8186) (w 0xa142d5878b0fc6 0x1e7427d87bb0506 0x143c134852306a6 0x1f1a2fac0c30aba))) (q (q (w 0x17d606185f513aa 0x323c3c588a30c99 0x193629187c50f96 0x1e746478195119d) (w 0x193408382810f96 0x1e72326c5230b6e 0x148c32687bb09f6 0x6440144fb8bea)) (q (w 0x132c47c81a1001a 0x2fa00cc0c309f6 0x1f043e287cb0b72 0xa0205fc5f506a6) (w 0xd4c1a687bb03b6 0x68c27a8bbc83b7 0xc1424884c306da 0x18f435485bb0d9a)))))))) (q (q (q (q (q (q (q (w 0x2bbc591803510c6 0x211441b87110e0e 0x1d543b0875b0ebe 0x1eec1408c27084a) (w 0xc3414c829d0536 0x8bc0ed81670186 0x12462b483530b12 0x310c4c480a718f5)) (q (w 0x22244298653077e 0x1a5434b845508c2 0x124442e8bc90d26 0x1f0c06183df0ad2) (w 0xd4c2c4822f03b6 0x643ce85f50f8a 0x2fa00cc7cb017e 0x30c00c84cb11f2))) (q (q (w 0x2fe2fa87c48033 0x239a0edc5e917a5 0x16ac3e38d1716be 0x2d4c42e449186a6) (w 0x12443dd82990f8e 0x1f040ed80bf06a6 0x660618019123a 0x1eb43dd81dd0b51)) (q (w 0x1f14117834d08ba 0x15742c483530f86 0x2d7205fc7cb0f3a 0x29c124434d9a12) (w 0x130c0d181a7049a 0x211441b8aef0ad2 0x309c21287550ec2 0x1eec1a683010f8a)))) (q (q (q (w 0x1f1440c82930532 0xf4c00c83530b6e 0x2fc3c587a90186 0x1e741a9855d0f26) (w 0xa644c387ba8493 0x30c64380190526 0x1eec0cb81c0869b 0x310c0ee8681096e)) (q (w 0x1a2c3d686bd0662 0x10842c48353045e 0xe841758a1d0822 0x23344298a1d081a) (w 0x1a4c34a868d1112 0xd4c1a687c510ba 0x9243ce80c307a6 0x1f2c05f855d0f52))) (q (q (w 0x70617d8334817f 0x2db43d4422f8742 0x2e2a124c0bf0032 0x21b43dd42fb8bd2) (w 0xd4c05d82930532 0x22244a087c2869b 0xd4c1088b7f0d26 0x2502248c7c50f8e)) (q (w 0x1e943d187a717f2 0xd4c00c834d0922 0x30c05f87a903b6 0x2e3c404434d8492) (w 0x7742824491814a 0x12442288c870b6a 0x2dfc45c869288a3 0x1eec2ca87c70422))))) (q (q (q (q (w 0x2ec45287c508a2 0xbec3d483df0032 0x92406180bf069a 0x1ecc537449186a6) (w 0x2ec45284510f76 0x1e9c0b380c306a6 0x641a984910f4a 0x2fc17d83df0492)) (q (w 0x663d4834d0186 0x30c00c88cb0832 0x2fe089810e8033 0x1f22061c2eb0969) (w 0x162466240198032 0x214c47787ca8493 0x158c1a6c5730e8a 0x6220cc01906a7))) (q (q (w 0xa643dd87cb113e 0x1dea20cc7c10832 0x16dc1638029000e 0x12da014c0190ac6) (w 0x15cc3a288cd032a 0x2952228c0190ac6 0x1f0a248c7ad0b56 0x13ee149896d0a4e)) (q (w 0x16ac24888811a15 0x1e7422884918f5a 0x1d0c3df82f109f6 0x17bc00c85630ae6) (w 0x250a27dc0290e06 0x17bc1428cc904ea 0x6c2293c7c70f16 0x65410182f70046)))) (q (q (q (w 0x18ac362867d08a2 0x15cc3a78837006a 0x124201ac0190ac6 0x157c3ce80350bde) (w 0xc34149800d0f8e 0x11462f7890e806b 0x3427d80350a4d 0xa414984190eea)) (q (w 0xd63e082990f76 0x158c00680e10455 0x3862b985890032 0x158c3e585890261) (w 0x3843e541318032 0x158c01a80290906 0x296a070c1310032 0x152a098c9bf0396))) (q (q (w 0x296c26d81a3148a 0x153a0d1c1f7137e 0x11542e18507134a 0x52c48684ab086e) (w 0x17bc16682cf03ee 0x68a115c37707ce 0x68e0d0856f09a2 0xbc44be81091175)) (q (w 0x1efc0d18b108833 0x1d1446688450ac6 0x8ac00c85ef0e86 0x1d0c444800d0e92) (w 0x16fa0d1c74f106e 0x39c0f3808f14e2 0x4c41e880b50432 0x5740a784190f86)))))) (q (q (q (q (q (w 0x9542b1800d0296 0xb3c17880190f3a 0x20dc3a188891622 0x1d1446688310e9e) (w 0x57431387be82bb 0xb320aec1a30f3a 0x202c3df87ad0262 0x5743c5844b08a2)) (q (w 0x1d14466874f106e 0x342c2d9415d8bde 0x1c0a0d1c92d1102 0xd4014857302ba) (w 0x1dd407080190ac6 0xd620a8a9c8053 0x17bc3c584030f59 0x57601487c081c3))) (q (q (w 0x68a070c0e10f8d 0x1e220d1c5ef09fe 0x68e2f781a30fae 0xd601a8bf10961) (w 0x1c0a115c02b00fd 0x642b180071262 0x20dc0a142838506 0x158c2ba874f02b2)) (q (w 0x50e141879d0032 0x17bc0a187d70f15 0x158c003800d0f8e 0x48c3cf41438032) (w 0x48e0ac8a9705aa 0x1ebc2258cd91531 0x1e22141c59b0f1a 0xa6457a82cf02da)))) (q (q (q (w 0x2c4a0b6c59b0506 0x1e7c2258299128e 0x2ec091816d0f0e 0x2a5c3dd41238b36) (w 0x158c2ba874f106e 0x714070816d8032 0x341c781430246 0x15d43a78837000e)) (q (w 0x1702070c0190ac6 0x48e2b184310de2 0xa7414d80630431 0x26416782d5019a) (w 0x188c41b800d02b2 0x642b185750e9e 0x7340e4899c8287 0x28620e6c0990216))) (q (q (w 0x18d4089865b01ee 0xa6c03181cd0112 0xb3c16a80cd053a 0x56404c86b70286) (w 0x1d3c3308623106e 0x158c2ba87451062 0x99407081a10032 0x34149852681c3)) (q (w 0x38400c8563000e 0x23c27e87b481ef 0x120c3c581231992 0x68c0fd85ef0b36) (w 0x19c0a581510e06 0x38407b82cd059e 0x20dc3a18889000e 0x15d43a288310e9e))))) (q (q (q (q (w 0x5b4070c0190ac6 0x79c668812281ef 0xb3416785bf00ce 0x1eec14c859515aa) (w 0x120c2cd80e101ee 0x20dc3a18889000e 0x15d43a288310e9e 0x3432070c0190ac6)) (q (w 0x1c24184310caa 0x18c418829b053a 0x20dc16a8623019a 0x15d43a288530e9e) (w 0x644fa84270ac6 0x20dc0d482d4800f 0x15d43a288530e9e 0x27d421384150ac6))) (q (q (w 0x58c5e840f78032 0x109c44c84e701ee 0x1d1442989f5082a 0xa7400c85630aea) (w 0x44e07087ca81ef 0x64089884d01ee 0x109c0d4889881ef 0x1d1442989f5082a)) (q (w 0xb3c0a88159059a 0x15d43a7883701ee 0x3843e580190ac6 0x48e345882e81ef) (w 0x1d1442980930136 0x109c20a85630aea 0x6407087db13ea 0x34320a1c0f70532)))) (q (q (q (w 0x214c0a1800702c6 0xa742b185750e8a 0x109c20a884d0536 0xa643ed801913ea) (w 0x862003c0e101ee 0x10340f3816f11de 0x2ec2c489f50b7e 0x1d14429800d071e)) (q (w 0x19c07b87431112 0xb3c0a8814b059a 0x15d43a78837000e 0x1e08980190ac6) (w 0x33ba006c58d0a65 0xd0c3084067884e 0x168c2d389ff0b16 0x2482070c853001a))) (q (q (w 0x256c59140f78bbe 0x13d42d3411395fa 0x3434588a9084e 0x239438080728287) (w 0x195c2ad886a82db 0x141a48b4e8347 0x1984066811500c6 0x169c4e086dd0c46)) (q (w 0x6a6215809910d2 0x18c0028345169d 0x1b5c06681150736 0x1d843ad86230cc2) (w 0x6a621580990352 0x20c442989c110d1 0x2640d482d50d2a 0x159c6c241a98856))))))) (q (q (q (q (q (q (w 0x1c1c6998072839b 0x7bc29742838ebe 0x159c6c18b9e8537 0x8ae4a2822a8807) (w 0x44e08986551151 0x2c8220cc6df0c59 0x2f3403388a90a8e 0x1d1441b8853001a)) (q (w 0x11dc5d444318e9e 0x11462f185cf0b9a 0x1a54380885b15dd 0x253c152868f01c2) (w 0xa9620e8167000e 0x23ac34a88531859 0x1892248c16715de 0x4e41418073185a))) (q (q (w 0x12440f282a5009a 0x2ce2039c167000e 0x322141c4df0a12 0xa0c089809b0182) (w 0xa5416482970ec2 0x8ac26383f08183 0x208c37980430e12 0x11dc4908451128a)) (q (w 0x178c2e6851d0b9e 0x131c3cb40c986e6 0x11444a280c90de6 0xcd42f185cf08ee) (w 0x154a064c5e3147a 0x29da089c945098e 0xc2141c12d026a 0x7dc26d849b0192)))) (q (q (q (w 0x20dc42982d50b42 0x1efc31686e90dc2 0x11240218b2f095a 0x2ec620878b030a) (w 0xe042e78455071e 0x11441be80f70f86 0x1f242ef8a3d066a 0x7dc00a849a8063)) (q (w 0x188c25682d50196 0x6142248043106e 0x68c49a878b0dd2 0x106434942a588aa) (w 0x79401782d50f7e 0x4d4480894f04ae 0x163c3dd82a5014e 0x115400380bb0062))) (q (q (w 0x11441be80590b9e 0x15b41858a3d066a 0x1f2407b87c30bbe 0xbac58c402f8526) (w 0x2ec064835d0f3a 0x1e2c021844906fa 0xc0c2288a3d066a 0x1f242ef80f70f86)) (q (w 0xc426d89be8063 0x1b8437288cd0d0e 0x112459787bf0c5a 0xbc0a581590f16) (w 0x115451e838f066a 0x3dc3e185df0b9e 0x323a017c2930f92 0xf3c16a4031994e))))) (q (q (q (q (w 0x147a018c7c70062 0x1f1c10582811252 0xa4c01887c88193 0x6a40644031805e) (w 0x3263e381e50416 0x1b7c49a80a71a55 0x1eec06482d50d26 0x173401885550b1e)) (q (w 0x1f0c2ef85cf08aa 0xbc14987c901ee 0x14bc27780c08063 0x1d743608ca70f3a) (w 0x22a2060c2c90526 0x3040068bcd00ce 0x58c0a88007129e 0x177c28f85cc8183))) (q (q (w 0x1f0c06081e183c2 0x177c2e6850701ee 0xbc3e382930f92 0x7844a740c18062) (w 0x5440b180c10b1e 0xa4c003802f0062 0x7940a1402f8f92 0x240441e403180b2)) (q (w 0xdc4115879d04c6 0x52c3c584490086 0x214c01888eb10ce 0x4d418187450f7e) (w 0x73419a8575014e 0x1f0c22a85670806 0x24842e7805106fa 0x2ec2f18451147a)))) (q (q (q (w 0xbc2b78293058e 0x10e218896a8063 0x1e2c02182970d11 0x79410587ad0352) (w 0x1d0a021c7c70592 0x25ac4e6855510fa 0x19c35d80e503d6 0x214c16a800d179a)) (q (w 0x25ac3a78745106e 0x11cc2e985070086 0x1f1c01782930f86 0x4e40e640438062) (w 0x16744e640c1826a 0x73405e8a190536 0x10c42a3846911d6 0x19c35d86f70182))) (q (q (w 0x214c360800d179a 0x279c3a2874b1062 0xc43e380430ace 0xbe0178483000e) (w 0xc6181856d1a99 0x30e2021c12d124d 0x1cc3e240f784ae 0x15940694073805e)) (q (w 0x34e01787c500e6 0x173c3a684551579 0x34e06987c88353 0x1e7406581a70981) (w 0x136c4a78113026a 0x2bbc61685a703ca 0x211420e8167000e 0x1c2c31188370dfe)))))) (q (q (q (q (q (w 0x1f145f9870110a6 0x141c2e78455005e 0xa4c2ee85cd00b2 0x163c44d413586ea) (w 0x11e423d8335026a 0x17742e78d2108aa 0x1f1420e81670526 0x345c4414135805e)) (q (w 0x1c2c04c88370f16 0x5b60b38bf302da 0x214c070800d1389 0x174c06482d50d2a) (w 0x1c0b684550272 0x1f1420e81670526 0x1f0c06981350f8e 0x260a064c7bb005e))) (q (q (w 0x263463a862b0dc6 0x2bbc5d189911832 0x20dc31186d70e0e 0x168c3b0875b0ebe) (w 0x163c14a829712aa 0x34c09a87c70192 0x1f1420e81670f86 0x10c4a740c9805e)) (q (w 0x15b436f8a8c826b 0x173c22a8bf30dfe 0xa4c03987c90bba 0x1ce01787c50192) (w 0x1f2430281a913cd 0x5b63e2859b058e 0xa0410584f11679 0x29c61881a304e6)))) (q (q (q (w 0x68e05d8257048e 0x68c64784e91679 0x5b43e3841d02ce 0xeb414987bb00e6) (w 0x1ce01787c50192 0x17743e389050c1d 0x1d7c2e7870701a6 0x168c049809b08aa)) (q (w 0xa5414b89331136 0x59c20e80730b1e 0x32401782930f8a 0x1f0a017c0070f9a) (w 0xcd2039cd251242 0x188c09a40c994b2 0x15d4475874f03ca 0x59c69080590aca))) (q (q (w 0x1f2c3e487c50bae 0x322069c007005e 0x1e2c2eb828504ea 0xa4c06980990f96) (w 0x185c3c540c9805e 0xcd4642828501a7 0x1f143df84790f3a 0x2e2c2e78bd70f96)) (q (w 0x1f0c3dd80c90bba 0x1cc3e3802f0526 0xcd2039c293005e 0x20fc68b40c9990a) (w 0x32414285ab0f16 0x17542e7845508f2 0xbc3e589230f8a 0x345c2ff40c98526))))) (q (q (q (q (w 0x1f244b5874f106e 0x1eec49187c50192 0xbc14987cb0f86 0xbc3e5407380e6) (w 0x1e64224880e805f 0x2fe05f86b68193 0x4d6065809b10c9 0x34a0b6c383072d)) (q (w 0x16b43df879d08a6 0x1442eb82fb0226 0x1eb2069c37509fa 0xdb4206880b0262) (w 0x223c249848f0f16 0x1d143a688cd0e0e 0x1f242b2857511d6 0xcd4366833701a6))) (q (q (w 0x16422a84790c7a 0x1f1c2eb8d210b9e 0x1f140b38297052a 0x21ba069c2931246) (w 0xd943f68cff0fce 0x2df2089c2571116 0x1c1c3f1848f0fce 0x2bbc34c869b0d82)) (q (w 0x148c0b38113191e 0x19845d180be8227 0x223c38588370c46 0x44c3c58099083e) (w 0x2dbc2e7850708aa 0x34c0b382950baa 0xbc49180730f8a 0x4d455140bf8526)))) (q (q (q (w 0x123c4c8846b18ea 0x186425841139392 0x299c2358a5f09ba 0x18f437e8113081e) (w 0x20c446687071746 0x1d143a688370c46 0x1f2456b896b0e9e 0x1f140b380d3017e)) (q (w 0xa5c14a82931246 0x1ce003802f00e6 0x1f0a05fc5d91231 0x58c586407380e6) (w 0x2e605c824c81a7 0x1efc3ce80310c59 0x17541c789d517ae 0x3de07b851e8063))) (q (q (w 0x324400a87510965 0x1dc40ca87bf07ca 0x23ec1a880f70f3a 0x1f9c26d820b0a0a) (w 0x112c65785ad051a 0x3de3e385d516de 0x264449856d14ed 0x3dc3c581590227)) (q (w 0x11541c083ad0062 0xbc14985d50b9e 0x132c1f7403180e6 0x3de12b8c3b16d2) (w 0x4d627e84530b59 0x24d42d68a950dc1 0x4d419a856d087e 0x68e2ea87c70fee))))))))) (q (q (q (q (q (q (q (q (w 0x1a4c36f856d1269 0x224c0d1821105aa 0xa4c2ea85cf08aa 0x3dc3ce87c502ce) (w 0x2ec1c783ad0062 0x2bba0d1c073005e 0x1e2a0d4cc8f107e 0x1f140b381a30226)) (q (w 0x17542e784550062 0x1cc01783810526 0x1d2c36087e28063 0xcd427e87c713ce) (w 0x176405f85ad0fce 0x28f43e4844b0a0e 0x2002089c5d90b9a 0x2b5c43241a38bb2))) (q (q (w 0x33446283110012 0x219c311883103ca 0x34c3a787450806 0x264141815913ce) (w 0x1f1a0e6c5670702 0x44c3c581cd0346 0x176451e85cf08aa 0xbc01887c90526)) (q (w 0x136c26c411380e6 0x165c2d885ad0fce 0x253c31a840d1ad2 0x11542838551091e) (w 0x30414985cf0b9a 0x1d34383874303ca 0x14aa0d1c7c913ce 0x103c2cb823304ce)))) (q (q (q (w 0xe0424784931ad2 0x7360f280c10ace 0x2aec25885611491 0xcd421f85b509b6) (w 0x2f6c2cb88cd0f2a 0x1eb43f381cd08ae 0x345c484894f0c6a 0x68c2eb87c701a6)) (q (w 0x20c43838a730f16 0x1d143a681e5106e 0x30447587430e9e 0x44c3e2816713ce) (w 0xbc01887c90ace 0xbe00380730702 0x202a018c7350fc5 0x1b9c69540738bae))) (q (q (w 0x34e41289be8183 0xbc3e641138aee 0x342a3402f800e 0x155434e41a380ce) (w 0xbc0b38857059e 0x7865758696839b 0xd7c50c840d0951 0xedc18c8455017a)) (q (w 0xe042b683030c5a 0x300c34a40bd8296 0x91e2628bea8457 0x5440b18c150285) (w 0x20dc42982cf059a 0x1d0c3a78745108a 0xbc3e485650aea 0xc64176836e8287))))) (q (q (q (q (w 0x342344163862e 0x1abc36f88530c5a 0x1f0c18181630d5a 0x7f431e86fd141a) (w 0xb3c1668b2302a2 0x148c241802f000e 0x58e4ea87bf0042 0x11a41c980e10df1)) (q (w 0x2f418b80ad12e2 0x1ac431683b7001a 0x1b7c41888530ca6 0x15b434986950d2e) (w 0x120c00381630606 0x27543df80210bbe 0x2f63ce87c30702 0x3861838b550f85))) (q (q (w 0xc1c5aa8bd70179 0x142a05ec1430bbe 0x9a43ad87bf0e22 0xb340a88c8f0346) (w 0x5463e3802f059e 0x58e134850b0f7d 0x6bc363819d01c9 0x2bf41b540e58042)) (q (w 0x169c25885370726 0x1e7464780e509d2 0x1aec36186c902c6 0x1b040068067179a) (w 0x233442986530cee 0x54434a86970d32 0x25f2033c7c70906 0x2f403340e59062)))) (q (q (q (w 0x7343e240678286 0x173c2ee8ca4817b 0xaf42d38bf308aa 0x1a6c3dd88530e0e) (w 0x215c167858f0d2a 0xbc3e28167083a 0x19c05ec0bd0f92 0xae015832680cf)) (q (w 0xb3a033c0670f95 0x208c254414383c2 0x11bc69a851d0a76 0x112c2d68135066a) (w 0x58e1348caa82a3 0x58c0d1c7370f39 0x16b426d8695119a 0x1f9c0a887c70896))) (q (q (w 0x82c01782cd017e 0x2fc3f381510f8e 0x58c67187c882c7 0x1f9c0a887c70416) (w 0x1e2c033802f017e 0x50e0a187c8817f 0x1a544668a9b0b59 0x1e7401782030596)) (q (w 0xeac68d87c717ae 0xbc3e381350286 0x1f140b3878b00ce 0x25ac3e44135817e) (w 0x1efc3b281a282a3 0x6f40f841638e4a 0x58c07b81a2839b 0x19c05d85b10fce)))))) (q (q (q (q (q (w 0x1b0434a88cd0f16 0x1a5c43f81510d32 0x4d40178167059e 0x20741c780bf0f8a) (w 0x50a05fc78b00ce 0x17542ec87c502ce 0x2fe033802f017e 0xb3a09ac41b1221)) (q (w 0xbc1674037806e 0x78405f814382b2 0xdec4b441638f92 0xdc42c86948347) (w 0x58a01bc42b059e 0x26e43e140e181c2 0x7860b185df04ae 0x1fc43d18b51100d))) (q (q (w 0x58c05f830916aa 0x1f2c4ef892283e3 0x5640178473006e 0xf942c080bf0132) (w 0x3840f081f10bbe 0x6da070c7c302c6 0x39432841b78132 0x39604c879d165a)) (q (w 0x2f5c4ea81e18f7e 0x3840b185df017e 0x26429287c683e3 0x58c05f82690f7e) (w 0x14c2134c1f101c2 0x324426d835f15ee 0x2ac00a83e50b5a 0x1efc20682eb015a)))) (q (q (q (w 0x1adc0668afd112a 0x28644628ae10c7e 0x1a6441886530d82 0xb2c34986950d2e) (w 0x3943e3879d0422 0x9a403380c10f76 0x3841d6838103e2 0x2640ac802f0176)) (q (w 0x19e0b185df017e 0x1efa060c8a1059d 0x2cb43ce40e1931a 0x3965c587bf0ca2) (w 0x20c41cd82f10f7d 0x107c5c5809901ca 0x2fc2ee8bd70f8a 0x1f12072c06702c6))) (q (q (w 0x3843e341f180ce 0xbc167869b0e0e 0x1a6a070c41f02b2 0x2640ac814313e2) (w 0x7c407083d3083e 0x3860b180bf01ca 0x17745eb81e10f85 0x3960b180e1017e)) (q (w 0xdec19a8a0b1465 0x13fc2d68553069e 0x50e0fb82030f5a 0xe040a18a790595) (w 0xbc3e1879d0f96 0x2fc2ee8bd702b2 0x131403380e1017a 0x2f60f8816301ca))))) (q (q (q (q (w 0x1a4c1d885070e31 0x115416580df0b96 0x1f0c0d48c8f0ada 0x1f2c07b87c50baa) (w 0x58c0178099006e 0x2f405d838f01c2 0xbe05f815900ce 0xde0d7819d150d)) (q (w 0x1f32033c4e9138d 0x2322003c007005e 0x16345f2402f8bae 0x1c3e040bd8d7a) (w 0xd9450f8b88817f 0x95c5d788ae81bf 0x2fc05d8257114e 0x3863ce80bf8f92))) (q (q (w 0x12c2072c72f0a35 0x19943c840f78682 0x4b468c41438aca 0x6a62c7883882c7) (w 0x6540d7c4f71339 0x7c627b84b283c3 0x1b145f387b71055 0x214c3a788370b12)) (q (w 0x95e2b185730e8a 0x214c43f89d90ae9 0x253a134c6950d2e 0x2f1424a813900d6) (w 0x1d34429870713b6 0x2bbc0f285790e8a 0x59c212826913ea 0xa0e21289f284eb)))) (q (q (q (w 0x1412146c7110e6d 0xf8c5b442958666 0xa960b082d48537 0xb262d384210d79) (w 0xee2176c4f70975 0x59c06f42fb88ba 0xc1e35286ca81bf 0xc9e2c584e30b3d)) (q (w 0xd3e10981ff1151 0x6b21a8c4c711ed 0x32a0d6c79113ba 0x6ea1b8c01d02ca) (w 0x6ee2b586df1112 0x13e40e983450969 0xd165f7874483a7 0x82c2bc89e50a6d))) (q (q (w 0xe4e2b387c286eb 0x4ba1d5c28918d5 0xe241c38b4118a2 0xee650782e6870f) (w 0xf3e05982b11469 0xbfa1f8c4c50b0d 0x6fc32042ff86ae 0x96461f43578b2a)) (q (w 0x4b40f580608833 0x20dc16681ab0362 0x17742be40618cfa 0x17842e7412d898a) (w 0x11264258d3e8863 0xa84078444b84aa 0x9d41348af881e3 0x30e26d80c284d3))))))) (q (q (q (q (q (q (w 0x2ba014c0070051 0x13dc2584275804e 0xa0e2c782828543 0xba417182b111a5) (w 0x1634208859e88a3 0x11a62eb85ac88af 0x148223dc3cb0749 0x12461bd80530992)) (q (w 0xca224dc4c51971 0x94c54843298616 0x3ae1ea80ea8977 0x9121eac4251409) (w 0xa1c25d44df941e 0x10c61598430850f 0x12ee1b482130a6d 0xe761ce839f01d9))) (q (q (w 0xa2437689290311 0xe7e1598c1e8513 0x1962277c25105cd 0xb5c12544f18e26) (w 0x4425842d791a6 0x5944e544fb933a 0x142e08480ca8a0b 0x2dda0b6c41502d9)) (q (w 0x6220ac2f1083a 0x156c2d245218ac6 0x107417884e9082a 0x147415a85d0882b) (w 0x13241bd802a856b 0x1184565848e8057 0x149e20e8a0486f7 0x26fa295c01d139d)))) (q (q (q (w 0xc0c2b689fb15fe 0x1ef44dd87c48a63 0xb6c12588d28a67 0x18c4314424b84b6) (w 0x283a01dc0230076 0x94417182e90476 0xb84157818885b7 0x35446a42e985b6)) (q (w 0x9ca06ac25b0312 0x53c167425b8552 0x17c44f0453b852e 0x155611b854e8a8f) (w 0x230a117c835045d 0x22f42bb455d8416 0x233417a84b08abf 0xba40bb82268b0f))) (q (q (w 0xba6601867482ef 0x12c43678b07125d 0x10b446688530cee 0x2ca459e86950d2e) (w 0x146a2d2c21109d2 0xba439145a983de 0x10ac49742e98406 0x169c67686cf0022)) (q (w 0x233442984b10966 0xdaa2dcc5730e8a 0xc1e19c82f9060e 0x15c22e9ccbf0ae9) (w 0x3762b2842b01ba 0x30da2f4c24f05bd 0x17843a345f5833e 0x181608380a48bff))))) (q (q (q (q (w 0x125230cc5bb091d 0xb22312c3610842 0xf943e242c98d16 0xc64038857687cb) (w 0x84429a46278042 0xf661ec87c48c53 0x1f122f9c5f30f89 0x61c3e245df8bbe)) (q (w 0xf6e1ed87c4830f 0x1f122f3c5e70f89 0x17643e245f98bf2 0x17be2f787c48bb3) (w 0x1f121f4c3e90f89 0xf743e244438886 0x17ee2fd87c487bb 0x1f1224ec49d0f89))) (q (q (w 0x6143e24497892e 0x6060c087c4830b 0x1f12222c4450f89 0x111c3e245e38bc6) (w 0x110622087c4888f 0x1f121b9c3730f89 0x11bc3e2447388e6 0x11c623887c488df)) (q (w 0x1f1223bc4770f89 0x12643e2447588ea 0xdde1bb87c48933 0x1f121bcc3790f89) (w 0xdf43e244a18942 0xf9e1f387c486fb 0x1f121e6c3cd0f89 0xf143e243d187a2)))) (q (q (q (w 0x6360c687c4878b 0x1f1221ac4350f89 0x10e43e24437886e 0x11b623687c48873) (w 0x1f120bdc17b0f89 0x5d43e2417982f2 0x63e0c787c482eb 0x1f120c5c18b0f89)) (q (w 0x128c3e244ad895a 0x129e25387c48947 0x1f12254c4a90f89 0x12ac3e244a5894a) (w 0x11fe241847e8957 0x180a23ec48308f9 0x120c1f746038906 0xfce24183f287df))) (q (q (w 0x18022fec4830bf9 0x179415a44838906 0x11461278450856b 0xbea2ffc2530bfd) (w 0xf6411742fb8ad6 0x5de12881768ad7 0x89218fc569063d 0x13a42dc42258ada)) (q (w 0x111c21b83348b73 0xf9c0c684ac8c03 0x193622185b08c83 0xb8232ac4430749) (w 0xddc2a94657941e 0x129c03d84a28cbb 0x199621a833480f7 0x110425146818882)))))) (q (q (q (q (q (w 0x1994251468986e6 0x1a3e2a2848e8ccb 0xb6a34dcb1113cd 0x15411e417782ee) (w 0xb6e1b984ac847b 0x1a76002833f0079 0x9234fc69f05f1 0xf6c5a54025967e)) (q (w 0x128c236856a8d5b 0x1976264865c8ad7 0x89c02b818f0bfd 0x15e2218c43108ee) (w 0x28042de45ff8d1e 0x5ec0c780568d1f 0x1ac6110854e8d5f 0x128a290c52113d1))) (q (q (w 0xa5c5b046b7879a 0x2418983068d8f 0x6c425a8537181e 0x23342768195040e) (w 0x1d3c3a287350cfa 0x1b2e35c8207851a 0x1142103c2070ae5 0x1d20c7ca0f031e)) (q (w 0x664183830d099a 0x1b0425984b10a6e 0x13b43a2874b119a 0x15942b980590ade) (w 0x166407a826a80eb 0x2dbc30486210526 0xbe4283823f0d42 0x1f8c0df81bd0c0e)))) (q (q (q (w 0x1b040e881d3096a 0x5c3468683119a 0x1a5434c81930036 0x59c57783990d26) (w 0x3d60ca820b09da 0x64e26583e50b09 0x6f6287889114dd 0x12da25ac9dd0f21)) (q (w 0xc7a2c2c19905e6 0x6fc072469388ba 0x1a6627b8a048d2b 0x1252248c2390921) (w 0x20ec3dc46cd9512 0x1b760c280568daf 0x1b864f383031809 0x1b8e2398a7d0779))) (q (q (w 0x2d92373c4430b59 0x1aec06c46f18886 0xe1404e882e81b3 0x20c41ca839b0706) (w 0x1dfc17a882e8de7 0x28237fc3270962 0x20405886470c86 0x654276899e8143)) (q (w 0x1bc2321c5650163 0x8445b3464787b6 0xe0418183148de3 0x14461008510862b) (w 0xb82380c5fb031d 0x93c11b87010bf6 0x5ec46982e08e03 0x93c2f98451031e))))) (q (q (q (q (w 0x63e22e855082f7 0x1c0e2fd818d05cd 0x124a382c0690919 0x3b202ec05d00be) (w 0x123a02fc02d07c2 0x88c0c447058e0a 0xf641bb84ac8447 0x1c4e1ee84a68e13)) (q (w 0x1c6610481fb0c25 0x173a061c0c30b59 0x71414747279416 0x62c0bc80568e5f) (w 0x1d1e22185b48e6f 0xee214ac1c50529 0x9540d980d5004e 0x9c5078a2e8773))) (q (q (w 0x6ce12a824b0366 0xee206ac22301a9 0x354228825505ae 0xd6c25640d58366) (w 0x88e24084a48367 0x12b2125c37d0999 0x8e469f42d786fa 0x7b460443b98896)) (q (w 0x1d6612a873c8ea3 0x1d764b589e50e49 0x1d7e1f485df1065 0x9c0288255015d) (w 0x163c27884b08ecb 0x352c3e144f189d2 0x1f0401487cc8edf 0x13ac2888bda8ee3)))) (q (q (q (w 0xbc429889e309ba 0x14461b2876f0702 0x2ec0ae8d3f0f99 0x1b0452789348ef7) (w 0x1d0c3a5855d0dbe 0x159c4f384ed0416 0x1df41dc87c68efb 0x91405782930f5a)) (q (w 0x1f3405380b304aa 0x1f043b787c902ba 0x1dec01380bb11be 0xfac26583288773) (w 0x29c1d685110f7e 0x15ec3e380590ede 0x24743e68d3f004e 0x95405983b90f82))) (q (q (w 0x28c1d3432991be 0x298c48382eb0f16 0xd9414d87cb09d2 0x1efc3e687c70606) (w 0xf8c5e7801906a2 0xca43b782550ade 0x2cc12a82748537 0x1c943d68d3f04eb)) (q (w 0x15c43a586c111be 0x1dbc14d87c90ace 0x251422443518f7e 0x2cc12a83510f8e) (w 0x1e4225435191be 0xa4c2ae87ac80f3 0x1e2c12280af02c2 0x34fc03c805f0146)))))))) (q (q (q (q (q (q (w 0xd4401684c90f8e 0xca446f80b304aa 0xa6c3e4876f0ace 0xf8403b832a80bf) (w 0x1f1a03bc02704aa 0x6e43d682390e4a 0x1b0403b87bf04ea 0x95418585710e96)) (q (w 0x159c19488df075a 0x9c14d87c90ede 0x1efa02fcd3f00be 0x954479802d0d26) (w 0x1c743df40778ede 0x156c59a86930a1e 0x1d0c36f8889076a 0x29c12a80770ae2))) (q (q (w 0xa6c3e4856711be 0x1dbc02f87cd08ba 0x1de124801880bf 0x1f3403b86550f95) (w 0x2bc69f87ad1946 0x95407480ed0316 0x17c1ee876f075a 0xbf4147835480ef)) (q (w 0x35422183a30eb2 0x30e203cc02d07ba 0x1e41a640e984aa 0x1dbc1d68ca300be) (w 0x1dc07487cd0032 0xccc4b340798f5a 0x1bbc17e81210eb2 0x60422280e70746)))) (q (q (q (w 0x3a601683dd04aa 0x15410e81d9074d 0x17c1ee80e900f2 0x39a03cc077005a) (w 0x1e402b80b302f2 0xf7412a8077004e 0x19c4361407780be 0x146428a82ef033e)) (q (w 0x1ad426184bf062e 0x1d0c3a68463108a 0xc0c00c8577063e 0x1efc69f8ca30f9a) (w 0x68400a802d004e 0x563b783ad04aa 0x2cc02b8917145d 0xb600a825511be))) (q (q (w 0x7dc11c80750f8d 0x1eb41c7805f0372 0x95446f80b3015e 0x214203ac02d002a) (w 0x643e487cd0bbe 0x39e1bc824a80f3 0x129419985c70901 0x1fc1ad81b30096)) (q (w 0x1cd447387cc8097 0x129425687110b8e 0xc94175839d0962 0x8e43e384cd09da) (w 0xc2c3d683dd0096 0x1d4122856f01ce 0x33c057802d00f2 0x28c00a88df0166))))) (q (q (q (q (w 0x1dbc1d6825500ee 0xde4648401580be 0xbac17887bf07ce 0xeb4258804b804e) (w 0x233469f84e90ede 0x1f2c2b385710e8a 0x178c2ec87c90f8e 0x1f0402f876f0bbe)) (q (w 0x2ec00a815d0f9a 0x13b41a289e680eb 0x1efc047806680ef 0x2da40c980ed0f96) (w 0x1dc3e4406787d2 0x5743e6825500ce 0x62c01380750176 0x543e0802d0096))) (q (q (w 0x1eb43b783ad00be 0x6cc08e84ac8097 0x62c013807f01da 0x136c35988d680cf) (w 0x29c1db85310dca 0xc0c033861b01c6 0x1fc17f802b0f7e 0x25141be830b0ada)) (q (w 0xeb412a804b0f8e 0x543b787c10702 0x62c013805100ea 0xb43b2805f005a) (w 0x11bc21b84a8802b 0xae2c78b38804f 0xb9a016c13f0815 0x12e1278243042a)))) (q (q (q (w 0x124202fc0a50749 0xb9a033ca0f05b2 0x1dd203ac5fb0d5e 0x23f4531407784a2) (w 0x2be21d83a080f3 0x2f8a067c1a5148d 0x141c5ce84bf090a 0x34bc31684550b96)) (q (w 0x293429f857e81c7 0x319a073c2530bf2 0x1bc44fc40e984ba 0x16242948b6a81db) (w 0x83c0b1894e823b 0x1b82090c1e50042 0x67a09fc1430ea2 0x64e25f84c303da))) (q (q (w 0x19720d2c06b042d 0x30e403a41b38bf6 0x6e622a84a480eb 0x69629781a50a59) (w 0x4be1c2812f0069 0x7662c5858d0d79 0xc9c2cf84f50d85 0x8562f985b2841f)) (q (w 0x332124c0810c19 0x92e17c800f0012 0x22a212ac3c50749 0x13a41a24275829e) (w 0x142c4b1428f8ae2 0xb6621288e28537 0x1e7217fcaa3105d 0x280459a43178cc6)))))) (q (q (q (q (q (w 0xc9628785950af2 0x1b72194c20d1275 0xbc4379432b82ea 0x1aea1a6c4f909ca) (w 0x146c072872908b6 0x130c25f81ed14a6 0x7ae0f5819e86a3 0x12c425b81cb11e1)) (q (w 0x15942b88745119a 0xd6e0f78a0686ab 0xe541c28383105d 0xe761ad82cc86f3) (w 0x21143a788370c6a 0x5542b285710e86 0x1dbc3ba43a782d2 0x1e1c6a287a0876b))) (q (q (w 0xed43d587a30ee6 0x112620783948773 0x11241dc830313d9 0xe9c35d860b0716) (w 0x13e41aa816102ce 0x6640e584f709ca 0x1b7c25b84b1032a 0x1d0c3a288cd1062)) (q (w 0x2f421aac5650ae2 0x146c21982d118ae 0x1b0c39486f50fa2 0xeda1c5c6bb0c22) (w 0x4dc67943a78116 0x19bc1c4804f076e 0x12fc0f681931812 0x313a09bc5650606)))) (q (q (q (w 0x1f4428d84330c32 0x184436187290dea 0x7b460343898d76 0x10cc62b8136876f) (w 0x1e4417983b70d46 0xbbc18184bf13da 0x1c1c422835505e2 0x15c43a186df0e9a)) (q (w 0x1d741c48b430aca 0x1c1c3a288cd1112 0xd5417782f10e9a 0x12fc0f686df13da) (w 0x1d0c42287910606 0x64a1c4c5650ae2 0x2ccc27b82c90cda 0x1b7c18189ed0712))) (q (q (w 0x21143a28853119a 0xb262b285710e86 0x23bc22b868b01b1 0x21ec45440d989ee) (w 0x1bd4104851b0866 0x1aec308838b0e52 0xe2e09c88408713 0x5540c9830f0926)) (q (w 0x1d343838743108a 0x18ca1dbc5650ae2 0x8240b48367181a 0xedc235863500ba) (w 0x1d34383866b0dee 0x64a02ec5650ae2 0x11ac24683b7861e 0x18f430986fd0cda))))) (q (q (q (q (w 0x112e62b88450a2a 0x112c0aa838b091d 0xb2402e86a30866 0x214c06c83890a2a) (w 0xd5417882ef0e8a 0x20dc3a687070e86 0x1d742b285710e9e 0x5540b4863480bb)) (q (w 0xe2e1db84928713 0xfdc24943b78272 0x116e62b83670897 0x121639588f50a35) (w 0x1c1c3a18845076d 0xede2b285710e9a 0xedc07285bb0715 0x1d0c42284850cda))) (q (q (w 0x1d34383845b065e 0xb3c197c5650ae2 0x15c43a788370eba 0xee21c5c3550aca) (w 0xbc402e838b02ce 0xd5417780d90592 0x15942b8874510a6 0x2bd40e1405d8eba)) (q (w 0xe240728ba50cfe 0xc4c1a8849302aa 0x6ac39184bd003e 0x1740ca8b430406) (w 0x19f434288370eba 0x1c1c3a288cd0e9e 0x15c43a188450e9a 0xd5417982ef0aca)))) (w 0x3f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,198180376320032772),(3,5704785945),(6,208915598630997),(9,328787513756033029),(10,11342651457),(12,8523808833),(15,299615040777553481294852497436),(18,207996898847158481117142654980),(19,77380661434344975260450912),(20,116556756066369),(21,4612194985665668538416),(22,999920078253449367),(23,1148557009375166637),(24,1891573973285085229),(25,66498742336049359281422377),(26,881516071277926865389746274308),(27,6003808658756352682648449249771524),(29,188188647669256628425568886788),(33,1261042532360593428),(37,77379148531099008368976024),(39,222654191878160),(47,990910679572775064),(48,8782521062515531727418118790938648),(51,76775681781502121390612649),(54,126940162754778232313184264),(56,3088713),(57,9408979020803512574109),(58,77077913200375331928014944),(59,12953526296),(60,77380586926716314924400708),(61,9445732885817342435424),(62,1153060607123480733),(80,25995004309842293988433924),(87,1139531116745236676),(88,545000433681539113),(92,117660496150680),(94,14611532742962956738636),(95,1148510821765619737),(96,3579091739246523301920),(97,13135234841088794075172),(98,1441214007528112169),(100,9298154421375527026716),(103,99135053483693381406482469),(104,65289927255440468283965553),(105,207265190289481),(106,12953395353),(107,4464643552720510623776),(109,104464410419349),(110,563016481458790429),(111,7464560636517119232195905462861849),(112,1148483880039546905),(113,348491515262971150675735773105304656969769),(115,9408961006403191046240),(116,9445854494552153923753),(117,7933005276386017091720),(118,279807093454622685924719665184),(120,115464000900485858732531741),(122,347130056145323725774817585409232797507609),(123,195720318263373),(137,545000433346322505),(141,103914654597269),(142,38388006967749041715904599),(144,5679386671977662202989735269703705),(145,14020088495455804211204),(150,1148554810352140489),(151,107606942294668807280033796),(152,1603328201487425581),(154,1531277205324800020),(155,7261949425667385317477270606184452),(159,36574359866797230429192196),(161,66526292549670),(162,1507487),(168,3080440),(171,10330361344806667583505),(174,116556755902488),(177,1261042532360593416),(181,19344510362924130330935312),(182,1531292598890307604),(183,66498742336049359281397801),(186,88521357631584),(187,1153054008711544985),(188,88521357598816),(189,1139516821214666848),(192,88521223381088),(194,88521223315552),(195,106113677893728),(196,106114550341785),(197,88520954880096),(198,106113677860960),(199,12987079838376353210385),(201,1612450302727340072),(209,77380144848939819975647377),(210,7464206541842138036332607115165726),(212,68727060520996),(214,3210062254140798828552),(215,68727597277220),(217,72846488400313838470504544),(218,1085478023464296606),(219,12544348967910376710169),(220,8117540284311662231647),(221,15237582624165481603094),(222,4685981960859116093499),(224,119861063262405),(230,1022571720197425513278413840422),(233,13135432902703831162916),(236,217711691915340),(237,1139547611097374921),(238,12550774941),(240,68727597277225),(245,161632437469223),(248,195721458720804),(249,103367511432038389123637279),(259,36574359983903468077555753),(263,15054254600733059678298),(266,9335115471768325161056),(267,19344621101943065130811408),(268,33851730937318615227285520),(269,122105640140007374858846224),(270,97318390276254),(272,132503030833310),(273,5152276798839236981325370194378848),(274,828710165896830996),(275,132504104607902),(277,176480005234729),(279,1139530566989422793),(281,1860053724232826930),(286,1080961228892078239),(288,1333101226849804296),(291,1148554810352017592),(292,218254601789444),(293,802269773363694759718796132377),(298,990910129816895584),(299,314474553374939030122655981597),(301,869298094726135952),(304,136901614182424),(308,4612231007312975994905),(314,262470491963639805905658421264),(320,103916398542876),(321,4612231018859995815965),(323,1153058406757933213),(324,1139516821147590809),(326,231454781317161),(327,563016481794564164),(330,131957301927981),(333,5679374298622193496070175173296136),(336,195721458909229),(337,2361467000100271407120),(338,1441205211434975261),(340,106115691405456),(346,1148550411030372527),(347,1585320401322631191),(352,140200551866512),(356,36573585103546136305967132),(363,77380144776890471200989280),(364,12987070831176628543513),(365,77380144776890474221011040),(372,562985690569449480),(374,37783433282889046701744164),(381,12618144956902162350102),(383,841831266827329572655297871876),(387,29017319088586640263872516),(394,414379000178802761),(395,92367097790509),(398,29319919473868721944264712),(399,6788973842804553474121),(400,69827377963053),(402,4686017992406055182395),(403,208915598762076),(404,13577312604388260683793),(405,95668317429856),(407,1349347549456489341068957087981428947514884128),(408,222658218901580),(418,25300926532),(419,940872817863780186874907566108),(421,128452353245149422426816524),(422,126034538499411060006952989),(423,34156065519222651804262430),(425,138546988916781),(426,4464548955138304778285),(427,128453054316015210740539437),(428,140754468577468),(429,196820500733999),(439,33853465088905123471802384),(440,10330613570575056158737),(441,132505178579040),(442,4464621031974601498669),(443,132505178546272),(444,102762605791365006338064388),(445,945892580172179116144766713887),(446,132505178087520),(447,10330320811310509621267),(451,107599010109149818764468228),(452,1765464384605634593),(453,20106825023900731290364540104948908064),(454,14942268070955837972498),(456,1878051627853226020),(457,14362288247),(460,292758717542432776),(462,13209309973532346023983),(463,140204712902849),(467,103367511400510442147569683),(468,990909029432852621),(469,1139547611097211053),(473,12618104422306761334854),(474,11342102552),(476,4575179886030095613976),(477,9445881502955711504568),(481,139103053717708),(482,119311441764448),(486,119311441666144),(487,12953313433),(488,119311441272928),(490,4612231018860734324765),(492,119311307448416),(493,136903762026592),(494,119311307055200),(498,136903761928288),(499,119310501748832),(500,136903761535072),(502,4612235519708696657968),(503,8006850814871858249825),(504,9445854494551147217049),(505,9150562459340244189281),(513,544987237797503046),(515,121510733250747),(522,563012082338537545),(524,140204444180633),(535,32040076413534074370097180),(536,9408961006403191160928),(538,121510733455456),(539,139103053766752),(540,121510732996704),(544,121510330736736),(545,139103053717600),(546,121510330343520),(547,139103053652064),(548,12544222869319834026052),(549,12986944728188777529376),(552,1153027620096778400),(555,1711436585126076507),(564,1148557009375559900),(566,122610245099616),(567,140202699612256),(568,122610244640864),(569,140202699579488),(570,122609976205408),(571,140202699120736),(573,990910129816936596),(574,1144036915529629793),(575,1144036915261194337),(577,9482770506746634436705),(587,122610379333728),(588,122610378874976),(589,136905372541121),(590,141302211223648),(591,140754603065531),(592,122609573568608),(593,9445732885817342951520),(594,8191345279406278180960),(595,9445732885817342558304),(596,9445732885816805687392),(597,9445732883617782431840),(598,9445723876418527690848),(602,163283315793958),(604,69826572034089),(605,13577312604388260651025),(618,218256145448999),(619,15237542090670196015154),(620,124826092376219787238793261),(623,12953518224),(627,208915598762029),(631,9445602264932790042777),(632,68727060594747),(633,4464621008332752396313),(637,195721190801413),(642,106395802739669487302393873),(646,13577312604388931788841),(651,534852968530387177594783252633),(656,14093884498192558989374),(658,508954592353525780),(659,4612231018860734324821),(661,12101501001654193037329),(665,1121514517064056896),(669,1441187618846138397),(671,1148550411768570033),(672,1153060607123620028),(673,1878051627853226004),(674,3088737),(675,1139543211641512129),(680,1585320401456996369),(682,77380144857966262831554729),(684,66527701655588),(687,4464643537328488874004),(688,15385134061505196023827),(693,5192923322693596071585074254520416),(706,195717969059845),(707,229255422845005),(722,2535581000295436134745878372261913),(724,13503584177088541573183),(725,139100906020908),(732,4612231018861069664285),(737,1720444884026638398),(738,1477220814650114065),(745,4612231018859660484681),(748,141304359002208),(751,141304358969440),(753,141304358903904),(755,141304358510688),(756,7121298999746992873632),(757,12101424440460527738897),(758,1139547609419489464),(759,141304224686176),(761,141304224292960),(762,13209192884893057925160),(764,141303955857504),(765,141303418986592),(766,9482770506747171700833),(767,544988887534764064),(768,16980353120),(769,9482770504547611181153),(770,10201767965),(771,3099395317541934088196),(772,213862125879372),(773,26373931012),(774,26642366468),(775,207182076741550084),(776,220459195646028),(777,217706389553168),(778,27447672836),(779,3579051196402905620505),(782,23958855798),(783,3514653),(784,213858098855952),(785,3547417),(786,12987070831176427577376),(787,36574359835272035051053081),(788,13577312605486631624745),(789,3252489),(790,1540282755446382665),(792,3219725),(794,215507366297616),(795,14757800630218742456338),(796,220455168622608),(797,126035018123768025208995866),(798,224853215133712),(799,124834135071054884078067732),(800,77379369959587935748825184),(801,66528037150761),(803,9445872513348508647520),(804,3252503),(806,1153060607123488864),(809,3449113),(811,9445602263833815416976),(812,208915598884977),(813,3219739),(814,77380144848939819975647328),(815,140754468700269),(816,3547421),(817,66527701606441),(818,77379443782599625682813024),(819,3252517),(820,1860087809697595505),(822,3252519),(824,3350823),(827,3449129),(828,14508622630536774728990728),(830,3547433),(832,14832803936),(833,3416365),(834,3547437),(835,3481929),(836,77380144785897674012991584),(837,25502392427),(838,3383611),(839,13909417055807807012958),(840,1711436586065502285),(841,6788973842804754800713),(842,2555860942178778815895913147645968),(844,563016481794392109),(845,544983388030222384),(846,9887819639268466335753),(847,14499519186090680950788),(849,3219805),(850,3252549),(852,3252551),(854,1153058408100274272),(855,106114550341728),(856,77380144857966262831390878),(858,3514697),(859,77379443800615123703898208),(860,25233973369),(861,216061149134924),(862,217710416576588),(863,115457101795695841719967806),(864,3481969),(865,224307486343244),(866,1441187617638162449),(867,1441205211435065375),(869,38387859393789854096924713),(870,58488303706884515569087541095874953232),(871,1783634368037486621),(872,72845197015620544632070284),(874,1697925785170124868),(875,11843138484485361025049),(877,3514709),(879,3383639),(880,545000433480556617),(881,1148554808607162464),(883,1153060608667197536),(885,208915598368813),(886,869297544030847129),(887,13423386765),(888,1661890389269094432),(893,1153060607123480749),(895,7708197100478522725913416083775506),(896,1085473625686220896),(897,72844901930778955745534048),(898,1585320401457348625),(899,3514721),(900,77380144776888824685133920),(903,544982288719708180),(904,3449189),(905,77379443800614020970651744),(908,1783461189855322142),(911,85838345315541998721253396),(914,13577312598339336282157),(915,140754602934416),(918,111230584243927054409138224),(919,864795044787486765),(923,95668317397088),(924,13577312604387119833129),(926,12550865071),(927,195720317870121),(928,140754602672223),(931,1139540462392541280),(932,1441187619047579689),(937,34156065550755547924774942),(939,66526158331940),(942,4464621025926817783853),(943,140204443902048),(945,140200350539951),(947,195718774292485),(949,1531270608053706781),(950,572024231006445630),(951,11342651478),(952,17047388225),(955,1711436583582261277),(956,1333126515751460900),(959,195718774333445),(960,118210453528729),(962,229253878980613),(967,1080981571735904353),(968,196818420441126),(984,797230050293841964),(1000,1842025578270933025),(1002,11806208975237504278545),(1004,7464241205069268362948917802024976),(1006,68727597391917),(1009,1657386792661819437),(1010,1139547611097170077),(1011,139100905775148),(1026,16711622680),(1032,1441214007527841809),(1034,63473212956937401439810727507025707024),(1035,227057674887206),(1037,12987016787980898795549),(1039,140203907358895),(1043,69827377963116),(1045,563017031751745644),(1046,208915598770235),(1047,477431043624943620),(1048,3416405),(1049,140754200232089),(1050,16980353237),(1051,3547457),(1056,545000430460452896),(1057,1153058409979248809),(1058,3383655),(1059,4686036006803893559369),(1060,8191345281054069211292),(1063,1153058408100200601),(1064,140754200207513),(1065,3416445),(1066,1860088909209149505),(1070,1441205211435089945),(1071,4464621008333893345312),(1072,12987070831177568092189),(1073,886400735498681953757652303888),(1074,21762362033678585266511876),(1079,140754468438125),(1080,3449175),(1082,6788973838406708289621),(1083,1441187618107924505),(1084,12987079838376689066016),(1087,3449209),(1090,1507351),(1091,12618401673626264461394),(1092,3383679),(1094,14093884494344469831742),(1095,12986944728738130567197),(1099,29319919527918515348176964),(1100,12549718044),(1101,4612235510914550038560),(1102,1139531665762648237),(1107,14362804376),(1108,3911115109377417396240),(1109,111225344855148634541785118),(1110,210565000568940),(1111,1153058408234655928),(1113,77380144857964063808299177),(1114,141295566651456),(1115,101716168220792),(1117,544986138285875268),(1119,4169401056556356968473),(1120,12544222866020157857812),(1123,1697910392007295008),(1126,3416421),(1128,4169401056556357099561),(1132,414377900465791012),(1133,1139529467276009625),(1134,140754603065537),(1139,1657394489444540461),(1140,208915598639163),(1141,545000430460338208),(1142,37783101264002722010832921),(1144,66524815949856),(1149,140754468577477),(1151,4686017995155907813421),(1153,106115422945430),(1156,12987016787981436035104),(1157,66528372883492),(1161,1153060607593291933),(1162,1153060607123529885),(1165,1153058409979510985),(1167,14093884496543493054526),(1170,1148557009912299708),(1172,12617998511),(1173,1657394489444892752),(1179,1324083581831913481),(1180,208915733127276),(1183,387326062171930628),(1184,14093884491595690729534),(1185,139104396091610),(1186,132503030800542),(1189,68727665008748),(1190,32039855012065095822385156),(1191,4648863265240255807504),(1193,1139531116543770772),(1195,544988885588246557),(1196,14429913241),(1200,3514649),(1201,4464440851152175808532),(1202,544953148775776276),(1205,3080313),(1208,10330505466592283009044),(1209,84628386370159656615223316),(1210,1153058408234492057),(1211,118210252177561),(1212,16711663769),(1215,13134590733973237112868),(1216,12544222866020493402137),(1220,114852638899387776645709840),(1221,1441187619047448601),(1224,1531274456545304595),(1227,84628386424220445135052825),(1229,544986138285875220),(1230,8121057316),(1232,185270796533776),(1233,33852911664062715025145872),(1234,1139541012483276844),(1235,1477288984572379144),(1236,544971292059967520),(1238,4464621025926280749085),(1240,124831036756658983583399958),(1241,106114751766686),(1243,4612235519711582486576),(1247,195720318197833),(1248,1531291499445788692),(1252,4464621025928092917792),(1256,1139532766214004890),(1257,139102986403949),(1261,1711436584387567645),(1267,25233924183),(1268,14093884498194169839678),(1273,563017031751745628),(1274,69827377963100),(1275,17114341560),(1276,13577312604388260913200),(1278,1531291499445788740),(1281,572025880273715259),(1282,563016481794523228),(1284,122060287959193),(1285,17114325136),(1287,12953575568),(1288,15906611418),(1289,77380144830936419401334960),(1290,208915598639149),(1291,121504558719097),(1293,479138676391006790313075052178859580702736),(1294,208915733127260),(1297,1153060608667246805),(1298,38387305910397901178519568),(1300,1085478023464353961),(1301,106115624067225),(1302,572025880273846364),(1307,106114550341789),(1308,77378373754336014710939805),(1311,4612235524110300315740),(1312,4464643549973073960996),(1313,140203706007647),(1320,10330613552982870097937),(1321,38387305919409498479771664),(1323,1139543211641413805),(1325,195718774595620),(1327,12987016787982039982112),(1328,140753461846142),(1331,1837526928593756245),(1335,1720444884227702843),(1341,1153039714858549344),(1342,136903762042976),(1344,14093884482798926438459),(1345,328801260268716040),(1347,3209940648153760006148),(1348,33853834064321745101848592),(1349,140754200363201),(1351,9445602263833815392416),(1353,147891428212812),(1355,11806488200064876650521),(1356,1441187617906696224),(1359,1657394489444884528),(1360,1720507011534151745),(1361,1531277205727518740),(1362,195720653922340),(1365,1720444884832100446),(1366,229253879242788),(1367,9445872482560236691616),(1368,1531270608053674004),(1370,14093884494344268292155),(1371,217710886494298),(1376,14093884494345543311407),(1378,14093884494344469569567),(1380,881440511606244374413081559056),(1383,15237582615369187237914),(1384,11806208975237504245777),(1385,1441187618846269481),(1386,1441187618846138393),(1387,544997681681211424),(1388,7084094721988296515609),(1389,9335119974268373172288),(1390,1441221704109383721),(1391,10920675176161690656776),(1393,12987016787982040080461),(1395,111232096385982215399792681),(1396,2302073),(1399,1441205211434975257),(1400,693330445517260283031622664200),(1403,279807999890746471420082126852),(1404,1441205211435089949),(1405,12987016787981905403921),(1408,16711688379),(1409,139104127500332),(1410,4464494889400304607251),(1411,1333091880732401669),(1412,8458453136261180555422734139768855),(1413,1261112351416066056),(1415,4686017995152686538784),(1418,11806353092075116109849),(1419,14020088513050473889869),(1422,572025880273756245),(1423,911232072460877353597398229029),(1425,1441187617638129681),(1426,68727597793339),(1427,628911323390328132887504396313),(1428,11806425149668885504025),(1429,106115556016156),(1433,195721458720809),(1441,195720250761257),(1442,10330361346456203501573),(1443,990910679573168328),(1445,140754200232129),(1446,38387305919409498479984711),(1453,215510050996295),(1457,12101424440460393652249),(1460,1148557009912266936),(1467,486439342995816516),(1469,12654997899457654718505),(1473,1153060607526346940),(1478,14093884494345342271579),(1479,1139531116745236628),(1482,4686026979260921790480),(1483,945824577578204346107044413456),(1494,26296830112026610878308368),(1496,1441214007527940128),(1497,1612358493171015753),(1506,12987070831177568067609),(1507,13577375657532561563721),(1509,38387564236874176417480720),(1512,38387305887873854989656080),(1519,1441205211434917905),(1523,208915598630941),(1524,208915598680155),(1527,27985281092),(1533,1148554810351878313),(1534,1121523865060622432),(1536,1121517267924459668),(1539,215507366379559),(1540,207187575708991492),(1543,1657386792527208457),(1545,76473450488727500792217756),(1547,118211795796121),(1550,69827377963121),(1553,12987079838376621506589),(1554,4612231013362102345748),(1557,12953567401),(1561,84628386370172851560062996),(1563,196821105123366),(1566,10404391531424638001170),(1569,1720444884831707183),(1572,12953542840),(1574,136905372475561),(1576,477431043424034834),(1577,1783634368037601377),(1581,572019281593294921),(1583,139101174472748),(1585,106115556581485),(1588,1144036915731415198),(1590,12953542825),(1592,132507057733805),(1593,208915598680141),(1595,84635064150056186893508616),(1596,10330320810210729549832),(1597,10330613552982870114321),(1598,14093884496544902397999),(1599,13909417055806397538366),(1601,208915598860396),(1605,1139531666635063469),(1607,131952670154801),(1608,7969957324525483360392),(1610,12819325054),(1613,572025880273887324),(1615,15237983500609625473137),(1617,17047404663),(1622,229262403108972),(1627,1441221704109482016),(1630,572025880273756189),(1632,1697925785505669193),(1638,13909691811115647238176),(1645,208922041376893),(1646,139100973129885),(1650,544997681681383465),(1653,12953551035),(1654,1711436585461456925),(1659,23892697156),(1660,990910679572783257),(1662,1139540462862295213),(1665,13209192879945054273576),(1667,1585320401457225760),(1671,7140274776597630169522229465055262),(1672,15053110669932885622814),(1673,9445872496856035664072),(1674,10330613566177009647624),(1679,9445881516151327760577),(1680,1153061708514386064),(1681,1261090910939324424),(1683,68727665008732),(1686,12101482991104444407878),(1688,68727597883505),(1694,905319193217540233),(1699,175934678769696),(1709,64077754444048156668272681),(1714,1441221706257014815),(1721,11806753946530302402589),(1723,25703735417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2295114 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123202ec4591719 0x123206cc3ff07f6 0x3442072c3fd07f2 0x125424681550fa2) (w 0x1aec2c585910866 0x340a06cc6a301b2 0x1d3c33e83110482 0x21141aa801f097e)) (q (w 0x6ae2b285710e86 0x70e2738d150771 0x3941c686bb011a 0x1d14429874f0c46) (w 0x15942b8874d0e0e 0x1d3c31181c281cb 0x15942b8874510a6 0xc4e22584948387))) (q (q (w 0xc4c0aa81690c25 0x182c04581c30d86 0x19b433880e50466 0x1c1c06c81ab0cde) (w 0xbcc17782f10e9a 0xc44120830f0592 0x1d0c422801f097e 0x15c43a7867d06aa)) (q (w 0xc441208c070aca 0x19f400f84bf0982 0x15c43a188450e9e 0xe7200fc3550aca) (w 0x7c0fd8743108a 0x15942b8874f106e 0x22e18784be803f 0x36635d866b03d5)))) (q (q (q (w 0x7a072c0150ee9 0x16ec235415592ae 0x1304187838b0926 0x1d3438384c30f22) (w 0x1d3c41b8a9906aa 0x18f437e801f02c2 0x21140aa820903f6 0x67c2b285710e86)) (q (w 0x5843a788371532 0x824309866d003e 0x15942b8815503f6 0xc4c197808a8357) (w 0x1d343838743108a 0x1aea045c5650ae2 0x19ac042808709ae 0x7240cf8c090216))) (q (q (w 0x1aec39485a88217 0x12fc08584b309ca 0x4cc249830f0986 0x22c0d58d650272) (w 0x19843a188450eba 0x1d343838745119a 0x2a641aa82f305de 0x15942b8874f106e)) (q (w 0x5540fd801f02c2 0x1d3c41b801f15f2 0x1e8200fc5650ae2 0xed43d18773182e) (w 0x110419a408b8612 0x31c04783a50217 0xef41e0846d014e 0xc343e08309078a))))) (q (q (q (q (w 0xf141de4155803e 0x22c0aa87c2833f 0x1d3c41b86231532 0x23aa045c30d12d6) (w 0x15c43a288cd0262 0x4da045c5650116 0x1e4436f88eb0412 0x233441b8a990b0a)) (q (w 0x1d0c422874f0e8a 0x22e04585650aee 0x32a098c5651215 0x188c00e831900d2) (w 0x1a63a686b50e9e 0xc0c17880790629 0x10740ca82ec80f3 0xe843e041558b12))) (q (q (w 0x167c175840d083a 0x19a438687550962 0x17e43e6858909d2 0x94c2f687cb0bc2) (w 0x1bfa0d5c7c71696 0x2334429899108ae 0x286a0e1c41d1062 0x246a0e4c70518fa)) (q (w 0x6ae3df81ab0bee 0x132c05f82610b05 0x11341d042618ade 0x1f9c05242c991f6) (w 0x10145c780f5124a 0x1eec164833508de 0x9843ce849f0b96 0x1efc3e6812d0f8e)))) (q (q (q (w 0x20cc3ba80070f82 0x15bc0d587bd0032 0x8bc23c80b8814b 0x147c02a81f50b9e) (w 0x1efc3e6812d014a 0x20cc3ba80070f82 0x15bc0d587bd0032 0x2e6549803c814b)) (q (w 0xaf43dd858f07d9 0x15bc00c87cd0526 0xac3dd40f58f7a 0x2ccc3c587ad03ba) (w 0x1ccc41b88cd1652 0x1734283852f0e76 0x13a441987750f3a 0x323c05287cb01ea))) (q (q (w 0x1f3409687c704c2 0x1efc2b787bd0032 0x3ac648402b8356 0xb141688d3d0296) (w 0x20dc4bc82930586 0xbac3b0835f04b2 0x13c432c89b70eea 0x323c3dd858f11da)) (q (w 0x13a42ef82610f3a 0x1f2c3df812d0f8e 0x643e6802b0baa 0x2962b781ab0f7a) (w 0x1ef400c87cd0832 0x2c52075c56f0356 0x1e2c0ee87ad0456 0x1dd400381670b4a)))))) (q (q (q (q (q (w 0x4b43e380a501d6 0x177c3df82610f3a 0x1f3401585d50f96 0x15bc0d587bd0032) (w 0xcd428086b08057 0x128c23b85c908de 0x1e3c64f8730814b 0x1f1c015830d178e)) (q (w 0x3d600c87cc81d7 0x1f2c2b785d5116a 0x3d607a87bc825b 0x6ae2b785f70bba) (w 0x7d62fc85df01e9 0x3d2115c2870f15 0x3d62b785f90ebe 0x1f34075c58901d5))) (q (q (w 0x6ac3e380f509d2 0x133a07ac833025a 0x3d42f087bd002a 0x96441985830356) (w 0x3b207ac02b061a 0x120c05f879d191e 0x166c2b782c702ce 0x4b40d587c709d2)) (q (w 0x1f1c27480ea81db 0x1ef42f087cd0356 0x4b407a877501da 0x3ae2b781f50056) (w 0x15bc00c8b4b0f79 0x1eb2117c0eb03eb 0x4b45a5425984f6 0xb0e489878a84c3)))) (q (q (q (w 0x4b43e585250132 0x29f43e183e90eea 0x180413083db0f82 0xfa407a42618f96) (w 0x1c32387c0858b 0x9843de82c50eea 0x98609687cb061a 0x16b428183990f59)) (q (w 0x1bc406f42c9889a 0x1e740b387c7191e 0xb2c34a894e81bf 0x67425f81d10a56) (w 0x1a0c35a8697015a 0x19dc33c81ad108a 0x65433986750cf6 0x15b418182030482))) (q (q (w 0x136c27f87c30f5a 0xcd46898a230792 0x1f2c2db81670592 0x4b418680210a46) (w 0x288c68f8a8a8483 0xb2e22685468593 0x9043de82c9066a 0x1ef2096c7cb025a)) (q (w 0x15bc6268241817e 0x1e2c14587e48593 0x296c38a86db1302 0xeac3d6819505a3) (w 0x4b43e080070f7a 0x4b63e582c90f3a 0xbc4181856d01c5 0x1efc3e087c30702))))) (q (q (q (q (w 0xb141f583e307ae 0x1f2c2ea80e381ea 0x1e7445b88428593 0x1f2c2ea856f0592) (w 0xbb612987bc8593 0xc463e0830f800e 0x4b43df802b07be 0x1b9c68989428627)) (q (w 0xc3c3e083db03b6 0x31c20edc7cb0626 0xc4e29c85cb08de 0x10d418ac07b0e4d) (w 0x269c1ae432f88de 0x15c39080450d6a 0x1734283851d097e 0xdcc34480a508ee))) (q (q (w 0xc4c19783350882 0x2d2c3de82e90f5a 0x1b8c3e183030ada 0x16dc3e08bfd0612) (w 0xac010830d0bba 0xc4e11887ac814b 0x2963ba830f0149 0x1e7407080e90f79)) (q (w 0x17743ba856f014a 0x2941ed8310814b 0x1c3ba40a58eea 0xf5c188c7c1061f) (w 0x7f401b432f8792 0xc7201bc0ad0c26 0x1641b38a0b0e82 0x2ac3068036863b)))) (q (q (q (w 0x32c4d8864e806f 0x67425a43518ada 0x840cb8a87006e 0x2a0c0ce8bac806f) (w 0x6b61a88037035a 0x841818167063a 0x17743de856f01c2 0x840b3831c81c3)) (q (w 0xf7c07087be86a3 0x1f0c00387c107b6 0x201412987bd065e 0x38e2ee80e281c3) (w 0x59c01083030359 0x1c3e083db06a2 0x1f0c18180e30eea 0xc42071c5dd065e))) (q (q (w 0x1e720d6c3df07e2 0x6b43df80e31086 0x91a071c5dd01c2 0xacc3de41ad81c2) (w 0x33c261424781c6 0x1b643ce88450d0e 0x23641ca8bfb0da6 0xbc41c0856d0606)) (q (w 0xfa43e087c3083a 0x6b43df83e307ae 0xad435740cf81c2 0x2dec31680e708aa) (w 0x1ef4181856d05e2 0xeb41f787bf01c6 0x39e1c780cf035a 0x39c3ce823700e9))))))) (q (q (q (q (q (q (w 0x1ef407083ad07de 0x33c12381ad01c6 0xeec3e14075871e 0x38c3de85dd00ea) (w 0x276c3dd407581c2 0x214c59987ad04f6 0x28dc38d878b119a 0x2374283851d097e)) (q (w 0xc0c29f82e705c2 0xf243ce87c30ada 0x1f042bf8bfb07b6 0x6b43df824700ea) (w 0x38407187bd0bba 0x207c096843080eb 0x1efc03a82c90eea 0x1d607187bd035a))) (q (q (w 0x17743e581db16d1 0x33e03a80f50eea 0x23c0568c010f85 0x1a5c3298c330196) (w 0x1f040b3802115aa 0xdc49f40ad800e 0x12c4259808105e6 0x188c3888c330196)) (q (w 0x138c34587610eb6 0x2b4a01bc1670042 0x2060fe819d0dae 0x1f0a01bc0371151) (w 0x16418e8d210606 0x2b4040803681c3 0x10943c581dd0f76 0xba43d6840d0822)))) (q (q (q (w 0x94c3de816701c2 0x1dd401080cf014a 0x177403a802b01ea 0x20dc149885c806f) (w 0x168c22a87610b9e 0x2060b3858f1136 0x20dc311812115dd 0x11545e280c10e16)) (q (w 0xaf40ee85cf0f16 0x59c2db80810f76 0x108401b40818f7a 0x1ef417487ad0102) (w 0x1e7401085dd04a6 0x33c052802b0eea 0x17742c0807501ea 0x3a4120403780ea))) (q (q (w 0x1d407a8775006e 0x15f201bc56f0bba 0x15bc3de80bf099e 0x3ac01b802b061a) (w 0x1efc07683da80eb 0x1c3e0807507be 0xf7c3df80df0f7a 0x2fc3e0807507b6)) (q (w 0xdc2b787bd000e 0x20627489f880eb 0x1d4052c25313ed 0x103420f82c280eb) (w 0x2fe20a87ca815b 0x1f02060c0370f8e 0x1d43ba80c110a2 0x1efc1f5802a8183))))) (q (q (q (q (w 0x30403c87c0819f 0xf8c1f487c306ca 0x33c05287bd065e 0xdc3e380750eea) (w 0x1e603a877501ea 0x1e42ef85d5017d 0x1f1c03a8775019e 0xf8c07a4037806e)) (q (w 0x1d43ba80370f82 0x23343c2812e806f 0x126c3e340759062 0x1ef42c48b2709d2) (w 0x15bc01b87cd0032 0x1f04067877507ca 0x1efc1e987c307be 0x21d43e340798056))) (q (q (w 0x1ef41298a8b098a 0x1f041e987c307ca 0x22d401587bf07be 0xdc3e6801900f2) (w 0x7d43e6402b8ade 0xf2407583c9006e 0x1f0c62d802a80f3 0x1e601b87cd00f2)) (q (w 0x1f3400c8b010f79 0xaa052c56f006e 0x2fe03c87c1117e 0x1eb2052c0a50f75) (w 0x643de88d1050e 0x1e2c03c87c10ade 0xac01b87cd017e 0xdc3e68019116a)))) (q (q (q (w 0x1f0401584150ade 0x105401540c180f2 0x6f203cc0790f82 0xa2c51c829310de) (w 0x97403c87cb116a 0x1e2c05280c10f3a 0x15bc00c87bd017e 0xdc3e6802b06ca)) (q (w 0xe040568896814b 0x117442787c105e2 0x1f2c45a89750f86 0x1dd412f802b06ca) (w 0x1f3400c87bd014a 0x1e603c856f006e 0x1f02052caaf0f59 0x29f41ed87c3108e))) (q (q (w 0xdc3e68261045e 0x27a203cc0790056 0x2a2c3de40ad8526 0x15bc01b87cd0032) (w 0x2fe03c87c70356 0x3d41f18d5b0f85 0x643de82c512ea 0x15a40d5802b0ade)) (q (w 0x131c3ce80370f9a 0x30603c87c7017e 0x52c1738293123d 0x1ba431181ab0196) (w 0x221401088710ed2 0x2c043dd859504a6 0x1f1c05f84c70f3a 0xac060877500f2)))))) (q (q (q (q (q (w 0x1f342b780190f7a 0x51411340cf806e 0x643de8253019e 0x1f1c2b780370f9a) (w 0x221417d40cf80f2 0x1ef41818253019e 0xdc3e6856f0032 0x8c40eb40cf8056)) (q (w 0x65426d87ad1656 0x23345568981137e 0xb443e540df9062 0x643de8155032a) (w 0xac2b780370f9a 0x1f1c05f84c70f3a 0x386060877500f2 0x1eb414389970f15))) (q (q (w 0x1f0406f865101c2 0x15bc00c87bd115e 0xac01b87cd0356 0x1f1c05f84c70f3a) (w 0x1f0c060877500f2 0x643de8253019e 0x33e01b87cd0ade 0x1ef43d681ab0455)) (q (w 0x15bc01b87cd0032 0xbb206fc0790f8e 0x15bc01b87cd0032 0x14cc11287c281c3) (w 0x33c06f809901c2 0x6406087750056 0x37e2b780370f9a 0xc0c3e18a7d1695)))) (q (q (q (w 0x1f3400c87bd1506 0x840d5856f006e 0x1f1c05f84c70f3a 0x3043ba80cf00f2) (w 0x37a015c02b05e2 0x131c3ce802b032a 0xae03c87c7017e 0x33c01586ad0f81)) (q (w 0xdc3e680190f7a 0x1e43e381ab0ade 0x31f438286348057 0xb9449486ae806f) (w 0x2fe1bb856a80f3 0x12aa060c421162d 0xf6418840cf8e6e 0x52c0dc40df87ce))) (q (q (w 0x38e22f81f281c3 0x32619a84470191 0xea073c4e90239 0x73c0e880050692) (w 0xee1bb8640800b 0x322074c0190f79 0x9ec17240eb8872 0x118443140ed8462)) (q (w 0x143c1b2836908ba 0x1aec0718b5a81eb 0x156c2c88b95097e 0x205c2e185bd033a) (w 0x2114444805d01ea 0xd941b483630dbe 0x1a3c2b840f58a1e 0x4862268468823b))))) (q (q (q (q (w 0x33a096c02b02a1 0x159425f40cf86ee 0x14dc0f3852c825f 0xcfc2008a92828b) (w 0x123c24a805b0d3a 0x1c1c0668115021e 0x16e0ad89610c3e 0xcd425882eb015d)) (q (w 0xfdc217410f89b6 0xbd44fe8690822b 0xc20a8c8531062 0x18042344031851a) (w 0x6ae23684a682ab 0x16b20d6c61d12fd 0x48419a41b98c02 0x16426f41219446))) (q (q (w 0x73e2768738837b 0x1d14466834d0961 0x2fa0e8c57105e2 0x13c10d40bf8886) (w 0x76e0b58908809f 0x1afa0eecd0f0925 0x20c30641e78b22 0x11243828613001e)) (q (w 0x20c4383837b1546 0x1d143a68889159e 0x4742b885130e86 0xe0c22c85930ac6) (w 0x7560ea87ac83eb 0x73210dc3d1094d 0x1de40fc819d06b6 0x6c56f41cd908a)))) (q (q (q (w 0x8c0fe81b08037 0x1aec31584950712 0x2f454484af05ee 0x169c36a8bdf001a) (w 0x1d3c33e88371982 0xc9c0a8874d0e0e 0x3620e874510a6 0x1eb2011c22d0f59)) (q (w 0x14043d640bd89fe 0x8960e2829083f3 0x1eb20efc1df0f59 0x140c3d641d783ae) (w 0x11602287ac8457 0x122023c0470f59 0x8a43d64049838a 0x87e10f87ac8453))) (q (q (w 0x1eb2020c0410f59 0x1bb43d642218442 0x8be52b87ac845b 0x1eb2118c9b30f59) (w 0x1cc3d6424199fa 0x91e37d87ac80e7 0x1eb2017c02f0f59 0xa243d642539916)) (q (w 0x97e54787ac84bb 0x8f210ec21d0f59 0x22743d641c5838a 0x98635887ac847b) (w 0xe5a076c0ed0f59 0x130213dc385012a 0x18da143c5a903d6 0x1c4014289810e)))))))) (q (q (q (q (q (q (q (w 0x31cc0ec42918f06 0x24406341d998a6 0xa9c07640c78156 0x13e2a8804e856b) (w 0x13ac5cb81631151 0x24ac10981a709ba 0x3d402e819d0a6a 0x21142b2850f186e)) (q (w 0x87c17040f59112 0x317c0528189055e 0x17ec01d40a584a2 0x84e011865c834f) (w 0x32210fc2c104e1 0x20ba064c59b086e 0x1c00642af89f2 0xb061be8a0e801b))) (q (q (w 0x22a2161c5070a9e 0x2b02162cbe917be 0xcec69642c98ac6 0xc6a168c3b3085e) (w 0xd0421742e186ca 0xbb626d81d685d3 0x12cc25881990c0d 0xc7663c80cc85f7)) (q (w 0x3b2197c5f30dcd 0xb9219dc5fb0d5e 0x61c3c5433f8462 0x23ac030874e830f) (w 0x11143c543498ae6 0xd4603e878a869b 0x3320d5c4370355 0x1e2a066c165181e)))) (q (q (q (w 0x33e43c540a38146 0x12b463484aa86ab 0x6060c0878a870b 0x1b9a1c4c46f0669) (w 0xe2e2f7864d1826 0x1fa2113c2270e05 0x41c075438d8032 0xe5e01587c881d7)) (q (w 0xaf43e0872f0c99 0x2f419a80270656 0x282c02985ef09fa 0x9c09087c0804f) (w 0x180425440278bde 0x9c00387750316 0x2b6a013ca0b0bde 0x14429185ad1092))) (q (q (w 0xcac15e85ef0c02 0x14c01386010952 0x17bc2e785ef1416 0x9c1be8726804f) (w 0x125c23440278bde 0x9c2378943004e 0x11bc21b8314804f 0x9e01385ef066a)) (q (w 0x111c234405189fa 0xe241cf8051004e 0x18fa013c15509fa 0x139425940518132) (w 0x48611b865c80a7 0x55617a82f7105d 0x198c3b38561055d 0x62e2b88745119a))))) (q (q (q (q (w 0xcd427e85ef0371 0x1f0401487bc8373 0x20c4028818a855f 0x26743a1874509ca) (w 0x158c47540518ae2 0xc560ae87bc8317 0x1dc43de432b8f9a 0x6421ccc3c50713)) (q (w 0x3fc1cc84a700f6 0x16b42d880bd0e5e 0x11b420580270bde 0x3fe05d81b9086e) (w 0x17bc25381170b61 0x6e421b846d0816 0x3fe01380ff0732 0x1dd405a83d1077d))) (q (q (w 0x3fe0dc846d01fe 0xddc08bcd130629 0x17bc0dc84370946 0x1f3218ac0270f9a) (w 0xae406d4117822e 0x1cdc195838b074a 0x10dc08b8377070a 0x1dd407f80270bde)) (q (w 0x36e0dc831508e2 0x1dd406d88db0655 0x9c1c440db804e 0xe9408d870881ff) (w 0x2ec07f864d1a26 0x17bc0dc843701b6 0x3fe04587be81b7 0x5643c5807d0f75)))) (q (q (q (w 0x71c2ac407d81fe 0x102c077826d04d6 0x165455a82cd08aa 0x222441b807d0532) (w 0x1ae43a1874f0d1a 0xac21b838d0ac6 0x1b9c05e84db07b2 0xf743ba81b90bde)) (q (w 0x1ef401387cd01b6 0x1f601387cd055e 0x8fc25881bf18a1 0x2744077826b04da) (w 0x16541fa85c108aa 0x8fc009860c81b7 0x1f448a805e8027 0x17e2f781b9086e))) (q (q (w 0x4fc09b80ab00d1 0x1d0c42287910dbe 0xbcc39f83030aee 0x15dc3a288cd0962) (w 0x17c1ec87bf0f86 0x1dd419784db045e 0x1f401387cd0ac6 0x2d1a02fc1b9086e)) (q (w 0x10dc19983c5017e 0xe5a034c5ef0372 0x344a02fc06900be 0x10dc02f803b07ba) (w 0x17e03e85ef0372 0x12614580490249 0x1dac4df84e50d85 0x25441888cd0c2a)))))) (q (q (q (q (q (w 0x15dc2af8745013a 0x1f0c3df838105e2 0x328c034c3f50f82 0x1243c58397004e) (w 0xccc256837d0812 0x63401d81ab094e 0x10dc03e822f00be 0x8ba024c5ef0372)) (q (w 0x328c01d805f00d2 0x1f4013804907a2 0x1e2c0dc85ef086e 0x10dc03e8913072e) (w 0x1f201dc1b90bde 0x17bc0dc84371226 0x1f418b822e8093 0x1a626d81b9086e))) (q (q (w 0x8dc38080670095 0xec2f7807d004e 0x1654028404b80d2 0x1f043ce87bb032a) (w 0x12c09085b304fe 0x1243c58563045e 0x9c3e6803b0eea 0x17bc21b807d00be)) (q (w 0x11b435b403b8372 0x10dc2f783770076 0x32b43a2403b8372 0x9c3e685630aee) (w 0x17bc32f803b00be 0x9e1cb81b9086e 0x1e2a01dc43d0f15 0x10fc3c5404981d6)))) (q (q (q (w 0x14627284d88097 0x88a02fc1270f15 0x103c0fa40678bb2 0x1f623987cc80d3) (w 0x45204ac5e30f99 0x1b1c162409d890e 0x20b427a84e315a6 0x1a2c63980b88157)) (q (w 0x92c1a240b997ce 0x15d205fc6210d42 0x1e7427487c1001a 0x1c3ba8527002a) (w 0x1f32006c5650f82 0x1f2a075c15d043e 0x1f3415e800d19ba 0x3be3e0800702ba))) (q (q (w 0x3aa08ac7630f99 0x1f2c2d587c1000e 0x58466640eb801a 0x77a08bc78b025a) (w 0xcd4022811703ee 0x1f2c2d58241080e 0x11607580ef001a 0x45e3e0800701c9)) (q (w 0x1dfc297813915ed 0x45c3ce8c8f10be 0x136c115833507ea 0xbc3e3881b008a) (w 0x1f2c2d580eb00b2 0x1d2c36088cd001a 0x1d14418841f04f6 0x3bc3c5888f02c2))))) (q (q (q (q (w 0x1f34096874d0e0e 0x1163e0800702ba 0xa4c3e385d70b9d 0x1141528af90416) (w 0x223c22a815d0f9a 0x1f2c00380ef0f16 0x1c1c3a78837001a 0x1163e0812d0e9a)) (q (w 0x2a64075c0150f39 0x1d3c41b80070eea 0x159411940ef825a 0x141c1859904ce) (w 0x2d0c0d881d31152 0x6543a48ad30722 0x5a400a879d0406 0x1c3ba80ef02c2))) (q (q (w 0x233433e86850e86 0x1d3c41b86c70e8a 0x2b22002c7bb025a 0x5a400a879d15a6) (w 0x14207841b01de 0x1d1446680070eea 0x20dc02287bb0d8e 0x163e0812d0e9e)) (q (w 0x11ac29b83431175 0x1c1c1088ae306c6 0xcb43a586c10e9a 0x1cc3c540ef8836) (w 0x115419a888f080a 0x4b43a687070b9e 0x1f9c017411b8bae 0xbe1498af90f16)))) (q (q (q (w 0xcdc07787c70236 0xa4002800d0f96 0x2b4c31c86f90ee2 0x2f7c02287bb0d8e) (w 0x1f04096874f106e 0x1d3c41b802e81df 0x114c039402f825a 0x173c22a888f0f16)) (q (w 0x1c1c2eb802f0236 0x27a017c12d0e9a 0xe5431d800f0106 0x20c41c185991546) (w 0x22a426e88aa801f 0x3e31c8645001e 0x299c29a84d30a6d 0x122439640738916))) (q (q (w 0xa4c039800f08aa 0x323c56b8ce512ae 0x18f4077802f0f8e 0x1dc43638bdf15a6) (w 0x343e58745000e 0x1d2c360874f106e 0x1143dd87c1025a 0x2ad2002c79d000a)) (q (w 0x54002400d8ac6 0x163e080070eea 0x158c3bc829f0b7d 0x17643e6400f8b2a) (w 0x116226823c805f 0x11d41df4073866a 0x11bc3e6409f816e 0x141c52187cc816f))))))) (q (q (q (q (q (q (w 0x46e01387c681df 0x153c2a4894509a1 0xa43e041218056 0x49e11c81a28053) (w 0x6209bc2370365 0x13841ab400d801a 0x5762c485be827f 0x33a012c0090049)) (q (w 0x165c02840cf87ce 0x5a62b284c080a3 0x5420d1c56d0dc1 0x62c00c4151884e) (w 0x4762b1811c8317 0x12b20d5c317072d 0x95c00c406780ce 0xde1bd80368367))) (q (q (w 0x1f320dcc3c7077d 0x176c3e641bf8baa 0x74e2eb87cc838f 0x1f320efc5e50f99) (w 0x171c3e641f58a3a 0x88e15987cc843f 0x1f3211cc2ad0f99 0x179c3e6423d857e)) (q (w 0x95e23b87cc8497 0x1f32133c5d10f99 0x173c3e6426b8b9a 0xab62e587cc84db) (w 0x11fa159c5b70901 0x16dc23e42b98b6e 0xafe2db85fc857b 0x1e2a162c5b70c05)))) (q (q (q (w 0x3ec3c540f981f2 0x46608c878a81f7 0x1e2a07ec0fd0f15 0x113c3c5431588a6) (w 0x11e023878a8657 0x1e2a145c28b0f15 0xa143c5427d84fa 0x5fe0bf878a850b)) (q (w 0x1e2a0bec17d0f15 0x1043c541838306 0x5ce0b9878a8083 0x1e2a0b8c1710f15) (w 0x5d43c54185830a 0xcb63f3878a82eb 0x1e2a092c1250f15 0x41c080411f823e))) (q (q (w 0x40e08381028203 0x642112c1070449 0x41c3974191820e 0xcbe0fa8056820f) (w 0x9aa19bc5070345 0x141c156434383ea 0x1fe020807e86af 0x99a138cc9504e1)) (q (w 0x141c13543838a0e 0xe261408270870b 0xae21c5c8350b59 0x102415e42b98576) (w 0xaf664a82448577 0xe46051834d0745 0xe921cacc9504d5 0x28c23d43998076))))) (q (q (q (q (w 0x4960208124873b 0xe7e1e2807d077d 0xa121d2c2850b69 0xa543ba874709e6) (w 0x7c01383dd0f8e 0xccc00c87bf168e 0x15cc1cb42958876 0x74620f81d08667)) (q (w 0x103420f828b0b65 0x10ec06189528757 0xe4177834a8187 0x16ba01cc4f90846) (w 0xd2e2d8843b1286 0x158c1d9c8c70ae9 0xede2a28878876b 0x9b2016c1470059))) (q (q (w 0x256415941478446 0xac41be84ab080a 0x17ec0c68223141e 0xee62c48a3e8567) (w 0x13241bb85fb1165 0xf262068a048777 0xf22136cd4704d9 0x28421e4c56509b6)) (q (w 0x1f40cf43d3886a 0xf5e03e82ac833f 0x155c3e082f116ed 0xf7e4668cf687b7) (w 0x1d141ef82f10f81 0x136c20683db0aee 0xf4e3df83d3072e 0x25450884050559)))) (q (q (q (w 0xddc04a8a1287b7 0xf6c29e853907a6 0x10140a387bc87bf 0xa421f1c09507be) (w 0x10d406783e30792 0xf6c0fa83df080a 0xe5c013809507a6 0xf2601387ca8523)) (q (w 0xa4426d840d145a 0xf3c1134291872e 0x1bbc02f43d384a2 0xf7e05e82c487b7) (w 0x268a1f1c5b10b6a 0x2be40c781fb053a 0xf7c2d842a5854a 0x9c10587c687cb))) (q (q (w 0x15021f4caf9059a 0x250c16243eb808a 0x20d41aa43ed8b62 0xf843a7883715f2) (w 0x25ac01487bb0532 0xfb42da43558032 0x20d40518399050a 0x9dc0a082ba87db)) (q (w 0x6e454c85ab049a 0x1dbc05a88370f3a 0x5841d6896b0e9e 0xb1c2b783e107da) (w 0x9020a0c0290032 0x2a6420685ab07ca 0x20dc383879d091e 0x279c3a7874d002a)))))) (q (q (q (q (q (w 0x5840a087c308ba 0xb1c1f0835507da 0x50601480190ade 0x16ac12083df07d5) (w 0x158c06b82a484ef 0xae413940d78032 0xb144a180fd13a2 0x35c14285b50b62)) (q (w 0x124c683840d04ee 0xb1c3e1845d10f2 0x35e0b380190ade 0x242c25881cb11d5) (w 0x20d41e383a105d6 0x1d1446681670ac6 0x25320e5c0190d72 0xf0c13b42a58672))) (q (q (w 0x72c13bc5ab008a 0xc342b782c701ae 0x1d34383874f106e 0x1eea06bc0190d72) (w 0x1d3c41b80d7196e 0x5043ba81670d72 0x94a06bc0290032 0x506051832d171e)) (q (w 0x158c2b988550e85 0x72e00c80270f8e 0x94e00c856311fd 0x16ac1208045021d) (w 0x15cc3a288cd04a6 0xa422183d90ac6 0x72c00c80270f8e 0xcb42d840d781ae)))) (q (q (q (w 0x1e740ac80e4821f 0x82c39286cb11d6 0x158c2b9874b0d82 0x110c38941cb8032) (w 0x2be422a87750296 0xa640068a971082 0x1d0c44482470f76 0x158c2b9874f106e)) (q (w 0x5464742418032 0xa6454b82cd0eea 0x15cc3a788370f76 0x1f0a129c0190ac6) (w 0x1145a383c51766 0xb1422182530b56 0xe3c2b781cb0482 0x1d0c42287bf0052))) (q (q (w 0xb1c3e385630ae6 0x12744e841cb8032 0x11403980fd168e 0xa441a828506a2) (w 0x9061ed839080e7 0xd4416288e700e5 0x15cc3a586c10ade 0x6416387c70ac6)) (q (w 0x222455080290396 0x642b185730e86 0xa641d287ba80e7 0x20d41ce877510ba) (w 0x6400f80268397 0xb1c13b42538f7e 0x9de00c80270ade 0x20dc0e582531ae6))))) (q (q (q (q (w 0x9c2b185730e9e 0x7c13b41cb8032 0x2a043dd8019004e 0x22243df81cb0f86) (w 0x642b185730e86 0xa6406d41cb804e 0x2f44a182950f76 0x233403981cb09b6)) (q (w 0x1d0c3a2868d1112 0xa406b87bf0ae6 0x1ce3e580190ac6 0x35e11d81df05cd) (w 0x8417080710af1 0x36e182812e80e3 0x4b43a7883710ed 0xd941d681dc8397))) (q (q (w 0x77601587bf07e6 0x2d1201cc3610071 0xedc2bc423b95d2 0x56c2ff425382b6) (w 0x6c403283b284ef 0x73450d820502be 0x222434680f10aca 0x1c1c1bd81c880cb)) (q (w 0x3c63a188890e9a 0xe5c2b28c7f0665 0x13d407b820e82bf 0x11942318a250c7a) (w 0x12940c0877481ef 0x37c66d87d515a2 0x61c063882e8363 0x65c1a087750296)))) (q (q (q (w 0x12c41dc81a70952 0x153c26d82910966 0x6c43de85fb0626 0x1d3c311883706ee) (w 0x1d144668b3310a6 0x22240ae85150a0e 0x9c3e583330e86 0x8ca063c3970aca)) (q (w 0xbcc6288387074e 0x31c3df83030b8a 0x146422a846301ee 0x1ad40ae85c10a2a) (w 0x1b7c44488cd10a6 0xccc3a187450e9a 0x1db43e380270f96 0x31e0af83970aca))) (q (q (w 0x31c1af85550f39 0x13400e84670632 0x12a2026c5fb0eea 0xa4c4f484550582) (w 0x35dc063c3970ac6 0x2dc0a340f7872e 0xa6a0d3c33502bf 0x1f0c31380210762)) (q (w 0x93c1e287750f3a 0x115420684a704a2 0x188c42985bd143a 0x1d0c3a787451112) (w 0x69c2b185890d72 0x1f2c28385fb05ce 0xd7c5078027072e 0x69e1bb87bf06fa))))))))) (q (q (q (q (q (q (q (q (w 0xd1a0d8c6b9072d 0x214c2de8a1d07ee 0x6c43a187451112 0x158c2fd82e5044a) (w 0x9c3e583970b12 0xdcc0d341c9871e 0x115434781b0834f 0x16242b185fb0952)) (q (w 0x6c601387cb072e 0x69c0d8840d1405 0x141c3dd81c91656 0x1f2c1cb85fb05ca) (w 0x158c37041a7804e 0xcd20d8c7bf072e 0x16c41ac81c98096 0x83e0c18056840b))) (q (q (w 0x5cc0c182310cad 0x141c08e425f84be 0x128c16e84550a9e 0xa161bb83d90e12) (w 0x3e612d80f900ad 0x17a14ac73d0d5d 0x153a14dc32b008e 0x49412d42b98942)) (q (w 0x76c40a412581fa 0xb1c1498a0f00b2 0x96e1498a6e83b7 0x40215dc1bf0409) (w 0x2dc20584a702f2 0x1b9c2d5822b066a 0x40622183dd0c9a 0xd341ee80a30481)))) (q (q (q (w 0x8a611485e882f3 0x5c402b82810229 0x9f4171417182fa 0x5f60c3824b0472) (w 0x3e40c1823505bd 0x8d605a839e81f3 0x1c0a120c257019d 0x2cc48142c184a2)) (q (w 0x9440bb8227044a 0x89e14884a28167 0x4da162c2231855 0xa5411442dd89b6) (w 0xa5612782a704b2 0x15c11ec23d0685 0xbce149838485c3 0x18641b806105a9))) (q (q (w 0xa3a17ec2db05f9 0x2c943dd432b9906 0x13a4199c3971132 0x34c2bc43398f8e) (w 0x1d5c3df40d38f7e 0xe4c03e821a8683 0x214206859d0466 0x1d401a83791562)) (q (w 0x1d0c3a28831119a 0x12bc0cb87bf0af2 0x34c27184f50682 0x15a01ac0950302) (w 0x9840fa8d3d00fe 0x12ac14882570442 0xd41f38377095a 0xe5c0c08339012a))))) (q (q (q (q (w 0x8d41c940358f3a 0x25438482fc80eb 0xf741c8834d0302 0x1fc14787c680ff) (w 0xf741c882eb00ea 0xd61cb80350f82 0x80c030871703e1 0x1ef401a879d032a)) (q (w 0x32408740358176 0x8441a44061805e 0xd403087ca80ff 0xbc196864c80c3) (w 0x204c276899c810b 0x1840ca8397006a 0x19c06f87be81a7 0x52405b835f1482))) (q (q (w 0x9ac15681cf0726 0xa34283873507ae 0x1f1c27687bd0062 0xbc06481950302) (w 0x1d403f87bc8063 0x34c01887c70f82 0x1840ca83970176 0xc63ce80350792)) (q (w 0x129c1be825705c1 0x1eea01ac095095a 0xce43e540619132 0x1ef418787c1010a) (w 0xcbc13040678062 0xd341d4805e80ff 0x29c1cf88a68193 0x3243ba808f12c6)))) (q (q (q (w 0xd3404a87090f7e 0x99a064c30f0f82 0x20b414984db0572 0x7d408a87bb059e) (w 0x5d40c2822100ae 0x20dc04a80c90296 0x15e43a288530e9e 0x1f0c1c988868193)) (q (w 0x8418c8301033e 0x5d40c2807e81a7 0x34c3df870906ee 0x10bc1b783f707f2) (w 0x2b5469384db09ea 0x1eec2c7882d15a6 0x3241408b230d16 0x1b7c41b88530d6a))) (q (q (w 0x1d0c3a787450e9a 0x1f041a687750af2 0x1f2c04a8523061e 0x1f04042806704c6) (w 0xe5c2b787bd061e 0x13b40d540318062 0x7841e480310f8e 0xc63ce8031072e)) (q (w 0x64202ac0550481 0x10d401684a700f6 0xe7c1e28689066a 0x7e41ae402d80fa) (w 0x2dc03783350382 0x1c241bb813d0322 0x33c0fa826080cf 0x9e2037c37700aa)))))) (q (q (q (q (q (w 0xc0428b407b992a 0x1154130840303ea 0x1f1c037837700aa 0x1efc2dc82eb09b6) (w 0x174c3e188bb140a 0x1f0421583970726 0xe4c2e987be80ab 0x1be21583e7072e)) (q (w 0xe5c02a83930d31 0x1563e0842b00de 0x2ac445d81091761 0x20dc41887bf05e2) (w 0xe042b9874f0e8a 0x1fe1e487c680df 0xe4c3e087c300de 0xf9c30084ac80df))) (q (q (w 0x18a41af8bb10296 0x1b04149826b0a0e 0x1d3c3a5869b106e 0x9c08d89e7191e) (w 0xe5c03787cb0f86 0x1563de803100aa 0x1be17886d50af1 0x1541e8807d1411)) (q (w 0x1bc2b285b880ab 0x1f0421583970f8e 0x15401787cb012a 0x1f0400387750062) (w 0x2b9c13a40558f7a 0xa3c0628bb119da 0x1b143a586c10cfa 0x1a2c5f3874f106e)))) (q (q (q (w 0x1be2b9874510a6 0x2b4c474842d1151 0x1a2c5f386c50f76 0xd63408034810b) (w 0x2163dd853b0109 0xf7411e87370069 0x20dc3a28853010a 0x25403a85730e9e)) (q (w 0xc403a806f0f8e 0xd63de839700aa 0x31621684f51409 0xd5a064cad31151) (w 0x136c581852f016e 0x1b043e5802f0dce 0x8442b982070e96 0x15403a807f071e))) (q (q (w 0xd61cb87bd006a 0x1be1cb8d3100dd 0x20dc42982bd0109 0xe4c2b9874f0e8a) (w 0x1bc3e38095005a 0x1be1cb856f04c6 0x1d3c3e388371651 0x1dd43e5812d004e)) (q (w 0x84585406f80de 0x2dc085806680eb 0x19c344866480cf 0xc2033c3d906ee) (w 0x1ef402a803500de 0x26461240318f3a 0x197201ac4e90856 0x1ef202ac377044e))))) (q (q (q (q (w 0xc2037c031022e 0x2163ba87bd002a 0x139c46682e90541 0x214c2d0858d142a) (w 0x23a43dd40cf89ee 0xc0c19b82d1072a 0x1594184819f0f86 0x1ad404a82130f7e)) (q (w 0x1d343e386df10a6 0x13a427187430e8a 0xc4199812d09b6 0x34e1cb806f071e) (w 0x15942ba80cf0e89 0xe5c037838f01a6 0x44333819a819f 0x13a419586cf0966))) (q (q (w 0x4b43a28853119a 0x1efc19b826a81a7 0x25401680670f86 0x262c14980d30f8e) (w 0x684096874f106e 0x4e40f940678176 0x16843e1894f0ab6 0xb44c586eb1906)) (q (w 0x1b7c41b8853012a 0x1d0c3a787450f8e 0x4b410581fb0412 0x19c27b80bb0396) (w 0x1bc01887bd072e 0xb63e580cf010a 0x1b0416682f30fc5 0x4b43a7874b106e)))) (q (q (q (w 0xbc326832d0416 0x402033c0270f8e 0x20dc1364085805e 0x56405b812d0e9e) (w 0x8ac0428775066a 0x1dd2017c02f0dce 0x19c017801509e6 0xe5c01680270f8e)) (q (w 0xb601887bd00de 0xbe595825104bd 0x71403d815f0205 0xb9c17180b3044a) (w 0x92c0c682510446 0x14bc12b83828063 0xb6a033c1f70462 0x8c4277406f8882))) (q (q (w 0x1ee0c6824b04ae 0x51a042c3130581 0x1f1a03dc24b00f6 0x88c03d4085810a) (w 0x2cac172407b805a 0x7d45304095830e 0x1ee03d87748167 0x1eea067c2230059)) (q (w 0xb403b817d0352 0x1f1a03bc07b032a 0x33c016807707a6 0x1e74016807b0062) (w 0x19a018c7cb0eea 0x96403c40678496 0x1b04033882d0f76 0x15e43a2874b10a6))))))) (q (q (q (q (q (q (w 0xb412584e90446 0x92c5304067872e 0x1efc1ec806e80ef 0x1f0403b8337066a) (w 0x20c43e387c3036e 0xe4c05b85770e8a 0x95c118809500fa 0x1da037c24b0446)) (q (w 0x1bc35787c703ea 0xb41cb803100ce 0x784016824b028e 0xc63e5879d072e) (w 0xc2033c5670161 0xcfa018c02d058a 0x1be12582570932 0x1bc03bcb030b65))) (q (q (w 0x88c0af814718be 0x1be016824b0062 0x1e743e380670f85 0x88c53d806f072e) (w 0xc4013802d0496 0x33c122802d049e 0xb40028396805b 0x3f419a40318f7a)) (q (w 0xa040b882730536 0x2e2033c0a3192a 0x4cc38f81110016 0x2f7c63981fd1152) (w 0x2be45f3832705aa 0x1eea005c42502c2 0x214c00580670156 0x1d3c3a288370cc2)))) (q (q (q (w 0xb41cb81e10af2 0x1f2c3de80310eea 0x55c544400b8f3a 0x185c01a815102da) (w 0x20c43a786230132 0x12543a28853064e 0x56c2bc874d0e0e 0xa942584035884a)) (q (w 0x19e22b8495064e 0x1a2c6398ad50191 0xe243dd8b2317d2 0x1d14429883703c2) (w 0xb41cb85790e9e 0xe5a037c00b0f7a 0x1ef4037802d04d2 0x2e3ce87cb0016))) (q (q (w 0x16bc2d8804b1349 0xe3c018406f865a 0x1e60df87c88063 0xcd43df83e10731) (w 0x15cc3a586c113f2 0x20d4051839d0726 0x136c03c87c70422 0x1142d885b503a6)) (q (w 0x1dd4016832d106a 0xb4108895680f3 0x2f40e9838a80f7 0xe5c03d807d8f8e) (w 0xc43e087bd00f2 0xe4c30e40318016 0x250c051839d0186 0x1f1c0e985ad0eea))))) (q (q (q (q (w 0xe5c00288350c86 0x6543de800b005a 0x255c1cb40798062 0xc4101802d00f2) (w 0x2b641cb40318f7a 0x1f0203cc031005a 0x1e43de800700fa 0x1b32003c0310016)) (q (w 0x1c1c0ab8aa300a6 0x1d343118831119a 0x56c2bc874f0e8a 0x1c3c17a841f0c2e) (w 0x26a2005c1950132 0xe5c00387bd02ce 0x1e3ce802d0062 0x2fba018c7bd01ca))) (q (q (w 0x1084208858b129a 0x9a419940798e8a 0xb401884e9072e 0x1ca4143407b8f7a) (w 0x7643368c730d76 0x1594167868b17d2 0x1d14422883710a6 0x1f2409687430e9e)) (q (w 0x1c0d0807b0056 0x1ef4018802d02ce 0x7445440318f96 0x46410e81d480f7) (w 0xcb415d407d81f6 0x93410f89d08157 0x23c4b280a700fa 0x233425882eb12a6)))) (q (q (q (w 0x136c2bc83350e8a 0x1dd42da85b102ce 0xcb41888835008a 0x1c05580150f92) (w 0x1f63de802d0062 0x16c08880970079 0x16e361841301e6 0xbe4057830d03b9)) (q (w 0x2a9419a82eb0022 0x1bf402d84dd0962 0x18d431e86a50c62 0x23c440881e50c26) (w 0x9c43dd8af90a76 0x20dc3ba838f008a 0x1d14466874f0cc2 0x4b43a687071036))) (q (q (w 0x14b2022c00502c2 0xbe41b28a5f01de 0x13742588aa50022 0x18f4352863100b6) (w 0xa4c14b86130c6a 0x204416787bb0402 0x206c02285ab11e2 0x198446687070d82)) (q (w 0x1d143a6874b106e 0xe3c3ba812d0e9e 0xe5c00a8161000a 0xc4003802d00fa) (w 0x74c03740118f7a 0x1ac1d940458f8e 0x23ac29d81e50432 0x1eec41b840d1082)))))) (q (q (q (q (q (w 0x25ac123874f0b5a 0x5841cb80050aca 0x1f1c05e81d3008a 0xb401887bd0022) (w 0x1ef2008c0070342 0x1160038031802a 0x16e3ba816701fd 0x252c502819900f1)) (q (w 0xc342b281af12d6 0x13dc002838f00b6 0x1ef4022805b8f96 0x1be008802d072e) (w 0x183203cc015000d 0x13ec0458865063a 0xb540fd82090e32 0x20dc31188cd15aa))) (q (q (w 0x59c096874f0e8a 0x16b426d87750f76 0x1441a81d306a2 0x1d3c31180be80fb) (w 0x58c01283448117 0xb4c3f181ef0116 0xd8c41b86230d82 0x1d3c3a5836506d2)) (q (w 0x1dd40b3812d06ea 0x1f43e384ed0416 0x1c0d08005071e 0xb4022806f0022) (w 0xbea012c7bd072e 0x244683812709b6 0x10c09c823d00ae 0x7c07f894f0252)))) (q (q (q (w 0x188c466870707d2 0x1d143a68265106e 0x41c0fd82090e9e 0x1dd41a581cb025a) (w 0x1c3e381d300f2 0xe3c012801102c2 0x160168397000a 0x26b4002801500b5)) (q (w 0x44003802d072e 0xf52002c7bd004a 0x354002400789ee 0x35c1e780568023) (w 0x2cc12882230312 0x5600287c703be 0xe5c00a84ed062d 0x12c4a140118022))) (q (q (w 0x1e7200ac5b10b5e 0x5200fc005058a 0xbfa012c1c70516 0x11620f809904f6) (w 0x1f041658a230669 0x940ad8b45008a 0x13e427286231062 0x6ac3a7874509b6)) (q (w 0x1dd432185710f8e 0xb40e3801f0342 0xe5c2b28011000a 0x93c39e80f88023) (w 0x1eec3ce827d0472 0x6bc00387dd032a 0xe5c2b280110f96 0x12003c005005a))))) (q (q (q (q (w 0x1c052401184a2 0x812012c005038e 0x140e380071656 0x115413b404b8f96) (w 0x71c20f8775028e 0x12c012802d000a 0x963e587c1072e 0x140e38c5f07d5)) (q (w 0x9601287cb000e 0x8c2008c0110ee9 0x88c025c2df1456 0x1f0a02dcb2b02fe) (w 0x1d6c43f89e712ee 0x964675406f93b6 0x16c111806f0f76 0xb41cb80110eea))) (q (q (w 0x460128007000a 0x5cc0c180b300ad 0x88c0ef831305ca 0x267202bcb2b0f8e) (w 0x1a7c258405b89d2 0x122c0a2806f8c6a 0x20c1bf407982ca 0x7a40f7823f04de)) (q (w 0x7fc286852f105e 0x16c0cb807900de 0x1d3c31187430d1a 0x12ec22b88cd0386) (w 0x167c060874b0d82 0x1d1442984e90b1e 0xf1c1c9405b8af2 0x23c04383a30466)))) (q (q (q (w 0x181c11f80a912ca 0x26740cb84b105d6 0x167c206805b02a6 0x70c3a1858f0182) (w 0x15e43a28853119a 0x1f043df806109d2 0x13a42bc87450386 0xd3a02dc39700ae)) (q (w 0x54c03a40618a12 0x1842bc874f0c46 0xd9404082ef0a5a 0x115c111805b00e2) (w 0x1d143a588530d82 0x15c274801f0af2 0xe5c0088007000a 0x51a003c02d004a))) (q (q (w 0x2724033405783be 0x115402b87c709d2 0x23344298707178a 0xd42bc87450e9a) (w 0x10940ad801f0476 0xb40088397000e 0x30f2002c025000a 0x196c01e810d0112)) (q (w 0x13d41b686c90c62 0x29444b282b700ce 0x1d3c330862312e6 0x214c474823b119a) (w 0x56c43084250e8a 0x15e43a6870705b2 0x462fc86ac800f 0x7e14585f102ed)))))))) (q (q (q (q (q (q (w 0x141c2468b4d025d 0x13242a9854b06be 0x136c27c87bf0756 0x17c44ce8a5b00a6) (w 0x1d144668743108a 0x9c2b8874d0e0e 0x9611b80050ac6 0xde2016c4f90b0d)) (q (w 0x26fc26d84e50756 0x6d201ac19905e2 0x1efc228824f02e6 0x23344188025006a) (w 0x158c2b88745005a 0xe5c013834b0f82 0x1f1c3e585f10516 0x9600280730f7a))) (q (q (w 0x20ba01ac01f0f79 0x1464431403d8b26 0xdec0788a1b08ba 0x1d0c4448845007a) (w 0x264400d874d0e0e 0x136c1d580350eea 0x2d0c39f877f14b6 0xb4012879d032a)) (q (w 0x1d1433e8831119a 0xd2c3e085710e9e 0x1ef414580270be2 0xe5c2b180730f96) (w 0x1b200dc7c7000a 0x760b2801d06ce 0x9627b88270009 0x2b7a00dc3970036)))) (q (q (q (w 0x107c4a688a90012 0x1d3438380650826 0x2b143a7867d039a 0x158c2b987431112) (w 0x1f0460b87c28013 0xc340e886930612 0x1eec09884f90012 0x9fc0ca873f1686)) (q (w 0x35412881770f3a 0x1d1446685f10036 0x1f1c3e585630ae6 0xe5c00280730f7a) (w 0x8dc51487be8013 0x1403987bd049e 0xa240468964805b 0x184400982330c6e))) (q (q (w 0x4e2b987430d7a 0x1a4c009851500a1 0x165401681d10072 0x1d0c1278c6d0f76) (w 0x1c1c0ad8c230e96 0x1ef42b185730e9a 0x32a009c00500e6 0x253401089730492)) (q (w 0x8ec27c81310d7a 0x6ac0ca800b1686 0x56c61180130f3a 0x233438380090eea) (w 0x1d3c3a2874d0c46 0x1f1c00d85630ae6 0xe5c1908397000a 0x9c1a94009800a))))) (q (q (q (q (w 0xe5c00487c7000a 0x16442308aaa8013 0x1a9c35586bb0c7a 0x66410683068017) (w 0x1cc3de40138962 0x4fc002401b800a 0x19b42fa40278012 0x2b1456083290c26)) (q (w 0x1d2c42288890d82 0x31b43dd86b90e86 0xe5c2b184ed0f3a 0x12e400d8009000a) (w 0x30da016c009000a 0x240028a6f03d6 0x12c417a86bd0cda 0x20c446680270c7e))) (q (q (w 0x1d143a588451112 0xa2c35c80990e86 0x3540bd87bb0eea 0x241cb84ed18da) (w 0x1cc3de87cb005a 0x14b2013c79d000a 0x143c4ce852f0026 0x1b043a288cd09da)) (q (w 0x158c00485710e96 0xb40138005072e 0x4e00280090972 0x15dc3a586c1178d) (w 0x141cb856309da 0x13b408940278012 0x2400283970ac6 0x229c3028254805b)))) (q (q (q (w 0x354127817b0516 0x9c01687c10886 0x1cc00987bd0f96 0x6b4365402d800a) (w 0x9c016879d032a 0x241cb85630026 0x941cb4009800a 0xc540e440098012)) (q (w 0x8a409d820e8027 0x75a012c73d1206 0x1ef43e58c5f017a 0x26400a40278012) (w 0x17c4206839b0eea 0xbc40048c5f045e 0x158c2bb87451062 0x1ec40134015800a))) (q (q (w 0xa43ce87c70012 0x2c740024027800a 0x1284173402d872e 0x170428382930242) (w 0xef404f8455023a 0x1d0c44485fb078a 0xc2400285630ae2 0x16ec0268a24806b)) (q (w 0x6c418f850703da 0xd43e183030286 0x1a2c26d86bb0dee 0x2cac062882b17ce) (w 0x8c2c48701049e 0x1ad43a288530f7e 0x158c00485710e9a 0xd603f87c7000a)))))) (q (q (w 0x141c22a88ad0b79 0x4dc1dd805509b6 0x16242b1803507b2 0x24011800500fe) (w 0xac3e487c70bf6 0x103444480c6806b 0x16242b889f30e86 0x35401a40398bf6)) (w 0x1ef458787ba806b 0x3d8ac6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,198180376320032772),(2,126),(3,20771641883029240716545304577920147476),(4,45),(5,7748690119768194914471415652925456),(6,1720444882952659003),(7,945875655210699975297744576548),(8,136903493427296),(9,16980353052),(10,76473450290547122391130185),(12,8523808833),(13,1572988),(14,126940790056675525752135692),(15,1139543209829146652),(17,132503030800428),(18,477902286077406527008381698076),(19,116556554960936),(20,14228119617),(21,249),(22,8389402709),(23,1153027617746944028),(24,12886286489),(25,66498742336049359281422377),(26,959372834844311648),(27,7951650457211626985303467270848604),(28,4888538617067328145685409044545632),(29,121510733455388),(30,864793391560335392),(32,79724055724060),(33,1261042532360593428),(34,841831266827329572655901908996),(35,112709404557340),(36,121504357154844),(37,58337681405931763063267372),(39,7139685508374107316208942012792862),(46,14093884494345342296155),(47,8117414157133011845148),(52,4686017992406055215189),(57,8523841601),(59,9445872497405925490732),(61,262470491963675834702476025865),(63,8322416736),(66,7121298980501243822124),(74,77378373754329411734568988),(78,32040039520042627878887452),(80,25995004309842293988433924),(81,117108257234972),(82,1153060605781024812),(86,14094172729670303137886),(98,563016481794269213),(102,911208497890863509114091372561),(104,65289927255440468283965553),(106,12953395353),(108,3911115109378558328871),(109,13209336996782397898824),(110,563016481458790429),(112,8117540284307367256097),(113,103367511445549188005748767),(115,4686036006804564705367),(116,12885942392),(117,10268188712),(118,77380144655278989422886956),(120,513166913285954447790860493264719656353864),(122,8377546374806547315988988820791321),(123,5192893612131804564115552484696160),(142,572024231006421086),(143,6936696432327499284508),(145,14020088495455804211204),(146,544759813095481213899837374492),(150,376),(151,196820702445638),(154,1531277205324800020),(160,76472675630912355271278620),(170,477431044229341202),(171,10330361344806667583505),(174,14093884498194169970750),(177,1261042532360593416),(180,196820702445606),(181,19344510362924130330935312),(182,1531292598890307604),(183,66498742336049359281397801),(187,1153054008711544985),(188,64382679438873188518068252),(189,1139516821214666848),(191,106113677860892),(192,88520954478620),(195,106113677393948),(197,69823350833184),(198,106113677860960),(199,12987079838376353210385),(201,1612450302727340072),(209,66527836168265),(210,7464206541842138036332607115165726),(211,40047841396336657837427428356791459936),(217,38388006936200202542194717),(220,999917329072070806),(221,15237582624165481603094),(222,12953518097),(224,119861063262405),(234,103365905317932),(235,129754989985836),(237,285878491424030504708570742755123117729787366359662616),(243,14093884494345543704638),(266,9335115471768325161056),(267,19344621101943065130811408),(276,7121298999746523037740),(278,869297543158374444),(279,1139543211641413676),(297,38387859321730061236936729),(300,106115557187628),(301,1720480069539733563),(302,1139516821147426860),(304,77380144857966262831267884),(317,1531274456545337363),(320,103916398542876),(321,4612231018859995815965),(322,2854823456830320079986384629478226002566914144),(328,132507057758304),(330,869297543761887276),(337,2361467000100271407120),(340,106115691405456),(343,14228652159),(345,596753900056949740349598933088),(346,9445818439364909465644),(351,9482761497348355907681),(353,633898146602478984690291040352),(356,14093884495994810753071),(360,465560778689257805105562286708346812153884),(363,77380144776890471200989280),(364,12987070831176628543513),(366,8892235973167319720032),(374,103365905063980),(393,132504104607788),(402,4686017992406055182395),(403,208915598762076),(406,139100904849436),(408,222658218901580),(413,72844901930780604878290988),(421,1153060609002741948),(422,121510329843740),(429,196820500733999),(439,33853465088905123471802384),(440,10330613570575056158737),(441,132505178579040),(443,132505178546272),(445,945892580172179116144766713887),(446,132505178087520),(454,136352327786616),(459,120),(468,990909029432852621),(474,4686017983609626558496),(476,4686036011204020633692),(482,119311441764448),(486,119311441666144),(492,119311307448416),(494,119311307055200),(497,626472621396650713031063117868),(535,32040076413534074370097180),(545,139103053717600),(566,122610245099616),(618,218256145448999),(642,106395802739669487302393873),(656,14093884498192558989374),(673,1878051627853226004),(680,1585320401456996369),(688,15385134061505196023827),(757,12101424440460527738897),(761,141304224292960),(765,141303418986592),(772,213862125879372),(773,26373931012),(775,207182076741550084),(776,220459195646028),(778,27447672836),(785,3547417),(786,12987070831176427577376),(794,215507366297616),(804,3252503),(830,3547433),(837,25502392427),(841,6788973842804754800713),(852,3252551),(858,3514697),(860,25233973369),(862,217710416576588),(864,3481969),(866,1441187617638162449),(872,72845197015620544632070284),(879,3383639),(896,1085473625686220896),(899,3514721),(937,34156065550755547924774942),(955,1711436583582261277),(959,195718774333445),(960,118210453528729),(962,229253878980613),(1004,7464241205069268362948917802024976),(1037,12987016787980898795549),(1043,69827377963116),(1046,208915598770235),(1047,477431043624943620),(1048,3416405),(1050,16980353237),(1051,3547457),(1056,545000430460452896),(1058,3383655),(1065,3416445),(1087,3449209),(1092,3383679),(1094,14093884494344469831742),(1100,12549718044),(1108,3911115109377417396240),(1120,12544222866020157857812),(1126,3416421),(1172,12617998511),(1173,1657394489444892752),(1179,1324083581831913481),(1180,208915733127276),(1183,387326062171930628),(1184,14093884491595690729534),(1190,32039855012065095822385156),(1201,4464440851152175808532),(1202,544953148775776276),(1208,10330505466592283009044),(1211,118210252177561),(1220,114852638899387776645709840),(1229,544986138285875220),(1230,8121057316),(1232,185270796533776),(1247,195720318197833),(1248,1531291499445788692),(1257,139102986403949),(1261,1711436584387567645),(1267,25233924183),(1268,14093884498194169839678),(1273,563017031751745628),(1274,69827377963100),(1287,12953575568),(1291,121504558719097),(1294,208915733127260),(1302,572025880273846364),(1321,38387305919409498479771664),(1359,1657394489444884528),(1362,195720653922340),(1371,217710886494298),(1376,14093884494345543311407),(1378,14093884494344469569567),(1390,1441221704109383721),(1399,1441205211434975257),(1400,693330445517260283031622664200),(1405,12987016787981905403921),(1409,139104127500332),(1410,4464494889400304607251),(1411,1333091880732401669),(1412,8458453136261180555422734139768855),(1423,911232072460877353597398229029),(1425,1441187617638129681),(1429,106115556016156),(1442,10330361346456203501573),(1446,38387305919409498479984711),(1457,12101424440460393652249),(1473,1153060607526346940),(1507,13577375657532561563721),(1509,38387564236874176417480720),(1512,38387305887873854989656080),(1519,1441205211434917905),(1523,208915598630941),(1547,118211795796121),(1550,69827377963121),(1553,12987079838376621506589),(1563,196821105123366),(1569,1720444884831707183),(1572,12953542840),(1583,139101174472748),(1585,106115556581485),(1590,12953542825),(1595,84635064150056186893508616),(1597,10330613552982870114321),(1598,14093884496544902397999),(1613,572025880273887324),(1615,15237983500609625473137),(1630,572025880273756189),(1645,208922041376893),(1653,12953551035),(1681,1261090910939324424),(1714,1441221706257014815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2295114 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x62c5e8806b0bd5 0x214c42080c517ce 0x15c43a686b50e8a 0x1360ac80050ac6) (w 0x1463dd82990f79 0x2f9c03d4053800a 0x188c0ac80c50196 0x15c43a288530e9e)) (q (w 0xcd402381d480ab 0x1efc14e80550502 0x1dd42b180090f7a 0x31f428a8053000a) (w 0x1154236811d13d2 0xf141e083bd014e 0x1d0c44483090b12 0x14e00285630ae2))) (q (q (w 0x145402682d113e5 0x1ef43df83030346 0x1d3435a86df0b12 0x142b185710e86) (w 0x1dd41c780530f86 0x1fc00487c70046 0x1401a802b071a 0xf4070800c809b)) (q (w 0x141c06d400d8f76 0x136c35e854d0d52 0x24e45f3868b018a 0x3444c80050ac6) (w 0x2114444885319b6 0x1ef409687430e8a 0xc3400280090046 0xeb426483d906ee)))) (q (q (q (w 0x16f423180d880a7 0x1534283815d0982 0x12c426d84e309ea 0xbac4228889119a) (w 0x15c419187430e8a 0x142b185890616 0x8c03f80530f86 0xd4015838d0012)) (q (w 0x13241ec8377000a 0xc2011c7c7009a 0x5e2011c023006a 0x8c3ce40318302) (w 0x283c15982d68047 0x8c60e8004806b 0x1ef400887c8809b 0x2e0c03b4011809a))) (q (q (w 0x1f2c62f85f30886 0x14e2f985b0809b 0x1ef4026c0090099 0x307400c40118022) (w 0x8c002801100e6 0xa9c494833a8023 0x2c7c4ce401984b2 0x211436080050a1e)) (q (w 0x8e35c87430e96 0x134008805589d2 0x12bc18d4057800a 0x153c454835f001e) (w 0x136c27184f517ce 0x3b441387bb034e 0x1d3c33e87431112 0x1d3435a874510a6))))) (q (q (q (q (w 0xc4c00880050d72 0x4ac01c85fb0012 0x25c44b181570296 0x1ae43a786230ac6) (w 0x3e0088021000a 0x25c5f380c50245 0x1f1c3df800f0122 0x1ae43a288530ac6)) (q (w 0x15c0268775000a 0x17ec07b82e4801f 0xd340c387c70626 0xe600480051656) (w 0x285c26d828503ad 0x214c00c87bb105a 0xc4c2fd86b90e8a 0x142c480090f8e))) (q (q (w 0x13402b8039001e 0x17ec01a400f872e 0x63412887c7010a 0x15c004800f07ba) (w 0x6615480ec801f 0x6c007c00f072d 0x13a401180048037 0x572011c0110036)) (q (w 0xd62b1829f0a32 0x22a40d9814f1081 0x1b145f380050ac6 0x138c41b885315ba) (w 0x209c062874f0e8a 0x142b187bd0ae6 0xe600d8011001e 0x1efa026c00f0f79)))) (q (q (q (w 0xd7417581c116c6 0xdbc19a804706e6 0xfd41fb8521053a 0x2c8c26d84f5085e) (w 0x209c56e8a1d0d16 0x1d0c444834d0012 0x1d14429874f106e 0x158c2b9874d0d6a)) (q (w 0x8c3e380050eea 0xe400d804d071e 0xddc00640118022 0x1d0c44480311132) (w 0x142b1804d0ae6 0xd3400887c707ba 0x8c00780090072 0xf404e8520801b))) (q (q (w 0x287434584f500a2 0x214c0068281104e 0x15cc3a187451112 0x158c00d8039009a) (w 0x3c1c78009000a 0x36002800f01d2 0x10c58281e7105d 0x3e04c8563029a)) (q (w 0x4600682af0009 0x29200dc16d105d 0x4400487cb0be6 0x57428382608047) (w 0x6414982ab06fa 0x1f1c3dd85fb01da 0x136c44488530eee 0x1ae451687430e8a)))))) (q (q (q (q (q (w 0x442b1800901ba 0x634011842b000a 0x317c02940198022 0x8e00880090ff2) (w 0x136c3e58c630429 0x233401189bf0063 0x4400286b90e8a 0x317c0bd879c8047)) (q (w 0xe600480110f96 0x2682011c02300fd 0x14b4297836b03fe 0x44018800f1796) (w 0x1b043c287431112 0x1d3c31181570e96 0x158c01c85710e8a 0x643ba8099000a))) (q (q (w 0x8c1868429082e 0x327a007c07f081a 0x1d0c3df87c3079a 0xe6c17889c11336) (w 0x1d144188099001e 0x1dd400285630ae2 0x150a007c07f0032 0x1dd43df87450132)) (q (w 0x8e21580050d72 0x8c51682dd0f39 0x3743e3842b000a 0x8e0088019001e) (w 0x1dd413d80990035 0x13d441888cd0efe 0x15c4516874509c6 0x10ac00280190ac6)))) (q (q (q (w 0x1f02007c023001e 0x2c0a007c00f001a 0x2cac3e58215024a 0x96c3dd4019830e) (w 0x245958229052a 0x1e74002800f030e 0x1435c87431112 0x1f1c380879c8037)) (q (w 0x3c0048b2b0036 0x124019401b8022 0x6c0078187001a 0x8c02480188047) (w 0xba00cc00f0012 0x3c00487cb0be6 0x17ec01740198032 0x1402a80188047))) (q (q (w 0xb0c0ae40318036 0xc4c2fd80950526 0x340b787c70522 0x3c0c380090ac6) (w 0x6c35c87431112 0x360188019000a 0xc400680230f8d 0xad2006c009001e)) (q (w 0x3c0c380090bf6 0x4400680310f8e 0x1e043dd400d872e 0xb4006400f8f86) (w 0x660ed804a8023 0x6e5528155096d 0x1d3438380690031 0x1eec5628ac11656))))) (q (q (q (q (w 0x24128817f045a 0x342b887431112 0x1dd400283970ac6 0x141c780290f7a) (w 0x8e00887ca8033 0x2bec418827b0c1d 0x1e143a68707083e 0x22245628ac10e8a)) (q (w 0x158c00685710e86 0x9743dd8005072e 0x1ef400c80090046 0x1dd4002838f0052) (w 0x6406a879c8033 0x141c780290f7a 0x1d0c07a80198eea 0x1d3c311874b0d82))) (q (q (w 0xe5c2b1800d0ae2 0x33ac3dd402d800a 0x6a019cb2b0063 0x158c2b88745119a) (w 0x14006839700d2 0x24c00180190126 0xb400480190136 0x2410b87d88007)) (q (w 0x1d2c360838f0052 0x2b145608069005a 0x342b887431112 0x6e00283970ac6) (w 0x2adc22e86491611 0x594066849312ca 0xc09a801b06d2 0x1d14418874f0c46)))) (q (q (q (w 0x1d2c360874d0e0e 0x2b142ca80690032 0x1d0c44480090066 0xe5c2b1800d0ae2) (w 0x2a7c0224003800a 0x2f2c2df82a303ca 0x206c17b837b0036 0x2644608afb1382)) (q (w 0x1a4001841f02b6 0x1d0c444838f0052 0x1d3438387451062 0x342b8874b0d82) (w 0x6400283970ac6 0xe002838f055e 0x7c3ba40198f8e 0x67431a40198032))) (q (q (w 0x24fc1828c7b0986 0x182c01b86ab08ba 0x2b1420685610c2a 0xc411780150b2a) (w 0x6405d87850f8e 0x222442287450046 0x1c1c3a786230e86 0xc01385710e9a)) (q (w 0x158c006838f0022 0x245958005072e 0x2594230893e802b 0x56c04c8253091e) (w 0x317c2f881770eea 0x9ec3c287c70046 0x20c40048015083e 0x15c43a687070e8a))))))) (q (q (q (q (q (q (w 0xe3c0088003004e 0x141cb8563001a 0x141c780290f7a 0x464fa80048007) (w 0x1f0200acc9b0009 0xf840a040198006 0x28c02f83a9106a 0x20d40048b2b02fe)) (q (w 0x47c01d81048037 0x283c158804100be 0x7e15f831305be 0x5ac28a862514a5) (w 0xd4562815d13d2 0x1d0c3a688890e0e 0x10436887ef0aee 0xb7c1498a0f00b2))) (q (q (w 0xe5c2b782bf0626 0xc00688030fa6 0x142b48b2b058e 0x5fc116802f04a2) (w 0x28c00f40238012 0x94411680230056 0x34002802f02fe 0x7e3ba80091656)) (q (w 0x7c3ba801b0031 0x2cac15380248037 0x2d340c9401f849e 0x90c05383710a0a) (w 0xcc402c866f141e 0x1d0c422824f1152 0x1d34383874f0c46 0x158c00d800d0ae2)))) (q (q (q (w 0x214c3454023800a 0x10442108022804b 0x1eec0128035158a 0x1d0c4448009003e) (w 0x343ce85710e8a 0x8a2011c0050ac6 0x223424782930296 0x34004800508b2)) (q (w 0xa40de88a88053 0x9401183b909ea 0x7c3dd8ac5006a 0x1d143a688890e0e) (w 0x1e7412785710e86 0x1400685631656 0x5c578401f8012 0x24dc69140018002))) (q (q (w 0x130c0dc84b7033a 0xc5a687bf05f2 0x1d3c3118743108a 0x158c2b88745119a) (w 0x3422e87c308aa 0x2840654023800a 0x4011802112e2 0xcc432586a10cde)) (q (w 0x188c00186110c12 0x11742b185710e9e 0x6002800d08c2 0x158c2b880250e89) (w 0x121c0004023800a 0x58c0274001801a 0x188c0048017160e 0x1d34383874f0cfa))))) (q (q (q (q (w 0x142b1800d0ae2 0x2417684b0802f 0x22a42a8801c804b 0x944a6802102c6) (w 0x27a463e8017007e 0x8c304862f0002 0x2cac00184110842 0x2334444887f0b12)) (q (w 0xc4c3a687070e8a 0x188c16380f50f8e 0x1d0c3a586c10e9e 0x3400285630ae2) (w 0x7c00880090036 0xe5c3e580030f82 0x1f1c41a822e8003 0x462cd8009004e))) (q (q (w 0xd8c1b481e30015 0x2f1c495852f060a 0x5a409785b509b6 0x158c006850f00ba) (w 0x274c0d2400b800a 0x6ec1d780e306b6 0x4bc005845d1282 0x1b7c59582c70a1e)) (q (w 0x1b043a18889108a 0x158c41a85710e96 0x2400680010022 0x3d43e3400b800a) (w 0x188c360800b002f 0x15c43a1874f0e96 0x40048835045e 0x6c00680050ac6)))) (q (q (q (w 0x69426a8ab68017 0xb2461b850f00ba 0x211444486c1158a 0x15c43e987430e96) (w 0x2400887a118da 0x142b18001058e 0x46001800b001a 0x3d43ff8013045d)) (q (w 0x1d3c3a586230d82 0x2c00885710e86 0x3400480050ac6 0xe5c000801b0006) (w 0x1403987ea8003 0x4600087bc8017 0x2b745ef8d651311 0x31da009c00d000a))) (q (q (w 0x26243248063031e 0x104435e8aef1aca 0x20dc0b384f509c6 0x1d14429874f0c46) (w 0x158c2ba874d0e0e 0x310c50e800d000a 0x1d0c3a2888910a6 0x16242b187750aea)) (q (w 0x40058011000a 0x4a00dc01101d6 0x1d3c3a2883710a6 0x158c008801b0ae6) (w 0x209c000800b000a 0x2e000800b000a 0x2c196883507c5 0x3400480050ade)))))) (q (q (q (q (w 0x3a400180010f82 0x20ba000c0050002 0x1c5a28c230122 0x54001800902b6) (w 0x1c1c3a78623084a 0x42b185710e9a 0xd2a003c00d000a 0x31243dd400b8be2)) (q (w 0x1f2c3ce8283049e 0x1400680010ac6 0xc9c19e80068023 0x421282d90772) (w 0x1c1c3a288530ac6 0x1400686b90e9a 0x1e3ba87cb0022 0x16d43a9840d0769))) (q (q (w 0x143c0d284db09ba 0x1f1c3dd8ac50592 0x158c3ce800b18da 0x1d0c444800718be) (w 0x1c1c611874b0d82 0x56c00286b90e9a 0x3400487750002 0x317c00580168023)) (q (w 0x1d2c36087430012 0x1435c874f0c46 0x1c3ba8011001a 0xe00187c10f7a) (w 0x1d5444480ad12ed 0x3c1df89db08aa 0x41d683cb016a 0x94400680050ac6)))) (q (q (w 0x138c27a80f0800f 0x279c34983b901ce 0x109400387c308ba 0x142b180010b12) (w 0x305a003c251001a 0x141e580b501a2 0x3c19287c2801f 0x2c3dd87c70b2a)) (q (w 0x1c3e58c5f04ba 0xc004800d000a 0x1ca001c0190f7a 0x340028001197a) (w 0x3970006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h30 h44 h50 h52 h58 h64 h81 h90 h91 h105 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4029 u26 26) u90 90) u115 115)
  have good : Claims4 f s2295114 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4137,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1191,(R u37 Z2291 37),Z3314⟩,⟨(R u1 Z389 1),Z1534,(R Z2434 u103 103),Z3524⟩,⟨(R (R Z646 u69 69) u73 73),Z1765,Z2795,Z3759⟩,⟨Z797,(R u57 Z2067 57),(R (R Z3101 u122 122) u123 123),Z3957⟩⟩,⟨⟨Z161,Z1212,Z2343,Z3338⟩,⟨(R Z465 u26 26),Z1569,Z2470,Z3632⟩,⟨Z700,Z1854,(R (R (R Z2858 u103 103) u115 115) u117 117),Z3791⟩,⟨Z970,(R (R Z2164 u105 105) u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3990⟩⟩,⟨⟨Z287,(R u91 Z1373 91),Z2366,Z3397⟩,⟨Z557,Z1595,(R (R u51 (R Z2616 u49 49) 51) u52 52),Z3668⟩,⟨(R u71 Z745 71),(R u37 Z1910 37),Z2896,Z3854⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R Z2220 u105 105) u123 123),(R Z3234 u64 64),(R (R Z4025 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z339 7),Z1440,Z2392,Z3458⟩,⟨Z591,Z1654,Z2757,Z3718⟩,⟨Z774,Z2022,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3879⟩,⟨Z1129,Z2264,Z3297,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4144,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1196,(R u101 Z2317 101),Z3318⟩,⟨(R u1 Z398 1),Z1541,Z2444,Z3545⟩,⟨Z665,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R u51 Z2807 51),Z3763⟩,⟨Z801,(R u57 Z2080 57),(R u57 Z3106 57),Z3961⟩⟩,⟨⟨Z185,Z1219,Z2347,Z3352⟩,⟨Z494,Z1581,Z2485,Z3645⟩,⟨Z705,Z1868,Z2869,Z3820⟩,⟨Z982,(R (R Z2168 u105 105) u122 122),Z3198,Z3996⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2370,Z3425⟩,⟨(R (R Z570 u28 28) u44 44),Z1614,Z2692,Z3690⟩,⟨(R u71 Z751 71),(R u37 Z1915 37),Z2906,Z3861⟩,⟨Z1088,Z2252,Z3257,(R (R Z4031 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1469 u30 30),(R Z2406 u39 39),Z3495⟩,⟨Z596,Z1658,(R u50 Z2764 50),Z3724⟩,⟨Z778,Z2031,(R u57 (R u51 Z3010 51) 57),Z3883⟩,⟨(R u7 Z1145 7),Z2268,Z3301,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4162,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1200,Z2332,Z3324⟩,⟨Z441,(R Z1551 u90 90),(R Z2459 u64 64),Z3613⟩,⟨(R Z676 u30 30),Z1822,(R u51 Z2813 51),Z3778⟩,⟨Z805,Z2126,(R u57 Z3116 57),Z3972⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1223,Z2353,Z3373⟩,⟨(R (R Z519 u3 3) u27 27),(R u91 Z1585 91),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3654⟩,⟨(R u7 Z716 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2882 u52 52),Z3826⟩,⟨(R (R Z996 u28 28) u52 52),Z2188,(R (R Z3207 u122 122) u125 125),Z4002⟩⟩,⟨⟨(R u71 Z320 71),(R u91 Z1426 91),Z2374,Z3433⟩,⟨Z575,(R (R Z1630 u30 30) u64 64),(R (R Z2697 u114 114) u115 115),Z3704⟩,⟨Z764,(R u101 Z1934 101),Z2910,Z3866⟩,⟨(R Z1098 u30 30),Z2256,(R Z3262 u123 123),Z4053⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z1495 u85 85) u89 89) u125 125),Z2412,Z3506⟩,⟨Z602,(R u50 Z1726 50),Z2768,Z3742⟩,⟨Z785,Z2048,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3939⟩,⟨Z1151,Z2273,Z3305,Z4106⟩⟩⟩,⟨⟨⟨Z156,Z1205,Z2339,Z3331⟩,⟨Z453,Z1557,Z2465,Z3617⟩,⟨Z683,(R (R Z1843 u44 44) u52 52),(R u51 Z2824 51),Z3784⟩,⟨(R u50 Z883 50),(R (R Z2141 u44 44) u58 58),(R u57 Z3124 57),Z3978⟩⟩,⟨⟨Z267,Z1227,Z2359,Z3386⟩,⟨(R (R Z541 u67 67) u73 73),(R u91 Z1590 91),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3661⟩,⟨(R u7 Z725 7),(R u37 Z1906 37),Z2886,Z3830⟩,⟨(R Z1021 u83 83),(R Z2195 u44 44),Z3230,Z4014⟩⟩,⟨⟨Z334,(R u91 Z1430 91),Z2385,Z3439⟩,⟨Z581,Z1636,(R Z2722 u49 49),Z3712⟩,⟨Z770,(R u101 Z1939 101),(R u57 Z2922 57),Z3875⟩,⟨(R (R Z1125 u82 82) u85 85),Z2260,Z3293,Z4061⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1499 u85 85) u89 89) u125 125),Z2420,Z3512⟩,⟨Z628,(R Z1734 u33 33),(R u50 Z2772 50),Z3754⟩,⟨Z791,Z2055,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3945⟩,⟨Z1183,(R u37 Z2281 37),Z3309,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z4138,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,Z1193,Z2299,Z3315⟩,⟨(R u1 Z392 1),Z1535,Z2435,Z3528⟩,⟨(R (R Z647 u69 69) u73 73),(R u51 Z1773 51),Z2799,Z3760⟩,⟨Z798,(R u57 Z2070 57),(R (R Z3102 u122 122) u123 123),Z3958⟩⟩,⟨⟨(R Z163 u3 3),Z1213,Z2344,Z3339⟩,⟨Z479,(R Z1574 u27 27),Z2482,Z3633⟩,⟨Z701,Z1865,Z2859,Z3801⟩,⟨Z971,(R Z2165 u105 105),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3991⟩⟩,⟨⟨Z288,(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2367,Z3413⟩,⟨(R Z567 u28 28),(R u91 Z1597 91),(R (R u51 (R Z2618 u49 49) 51) u52 52),Z3670⟩,⟨(R u71 Z746 71),(R u37 Z1911 37),Z2897,Z3858⟩,⟨(R (R Z1049 u5 5) u17 17),(R (R Z2222 u105 105) u123 123),(R Z3235 u64 64),(R (R Z4026 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1446 u90 90),Z2394,Z3469⟩,⟨Z593,Z1655,(R u50 Z2758 50),Z3719⟩,⟨Z775,Z2025,(R u57 Z3000 57),Z3880⟩,⟨(R u7 Z1135 7),Z2265,Z3298,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4145,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1197,(R (R Z2325 u105 105) u125 125),Z3319⟩,⟨(R u1 Z401 1),Z1542,Z2450,Z3550⟩,⟨(R Z673 u30 30),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z2808,Z3764⟩,⟨Z802,(R u57 Z2083 57),(R u57 Z3110 57),(R (R Z3962 u26 26) u90 90)⟩⟩,⟨⟨Z186,Z1220,Z2348,Z3353⟩,⟨Z497,Z1582,Z2486,Z3651⟩,⟨(R u7 Z710 7),Z1869,Z2875,Z3821⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2169 u122 122),Z3199,Z3997⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2371,Z3427⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1627 u28 28) u30 30),Z2693,Z3691⟩,⟨Z758,Z1931,Z2907,Z3862⟩,⟨Z1089,Z2253,(R (R Z3258 u123 123) u125 125),(R (R Z4032 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1470 u30 30),(R Z2408 u39 39),Z3500⟩,⟨Z597,Z1712,(R u50 Z2765 50),Z3733⟩,⟨Z779,(R Z2033 u39 39),(R u57 Z3011 57),Z3884⟩,⟨(R u7 Z1146 7),Z2269,Z3302,Z4077⟩⟩⟩,⟨⟨⟨⟨Z61,Z4163,Z61,Z61⟩,Z1201,Z2333,Z3325⟩,⟨Z444,Z1553,(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨(R Z677 u30 30),Z1831,Z2815,Z3780⟩,⟨Z876,Z2135,(R u57 Z3117 57),Z3973⟩⟩,⟨⟨Z247,Z1224,Z2354,Z3382⟩,⟨(R u91 Z525 91),(R u91 Z1586 91),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3656⟩,⟨(R u7 Z719 7),(R u101 Z1891 101),(R Z2883 u64 64),Z3827⟩,⟨(R (R Z1017 u82 82) u83 83),(R Z2191 u44 44),(R Z3208 u125 125),Z4008⟩⟩,⟨⟨(R u71 Z321 71),(R u91 Z1427 91),Z2375,Z3434⟩,⟨Z576,(R (R Z1631 u28 28) u64 64),(R u37 Z2703 37),Z3707⟩,⟨Z765,(R u101 Z1936 101),Z2911,Z3868⟩,⟨(R Z1102 u30 30),Z2257,(R (R Z3263 u123 123) u125 125),Z4056⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1496 u89 89) u125 125),Z2414,Z3508⟩,⟨Z609,(R u50 Z1728 50),Z2769,Z3743⟩,⟨Z787,Z2051,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3940⟩,⟨(R u71 Z1163 71),Z2274,Z3306,Z4107⟩⟩⟩,⟨⟨⟨Z158,Z1206,Z2340,Z3333⟩,⟨Z455,Z1562,Z2466,Z3618⟩,⟨Z690,(R (R Z1844 u44 44) u52 52),(R Z2830 u39 39),Z3786⟩,⟨(R (R Z885 u17 17) u26 26),(R (R Z2143 u44 44) u58 58),Z3158,Z3980⟩⟩,⟨⟨(R Z269 u5 5),Z1228,Z2361,Z3388⟩,⟨Z546,(R u91 Z1591 91),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3663⟩,⟨(R u71 Z736 71),(R u37 Z1907 37),Z2888,Z3832⟩,⟨(R Z1022 u82 82),Z2203,Z3231,(R (R Z4018 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z335 7),Z1437,Z2386,Z3443⟩,⟨Z584,Z1641,Z2753,Z3713⟩,⟨Z771,(R u101 Z1940 101),(R u57 Z2924 57),Z3876⟩,⟨(R Z1126 u85 85),Z2261,Z3294,Z4063⟩⟩,⟨⟨(R u71 Z369 71),Z1528,Z2427,Z3514⟩,⟨Z629,Z1749,Z2777,Z3756⟩,⟨Z794,Z2056,Z3095,Z3951⟩,⟨Z1184,(R u37 Z2284 37),Z3310,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4140,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1194,(R u101 Z2304 101),Z3316⟩,⟨(R u1 Z395 1),Z1536,Z2437,Z3534⟩,⟨(R (R Z651 u69 69) u73 73),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2802 u114 114) u117 117),Z3761⟩,⟨Z799,(R u57 Z2074 57),(R Z3103 u123 123),Z3959⟩⟩,⟨⟨(R Z164 u3 3),Z1215,Z2345,Z3341⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R Z1579 u27 27),Z2483,Z3635⟩,⟨Z702,Z1866,Z2862,Z3806⟩,⟨Z973,(R (R Z2166 u105 105) u122 122),(R (R Z3183 u30 30) u58 58),Z3992⟩⟩,⟨⟨Z289,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2368,Z3417⟩,⟨(R Z568 u44 44),(R u91 Z1598 91),Z2690,Z3675⟩,⟨(R u71 Z748 71),(R u37 Z1912 37),Z2900,Z3859⟩,⟨Z1076,Z2250,(R Z3236 u64 64),(R (R Z4027 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z341 7),Z1447,Z2401,Z3475⟩,⟨Z594,Z1656,(R u50 Z2760 50),Z3721⟩,⟨Z776,Z2028,(R u57 (R u51 Z3001 51) 57),Z3881⟩,⟨(R u7 Z1137 7),Z2266,Z3299,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4149,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1198,Z2329,Z3321⟩,⟨(R u1 Z402 1),Z1546,(R (R Z2456 u44 44) u64 64),Z3589⟩,⟨Z674,Z1818,Z2810,Z3775⟩,⟨Z803,(R Z2086 u33 33),(R u57 Z3111 57),Z3964⟩⟩,⟨⟨Z187,Z1221,Z2349,Z3359⟩,⟨Z500,Z1583,Z2487,Z3652⟩,⟨(R u7 Z713 7),(R u37 Z1875 37),(R (R Z2880 u52 52) u64 64),Z3823⟩,⟨(R (R Z994 u28 28) u52 52),Z2170,(R (R Z3205 u122 122) u125 125),(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z304 7),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2372,Z3430⟩,⟨(R (R Z572 u28 28) u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2694 u114 114) u115 115),Z3696⟩,⟨Z759,(R u101 Z1932 101),Z2908,Z3863⟩,⟨Z1092,Z2254,(R (R Z3259 u123 123) u125 125),(R (R Z4033 u26 26) u90 90)⟩⟩,⟨⟨Z360,(R Z1471 u30 30),Z2409,Z3501⟩,⟨Z598,Z1723,(R u50 Z2766 50),Z3735⟩,⟨Z780,(R Z2034 u39 39),(R u57 (R u51 Z3013 51) 57),Z3885⟩,⟨(R u7 Z1148 7),Z2270,Z3303,Z4078⟩⟩⟩,⟨⟨⟨⟨Z141,Z4164,Z141,Z141⟩,Z1202,Z2335,Z3327⟩,⟨Z447,Z1555,(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨(R Z678 u30 30),(R (R Z1839 u44 44) u52 52),(R u51 Z2817 51),Z3782⟩,⟨(R u50 Z877 50),(R (R Z2138 u44 44) u58 58),(R u57 Z3118 57),Z3976⟩⟩,⟨⟨Z262,Z1225,Z2356,Z3384⟩,⟨(R u91 Z529 91),Z1588,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3658⟩,⟨(R u7 Z722 7),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R Z2884 u52 52) u64 64),Z3828⟩,⟨(R (R Z1018 u82 82) u83 83),(R Z2193 u44 44),(R (R Z3209 u122 122) u125 125),Z4009⟩⟩,⟨⟨(R u71 Z330 71),(R u91 Z1428 91),Z2382,Z3436⟩,⟨Z577,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2710 37),Z3708⟩,⟨Z768,(R u101 Z1937 101),(R u57 Z2919 57),Z3873⟩,⟨(R (R Z1123 u82 82) u85 85),Z2258,Z3291,Z4057⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1497 u85 85) u125 125),Z2415,Z3509⟩,⟨Z612,(R u50 Z1729 50),(R u50 Z2770 50),Z3746⟩,⟨Z788,Z2053,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R (R Z3942 u26 26) u90 90)⟩,⟨(R u71 Z1175 71),Z2276,Z3307,Z4110⟩⟩⟩,⟨⟨⟨Z159,Z1209,Z2341,Z3335⟩,⟨Z458,Z1563,Z2467,Z3619⟩,⟨Z696,Z1848,Z2841,Z3787⟩,⟨(R u51 Z924 51),Z2154,Z3166,(R (R Z3981 u26 26) u90 90)⟩⟩,⟨⟨(R Z270 u5 5),Z1231,Z2362,Z3390⟩,⟨Z547,(R u91 Z1592 91),(R u51 Z2613 51),Z3665⟩,⟨(R u71 Z740 71),(R u37 Z1908 37),Z2889,Z3833⟩,⟨Z1025,(R (R Z2217 u105 105) u123 123),(R Z3232 u64 64),(R (R Z4019 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z336 7),Z1438,Z2388,Z3452⟩,⟨Z588,Z1646,(R u50 Z2754 50),Z3715⟩,⟨Z772,Z1957,(R u57 Z2925 57),Z3877⟩,⟨(R (R Z1127 u82 82) u85 85),Z2262,Z3295,Z4064⟩⟩,⟨⟨(R u71 Z370 71),Z1529,(R Z2432 u103 103),Z3515⟩,⟨Z635,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2793,Z3757⟩,⟨Z795,Z2057,(R (R Z3099 u122 122) u123 123),Z3953⟩,⟨Z1187,(R u37 Z2287 37),Z3311,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4143,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1195,(R u101 Z2311 101),Z3317⟩,⟨(R u1 Z396 1),Z1540,Z2439,Z3536⟩,⟨Z652,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2806,Z3762⟩,⟨Z800,(R u57 Z2076 57),(R Z3104 u122 122),Z3960⟩⟩,⟨⟨Z184,Z1217,Z2346,Z3351⟩,⟨Z493,(R u91 Z1580 91),Z2484,Z3644⟩,⟨Z704,Z1867,Z2863,Z3816⟩,⟨Z976,(R (R Z2167 u105 105) u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3995⟩⟩,⟨⟨Z293,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2369,Z3424⟩,⟨(R (R Z569 u28 28) u44 44),Z1606,Z2691,Z3689⟩,⟨(R u71 Z749 71),(R u37 Z1913 37),Z2903,Z3860⟩,⟨Z1077,Z2251,Z3247,(R (R Z4030 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z342 7),Z1458,(R Z2404 u39 39),Z3491⟩,⟨Z595,Z1657,Z2762,Z3722⟩,⟨Z777,Z2029,(R u57 Z3002 57),Z3882⟩,⟨(R u7 Z1139 7),Z2267,Z3300,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4151,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1199,Z2330,Z3322⟩,⟨Z440,(R Z1547 u90 90),(R (R Z2458 u44 44) u64 64),Z3610⟩,⟨(R Z675 u30 30),Z1819,(R u51 Z2811 51),Z3776⟩,⟨Z804,Z2117,(R u57 Z3112 57),Z3968⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1222,Z2351,Z3372⟩,⟨(R (R Z514 u3 3) u27 27),(R u91 Z1584 91),(R u50 Z2560 50),Z3653⟩,⟨(R u7 Z714 7),(R u37 Z1885 37),(R (R Z2881 u52 52) u64 64),Z3824⟩,⟨(R (R Z995 u28 28) u52 52),Z2185,(R (R Z3206 u122 122) u125 125),Z4001⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u91 Z1425 91),Z2373,Z3432⟩,⟨Z573,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2696 u114 114) u115 115),Z3703⟩,⟨Z761,(R u101 Z1933 101),Z2909,Z3864⟩,⟨(R Z1097 u30 30),Z2255,(R (R Z3260 u123 123) u125 125),Z4050⟩⟩,⟨⟨(R u71 Z362 71),Z1473,Z2411,Z3505⟩,⟨Z599,(R u50 Z1724 50),Z2767,Z3737⟩,⟨Z782,(R Z2035 u39 39),Z3052,Z3886⟩,⟨(R u7 Z1149 7),Z2271,Z3304,Z4105⟩⟩⟩,⟨⟨⟨⟨Z155,Z4165,Z155,Z155⟩,Z1203,Z2336,Z3328⟩,⟨Z451,Z1556,Z2462,Z3616⟩,⟨Z681,(R (R Z1842 u44 44) u52 52),Z2821,Z3783⟩,⟨(R u50 Z880 50),(R (R Z2140 u44 44) u58 58),(R u57 Z3123 57),Z3977⟩⟩,⟨⟨Z264,Z1226,Z2358,Z3385⟩,⟨(R u91 Z538 91),Z1589,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3660⟩,⟨(R u7 Z723 7),Z1905,(R (R Z2885 u52 52) u64 64),Z3829⟩,⟨(R (R Z1020 u82 82) u83 83),(R Z2194 u44 44),Z3211,Z4013⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u91 Z1429 91),Z2383,Z3437⟩,⟨Z579,Z1634,(R u37 Z2714 37),Z3710⟩,⟨Z769,(R u101 Z1938 101),(R u57 Z2921 57),Z3874⟩,⟨(R (R Z1124 u82 82) u85 85),Z2259,Z3292,Z4058⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1498 u85 85) u89 89) u125 125),Z2418,Z3510⟩,⟨(R Z625 u5 5),(R u50 Z1732 50),(R u50 Z2771 50),Z3752⟩,⟨Z790,Z2054,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3944⟩,⟨Z1182,(R u37 Z2278 37),Z3308,Z4111⟩⟩⟩,⟨⟨⟨Z160,Z1210,Z2342,Z3337⟩,⟨(R Z461 u26 26),Z1568,Z2468,Z3620⟩,⟨Z699,Z1851,(R (R (R Z2855 u103 103) u115 115) u117 117),Z3789⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),Z2161,(R (R Z3179 u58 58) u64 64),Z3983⟩⟩,⟨⟨(R Z272 u5 5),(R u57 Z1254 57),Z2365,Z3394⟩,⟨Z548,Z1594,(R (R u51 (R Z2615 u49 49) 51) u52 52),Z3666⟩,⟨(R u71 Z742 71),(R u37 Z1909 37),Z2892,Z3835⟩,⟨Z1032,(R (R Z2219 u105 105) u123 123),(R Z3233 u64 64),(R (R Z4022 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z338 7),Z1439,Z2389,Z3456⟩,⟨Z589,Z1653,Z2755,Z3716⟩,⟨Z773,Z2011,(R u57 Z2928 57),Z3878⟩,⟨(R Z1128 u82 82),Z2263,Z3296,Z4067⟩⟩,⟨⟨Z386,Z1530,(R Z2433 u103 103),Z3519⟩,⟨Z641,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2794,Z3758⟩,⟨Z796,(R Z2060 u103 103),(R (R Z3100 u122 122) u123 123),Z3956⟩,⟨Z1189,(R u37 Z2290 37),Z3313,Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
