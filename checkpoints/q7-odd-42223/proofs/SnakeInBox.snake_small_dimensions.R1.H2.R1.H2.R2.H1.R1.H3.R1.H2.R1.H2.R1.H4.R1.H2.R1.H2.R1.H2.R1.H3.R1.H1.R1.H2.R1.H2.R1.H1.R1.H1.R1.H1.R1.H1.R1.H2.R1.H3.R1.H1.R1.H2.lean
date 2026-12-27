import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16643981384) (lf 155653) (lf 155653)) (lf 96768634470540) (lf 16846151899) (lf 69827176546398)) (node (lf 2951695242168969035784) (lf 136901614182553) (lf 141302345490649) (lf 3178813)) (node (lf 102815008792731) (lf 44535120453701) (lf 8255299691) (lf 15033491552)) (node (lf 55528357404707) (lf 14430150867) (lf 1007699) (lf 11543314476))) (node (node (node (lf 1105927) (lf 17046683727) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 139103322218715) (lf 141304359002361)) (node (lf 12013723795) (lf 35738222026797) (lf 59930162274341) (lf 3244363)) (node (lf 990879889489084556) (lf 1794255) (lf 8389501029) (lf 10201137176)) (node (lf 88859811084653856798556166) (lf 119311307530437) (lf 17114783975) (lf 13893058618))) (node (node (node (lf 40134926082057) (lf 126458870415456) (lf 40134926082057) (lf 40134926082057)) (lf 4362477585) (lf 8265136760400524181660) (lf 3326211)) (node (lf 14295474325) (lf 4362469408) (lf 468430992672604198) (lf 3195245)) (node (lf 14966579351) (lf 14832738501) (lf 130307497500845) (lf 1597596)) (node (lf 96768366002312) (lf 51682885550102) (lf 8389615675) (lf 15033172032))) (node (node (lf 1302673) (lf 12550824099) (lf 140202833862871) (lf 3277079)) (node (lf 18143619751945) (lf 55531042086981) (lf 57731273269289) (lf 12483354682)) (node (lf 123705863938201) (lf 53331750395977) (lf 69826438291503) (lf 13087604776)) (node (lf 129205167038635) (lf 136903762026649) (lf 2072701) (lf 15301640259)))) (node (node (node (node (lf 1204359) (lf 14228774996) (lf 1204359) (lf 1204359)) (lf 129754184654988) (lf 9224371956933029675162) (lf 141304358985967)) (node (lf 14026940557) (lf 549472143847866410) (lf 9445746397716005126304) (lf 3309885)) (node (lf 120409073868947) (lf 468414498119122952) (lf 16040960235) (lf 16644104312)) (node (lf 55528357404677) (lf 14430134419) (lf 679987) (lf 117659287601196))) (node (node (node (lf 581639) (lf 125358553464916) (lf 581639) (lf 581639)) (lf 35737416622125) (lf 139103053766813) (lf 141304291885304)) (node (lf 46730922074131) (lf 1423172670715281452) (lf 486444291670442020) (lf 3178833)) (node (lf 2214846487) (lf 1925339) (lf 8389500973) (lf 117657945423896)) (node (lf 1035923583082487942) (lf 119311307415701) (lf 2039929) (lf 125356808634426))) (node (node (node (lf 83572548509830) (lf 126459138850916) (lf 83572548509830) (lf 83572548509830)) (lf 97318457409704) (lf 69825498701915) (lf 3227913)) (node (lf 1677910035) (lf 581699) (lf 135255433986214) (lf 3252619)) (node (lf 35736342749209) (lf 14832738445) (lf 1067481769849749676) (lf 14228357204)) (node (lf 32438613270563) (lf 9076798002144061571222) (lf 8255266875) (lf 16912449600))) (node (node (lf 1433735) (lf 12349489300) (lf 9371954918371161129118) (lf 3326235)) (node (lf 17593863929864) (lf 97926681079912863791333380) (lf 66527500738633) (lf 1105987)) (node (lf 1335331) (lf 53331750363153) (lf 1144045712696787118) (lf 116559507521576)) (node (lf 1417261) (lf 1117012018962530456) (lf 68727664902204) (lf 16644595832)))) (node (node (node (node (lf 1597603) (lf 15034081376) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 68725718605909) (lf 141304358756543)) (node (lf 7674638256168252833928) (lf 549471593488007194) (lf 7181475939) (lf 3195205)) (node (lf 88521223397525) (lf 745551) (lf 1126030764565946538) (lf 17046757502)) (node (lf 25841275035683) (lf 51132995625029) (lf 2023603) (lf 136350985551916))) (node (node (node (lf 1630343) (lf 139652204838996) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 139103322218701) (lf 3162371)) (node (lf 10268876947) (lf 140200551866527) (lf 15839568068) (lf 3277149)) (node (lf 6375596055) (lf 6241787981) (lf 59930162339885) (lf 136349643374616)) (node (lf 26940786663433) (lf 972894631594852500) (lf 140754200477880) (lf 139650460008506))) (node (node (node (lf 112160656195725) (lf 136354877866086) (lf 112160656195725) (lf 112160656195725)) (lf 483379) (lf 69825364451415) (lf 3260687)) (node (lf 5838659603) (lf 1630403) (lf 66527500755045) (lf 10201653272)) (node (lf 53328528744465) (lf 647239) (lf 7449960551) (lf 15436316774)) (node (lf 10994520702001000833058) (lf 123709622509781) (lf 16980599003) (lf 1597519))) (node (node (lf 927837191354318982) (lf 409638) (lf 53332690051105) (lf 3309861)) (node (lf 119309428007061) (lf 125358017388738) (lf 8121032745) (lf 1695751)) (node (lf 2886000675) (lf 123709085556881) (lf 7315529777) (lf 126455112319016)) (node (lf 33538393350181) (lf 6376104027) (lf 141304224768221) (lf 17047249022)))) (node (node (node (node (lf 4630585349) (lf 16643981391) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 68725718556749) (lf 9445881521099733975230)) (node (lf 10134659219) (lf 1126004372998078634) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 121506840682645) (lf 1695949) (lf 7315742765) (lf 102264782405656)) (node (lf 6912548903) (lf 50583239802900) (lf 137455463973042) (lf 12482797626))) (node (node (node (lf 40134925950981) (lf 136353804124246) (lf 40134925950981) (lf 40134925950981)) (lf 3288702993) (lf 121510330736797) (lf 3252619)) (node (lf 14295408787) (lf 139650795946142) (lf 61029808365607) (lf 3293535)) (node (lf 10671579287) (lf 7315628109) (lf 130307900350637) (lf 11544002604)) (node (lf 468400752277356552) (lf 52232641372183) (lf 2056315) (lf 647232))) (node (node (node (lf 647199) (lf 139654620758136) (lf 647199) (lf 647199)) (lf 3959840787) (lf 105785658228184424664121374) (lf 3227925)) (node (lf 1253401) (lf 55530505183301) (lf 7047274569) (lf 11275395112)) (node (lf 10625756950164884619280) (lf 1695943) (lf 7449927727) (lf 94569274638376)) (node (lf 102816082665643) (lf 123709622509721) (lf 17114816699) (lf 14362001475))) (node (node (lf 5435957257) (lf 3355754518) (lf 53332622934048) (lf 3195179)) (node (lf 7969822186296669536392) (lf 98531217785703672605851654) (lf 7449976939) (lf 14228185172)) (node (lf 12013854883) (lf 6107603027) (lf 60480387940400) (lf 102266124582956)) (node (lf 3984766962290204688396) (lf 14967087323) (lf 140754468946140) (lf 14362001480))))) (node (node (node (node (node (lf 286725) (lf 16912449608) (lf 286725) (lf 286725)) (lf 129754184655018) (lf 14967070875) (lf 8523825262)) (node (lf 9731940489) (lf 136351858360472) (lf 141302345441441) (lf 3195197)) (node (lf 102814874558611) (lf 40136939708425) (lf 7449960491) (lf 15301640199)) (node (lf 24741763391493) (lf 14698586323) (lf 1007667) (lf 11543371820))) (node (node (node (lf 73735) (lf 17047347326) (lf 73735) (lf 73735)) (lf 16040583343) (lf 123709890977949) (lf 141304359002337)) (node (lf 12013756563) (lf 68723839311931) (lf 486445941139456068) (lf 3260747)) (node (lf 990878240020267148) (lf 1925327) (lf 7315693645) (lf 10201194520)) (node (lf 127004935774371) (lf 117112149942421) (lf 17114783959) (lf 116560715481146))) (node (node (node (lf 79790579942186610048679940) (lf 136354475212896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91880723694654925561987088) (lf 9298167940976811278492) (lf 3350935)) (node (lf 954848893111279762) (lf 35738154827808) (lf 135255904018630) (lf 3285391)) (node (lf 14966841503) (lf 15906480325) (lf 139104127393965) (lf 1278024)) (node (lf 101166412513416) (lf 119311441748167) (lf 8523833451) (lf 15301640256))) (node (node (lf 1433745) (lf 12550824083) (lf 123710025162911) (lf 3195163)) (node (lf 17593863946260) (lf 46734412128261) (lf 8121032805) (lf 524295)) (node (lf 123705863938193) (lf 5436448841) (lf 110621361574202983892762670) (lf 11274879016)) (node (lf 102816082649251) (lf 136904298930329) (lf 68727731888189) (lf 15302418532)))) (node (node (node (node (lf 1335431) (lf 14362001487) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 1810525) (lf 141304358953151)) (node (lf 10805715081) (lf 549472143847866394) (lf 9445746397715736690848) (lf 3326269)) (node (lf 981871590655615122) (lf 468418346611163144) (lf 16846266603) (lf 16912449543)) (node (lf 10773096719422698307588) (lf 14698569875) (lf 67076786634802) (lf 123156845821996))) (node (node (node (lf 1122439) (lf 126458065109076) (lf 1122439) (lf 1122439)) (lf 35737416622121) (lf 123709890928845) (lf 141304291885280)) (node (lf 46730922074117) (lf 1423205656064114732) (lf 486445941139210276) (lf 3211601)) (node (lf 6375612447) (lf 1053962173398220994) (lf 7315497005) (lf 123155503644696)) (node (lf 1384489) (lf 121510330671253) (lf 141303956299961) (lf 126456320278586))) (node (node (node (lf 95118293082253) (lf 136354743648356) (lf 95118293082253) (lf 95118293082253)) (lf 97318457376912) (lf 69825498701911) (lf 3162383)) (node (lf 47830433718291) (lf 680003) (lf 1108016365720617126) (lf 3187075)) (node (lf 53328528793625) (lf 15906480269) (lf 1135037413930401964) (lf 14362574934)) (node (lf 58827831877675) (lf 9076770979996205891734) (lf 8255135803) (lf 17046683712))) (node (node (lf 1433759) (lf 12349489300) (lf 9371950412022486253726) (lf 3178785)) (node (lf 119309428007063) (lf 97926681115943859833552900) (lf 66527500738601) (lf 1597575)) (node (lf 2617548835) (lf 5436416017) (lf 7449976913) (lf 117659019165736)) (node (lf 26941055131685) (lf 1117015867454570648) (lf 68727664771132) (lf 16912449603)))) (node (node (node (node (lf 106663500726406) (lf 15301640271) (lf 106663500726406) (lf 106663500726406)) (lf 7449468967) (lf 53332555767885) (lf 140203773386943)) (node (lf 1543675923) (lf 105015911211163) (lf 6778806307) (lf 3227973)) (node (lf 86322065875085) (lf 876623) (lf 1941613) (lf 10470227992)) (node (lf 2751782947) (lf 51132995624981) (lf 2056403) (lf 138550008840236))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 3288703017) (lf 123709890863261) (lf 3187075)) (node (lf 117108257235091) (lf 105015844126878) (lf 1876164) (lf 3211615)) (node (lf 423355959239458838) (lf 7315529805) (lf 68726792233005) (lf 138548666662936)) (node (lf 26940786647049) (lf 990909030104334484) (lf 1153058410315055288) (lf 548928))) (node (node (node (lf 112161729937549) (lf 138553901154406) (lf 112161729937549) (lf 112161729937549)) (lf 417827) (lf 69825364451359) (lf 3293455)) (node (lf 5838725143) (lf 1728707) (lf 57731273498697) (lf 1277959)) (node (lf 53330676293657) (lf 778319) (lf 8523735147) (lf 16644276344)) (node (lf 10994736874783114616866) (lf 136903762043093) (lf 16980598971) (lf 1695939))) (node (node (lf 1187857) (lf 409622) (lf 53332689952801) (lf 3211559)) (node (lf 119309428072601) (lf 1630279) (lf 7047028777) (lf 1105999)) (node (lf 6644097059) (lf 114912791199888) (lf 7047094321) (lf 136350717116456)) (node (lf 59927477755949) (lf 6241869851) (lf 141304224653533) (lf 647240)))) (node (node (node (node (lf 2483200005) (lf 16644694136) (lf 2483200005) (lf 2483200005)) (lf 12819226795) (lf 12839366271999406669900) (lf 9445881521099197104318)) (node (lf 10403094675) (lf 1126004372998078618) (lf 1876069) (lf 3342663)) (node (lf 121506572181645) (lf 1679555) (lf 68726792478821) (lf 10201071640)) (node (lf 3154436131) (lf 46734747664404) (lf 17114800375) (lf 13087752250))) (node (node (node (lf 22541666230281) (lf 138552827412566) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 139103053717661) (lf 3260675)) (node (lf 10537345173) (lf 35738221944865) (lf 61029808136231) (lf 3318163)) (node (lf 12819095707) (lf 6241755149) (lf 139104127639725) (lf 12483526714)) (node (lf 101716705222823) (lf 51682885648454) (lf 8523849851) (lf 1695808))) (node (node (node (lf 647215) (lf 139654889193596) (lf 647215) (lf 647215)) (lf 1532083) (lf 105785658223678075989245982) (lf 3277077)) (node (lf 18143619768341) (lf 55531042054213) (lf 7047274537) (lf 11543085063)) (node (lf 88521357631641) (lf 1827023) (lf 8523735087) (lf 102265856147496)) (node (lf 129204361732267) (lf 136903762043033) (lf 16846250171) (lf 14362894422))) (node (node (lf 3288604689) (lf 12416524441) (lf 53332622835744) (lf 3260715)) (node (lf 7969822190145161576584) (lf 98531217821735768159698950) (lf 7315742819) (lf 14362001415)) (node (lf 97867944738979) (lf 5704933395) (lf 60480119504944) (lf 11543248940)) (node (lf 3984766962290204639244) (lf 14832853203) (lf 139105000063196) (lf 15033172040))))) (node (node (node (node (node (lf 286739) (lf 17046683720) (lf 286739) (lf 286739)) (lf 1062946280693907596) (lf 14698569883) (lf 8523825246)) (node (lf 10805715085) (lf 1531963) (lf 8302034753247350751392) (lf 3244349)) (node (lf 120407060603027) (lf 44535120437257) (lf 7181459499) (lf 15301927012)) (node (lf 55528357437477) (lf 14295916691) (lf 811091) (lf 13892943916))) (node (node (node (lf 188423) (lf 117661971955796) (lf 188423) (lf 188423)) (lf 1450033) (lf 139103053766869) (lf 141304358969569)) (node (lf 14161240211) (lf 68723570860077) (lf 486445941139456036) (lf 3293515)) (node (lf 990879889489035404) (lf 1794243) (lf 7315693613) (lf 13892780056)) (node (lf 127005338427555) (lf 121510599237829) (lf 16577781975) (lf 117660227125306))) (node (node (node (lf 79791760533807327459983364) (lf 138553498501216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318524526761) (lf 1826911) (lf 3178761)) (node (lf 1237015) (lf 1597507) (lf 135255904018598) (lf 3309935)) (node (lf 8191210140627843104918) (lf 13758931085) (lf 1135037413930598604) (lf 1278031)) (node (lf 101166882300040) (lf 9076798002144061571270) (lf 8523833435) (lf 15435874368))) (node (node (lf 1695889) (lf 12416606357) (lf 140202699612375) (lf 3244315)) (node (lf 13745371906056) (lf 55531042021381) (lf 7047258185) (lf 1105984)) (node (lf 1008894837821505680) (lf 6510223437) (lf 140203773485287) (lf 11274936360)) (node (lf 129205167022243) (lf 1117015867454570708) (lf 68726792364093) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 14362992726) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 53332555817045) (lf 141304358887647)) (node (lf 11879456905) (lf 549472143847800858) (lf 9445746396616225063072) (lf 3350935)) (node (lf 981886983818403986) (lf 468418346611146760) (lf 15906726059) (lf 16912539772)) (node (lf 10773348923200854310916) (lf 8043744303020015894674) (lf 2056439) (lf 125355869110316))) (node (node (node (lf 1237127) (lf 136353669906516) (lf 1237127) (lf 1237127)) (lf 3288719401) (lf 139103322218709) (lf 141304291852512)) (node (lf 1243006692703223812) (lf 1423205656265465900) (lf 15839568068) (lf 3244369)) (node (lf 2080595991) (lf 1679437) (lf 68726792429645) (lf 125354526933016)) (node (lf 26940786663461) (lf 990910679573217476) (lf 141303956054201) (lf 136351925076026))) (node (node (node (lf 112710479126669) (lf 138553766936676) (lf 112710479126669) (lf 112710479126669)) (lf 97318323159184) (lf 53332690001951) (lf 3211535)) (node (lf 2080579607) (lf 811075) (lf 1108016365720617126) (lf 3219847)) (node (lf 53330676293663) (lf 1695823) (lf 1135037413527748780) (lf 15033663584)) (node (lf 32438747488291) (lf 9076798002144061472918) (lf 17114833147) (lf 1597512))) (node (node (lf 1695903) (lf 1458324) (lf 1843297) (lf 3178789)) (node (lf 101715631349909) (lf 125908377247941) (lf 57731139051561) (lf 589831)) (node (lf 2885984291) (lf 6510223377) (lf 7449976881) (lf 123156577386536)) (node (lf 59926672416811) (lf 1117015867454554264) (lf 68726725247036) (lf 16913031292)))) (node (node (node (node (lf 1409359877) (lf 15302516836) (lf 1409359877) (lf 1409359877)) (lf 11879702695) (lf 68725987057749) (lf 9445881521099734106334)) (node (lf 1812127763) (lf 138001260044443) (lf 7181492323) (lf 3293509)) (node (lf 121506572230805) (lf 876635) (lf 7315742821) (lf 92369177608216)) (node (lf 56627600613411) (lf 46734814781461) (lf 2056371) (lf 139649520484396))) (node (node (node (lf 22541666164741) (lf 125358687682646) (lf 22541666164741) (lf 22541666164741)) (lf 35737416605713) (lf 139103322218653) (lf 3195139)) (node (lf 10537312403) (lf 139650796044462) (lf 15839568068) (lf 3244383)) (node (lf 10805829787) (lf 6241755205) (lf 110016824868412175078228012) (lf 139648178307096)) (node (lf 468400752277372964) (lf 990910679573102740) (lf 136905708208312) (lf 1597504))) (node (node (node (lf 112161730035853) (lf 139653412798566) (lf 112161730035853) (lf 112161730035853)) (lf 417811) (lf 69825364418591) (lf 3326223)) (node (lf 84023517438318590189256710) (lf 1613893) (lf 57731273498665) (lf 1278087)) (node (lf 53330676293649) (lf 909391) (lf 7449960495) (lf 16912711804)) (node (lf 10994736881380318601250) (lf 119311441764505) (lf 17114816747) (lf 14227767363))) (node (node (lf 2214731785) (lf 3355754518) (lf 53332555735073) (lf 3227943)) (node (lf 6789122479188201341064) (lf 56630687899719) (lf 66527500509225) (lf 1695879)) (node (lf 3615787041520735256611) (lf 1728595) (lf 60480388137040) (lf 138549740404776)) (node (lf 59927477723173) (lf 6376087635) (lf 1153060609606910172) (lf 1695816)))) (node (node (node (node (lf 4630683653) (lf 16912449615) (lf 4630683653) (lf 4630683653)) (lf 16040452267) (lf 12839492374438441861196) (lf 9445881518900173848766)) (node (lf 12013707411) (lf 1126004372998013082) (lf 59930162520133) (lf 3162443)) (node (lf 720662262378037388) (lf 1794253) (lf 59930565189677) (lf 10201096216)) (node (lf 6912532515) (lf 414377900465750036) (lf 16712130791) (lf 12482838586))) (node (node (node (lf 40133852274697) (lf 139652339056726) (lf 40133852274697) (lf 40133852274697)) (lf 4362477609) (lf 139103053652125) (lf 3285391)) (node (lf 117108525703317) (lf 4362567728) (lf 495453140528414790) (lf 3342687)) (node (lf 14966579355) (lf 14832771277) (lf 139104127590605) (lf 1278016)) (node (lf 101716168335497) (lf 51682885648406) (lf 8389615723) (lf 14227767360))) (node (node (lf 9961593105864873607174) (lf 1466531) (lf 123710025195735) (lf 3211543)) (node (lf 13745439023113) (lf 46734143692805) (lf 66527500755017) (lf 11543830572)) (node (lf 123705863954589) (lf 1958095) (lf 69826438324327) (lf 11274813480)) (node (lf 102815948431523) (lf 136904298930389) (lf 16846119099) (lf 15033172035))) (node (node (lf 5436088337) (lf 16711622825) (lf 53332488618016) (lf 3309867)) (node (lf 1269787) (lf 963883583311200390) (lf 7315742763) (lf 14362402902)) (node (lf 24741763391523) (lf 6107619411) (lf 59380607877168) (lf 11543273516)) (node (lf 130303739125901) (lf 16846135515) (lf 140754468831452) (lf 15301640264))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767375) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129753983303820) (lf 16846119067) (lf 8523726942)) (node (lf 11879456909) (lf 270248416591036442) (lf 9445746397716005191840) (lf 3277117)) (node (lf 120409073885339) (lf 468418346611163204) (lf 4501501009324950700074) (lf 15436144742)) (node (lf 55528088969221) (lf 14698602707) (lf 811059) (lf 116559775957036))) (node (node (node (lf 319495) (lf 123159530176596) (lf 319495) (lf 319495)) (lf 26941189365801) (lf 121510733455517) (lf 141304224751841)) (node (lf 1220629) (lf 68723839311917) (lf 468429893160960036) (lf 3342667)) (node (lf 2214846491) (lf 1925315) (lf 8389501005) (lf 116558433779736)) (node (lf 783718705347707014) (lf 121510599237781) (lf 1144050661371723990) (lf 123157785346106))) (node (node (node (lf 79791760605864921497911300) (lf 139653010145376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390276241) (lf 53332690034775) (lf 3211529)) (node (lf 17044108140563) (lf 565315) (lf 130857387475110) (lf 3342703)) (node (lf 1318945) (lf 15906611405) (lf 1135037413930598572) (lf 1695900)) (node (lf 1400875) (lf 8191327264458147414166) (lf 8523833403) (lf 16643981376))) (node (node (lf 1302663) (lf 1507506) (lf 8265145767599913156766) (lf 3277083)) (node (lf 17593863946248) (lf 97926090784102505085681668) (lf 7047258153) (lf 1597447)) (node (lf 1008894837821472912) (lf 6510223433) (lf 1076488969238724782) (lf 13892911144)) (node (lf 1053937981860438178) (lf 1008925627905638552) (lf 68727664902236) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 15033172047) (lf 1597587) (lf 1597587)) (lf 3154468903) (lf 68725987057755) (lf 141304358887615)) (node (lf 11879587985) (lf 4501275802401721630746) (lf 6913040483) (lf 3178821)) (node (lf 981886983952621714) (lf 647245) (lf 16040943787) (lf 17046683655)) (node (lf 1368103) (lf 1744981) (lf 2023635) (lf 126455380754476))) (node (node (node (lf 1368199) (lf 138552693194836) (lf 1368199) (lf 1368199)) (lf 4362477615) (lf 123709890928797) (lf 141304157634784)) (node (lf 86321931657363) (lf 140200551866543) (lf 1933541) (lf 3178845)) (node (lf 6375596059) (lf 5436448837) (lf 68726792429613) (lf 126454038577176)) (node (lf 22542605918217) (lf 990910679573217428) (lf 140754200477912) (lf 138550948364346))) (node (node (node (lf 112711552966797) (lf 139653278580836) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 69825498701855) (lf 3244303)) (node (lf 5838675991) (lf 1614019) (lf 7047274597) (lf 10200743943)) (node (lf 35736342700049) (lf 663631) (lf 1957999) (lf 15302099044)) (node (lf 58827831861283) (lf 9076798001593970114710) (lf 16980599019) (lf 1695811))) (node (node (lf 1695919) (lf 1507476) (lf 53332690051153) (lf 3227941)) (node (lf 101715094446217) (lf 116561924366530) (lf 8121032777) (lf 1105992)) (node (lf 6644080675) (lf 101553310987325458780586000) (lf 7449747505) (lf 125355600674856)) (node (lf 59926403964965) (lf 1794139) (lf 141304224768237) (lf 17046683715)))) (node (node (node (node (lf 2483101701) (lf 15436734566) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 68725987057741) (lf 9445881521099734106302)) (node (lf 3025491222364862709779) (lf 855786745484361882) (lf 7181459491) (lf 3211591)) (node (lf 88521223348365) (lf 12175328519692063703106) (lf 8389501035) (lf 94568200896536)) (node (lf 3154452519) (lf 50583239802948) (lf 1728691) (lf 12482773050))) (node (node (node (lf 40133852209157) (lf 126458199326806) (lf 40133852209157) (lf 40133852209157)) (lf 4362477613) (lf 139103053717709) (lf 3227907)) (node (lf 117108525670547) (lf 139650796044446) (lf 1892455) (lf 3277151)) (node (lf 12819112095) (lf 7315497029) (lf 139104127639781) (lf 11275567144)) (node (lf 468400752277372936) (lf 1761367) (lf 140754200232120) (lf 589888))) (node (node (node (lf 647185) (lf 138555109113976) (lf 647185) (lf 647185)) (lf 3959840803) (lf 105784551419033653416149022) (lf 3195157)) (node (lf 711652314142883974) (lf 46734412161093) (lf 8121032807) (lf 11274616839)) (node (lf 10625612834976808763408) (lf 1712335) (lf 8523735143) (lf 17046929534)) (node (lf 96218878664867) (lf 136904298930391) (lf 17114816731) (lf 14228676692))) (node (node (lf 3288473609) (lf 311318) (lf 53332622934096) (lf 3309863)) (node (lf 7969714099905612644488) (lf 98530627489893313900199942) (lf 1925227) (lf 14227767303)) (node (lf 11476983971) (lf 5839167571) (lf 60480388137008) (lf 139649252048936)) (node (lf 59926403915789) (lf 6376087579) (lf 140754468946156) (lf 14227767368)))) (node (node (node (node (lf 4630814725) (lf 16913129596) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 123709890978005) (lf 9408965512754617893054)) (node (lf 10403111059) (lf 1126002723126591642) (lf 55531981545509) (lf 3195211)) (node (lf 990879889489084564) (lf 1925325) (lf 68726792478765) (lf 13087473688)) (node (lf 6912598055) (lf 50583239688212) (lf 16712130775) (lf 12482895930))) (node (node (node (lf 40134926016521) (lf 125359358771296) (lf 40134926016521) (lf 40134926016521)) (lf 3288670225) (lf 9298167940976811344076) (lf 3293443)) (node (lf 14295441557) (lf 4362567712) (lf 495453140528414758) (lf 3228003)) (node (lf 12819095703) (lf 15906513101) (lf 139104127590573) (lf 1278019)) (node (lf 101166882300070) (lf 47834259308566) (lf 8389615707) (lf 14362001472))) (node (node (lf 1187975) (lf 1466515) (lf 140202833862875) (lf 3227927)) (node (lf 18143619768329) (lf 55530236715013) (lf 66527500754985) (lf 12482723847)) (node (lf 88521223381137) (lf 1712209) (lf 69826438324271) (lf 11274838056)) (node (lf 129204227498147) (lf 123709622493337) (lf 9372081034554964132026) (lf 15033983072))) (node (node (lf 5436219409) (lf 16711622809) (lf 141302345490653) (lf 3178801)) (node (lf 1270064574955216914) (lf 1035941177349128326) (lf 7449960547) (lf 15033171975)) (node (lf 55528088969251) (lf 5839151123) (lf 1007715) (lf 13087637548)) (node (lf 130304007577741) (lf 14832853147) (lf 2089087) (lf 15435874376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaf242ec59104cd 0x2186150885f846e 0x218e1de858904e5 0x12fa432c0d3089a) (w 0xcaa433c19f0ab2 0xefa434c429087a 0x161c138486b819e 0x664437c4bf10db)) (q (w 0x21ce16d839690e3 0x21d63ce87a90f46 0x1c243bc27d0b69 0x81243cc16302ba) (w 0x1b2c33f487b8526 0xa8c2f4467f8c96 0xa0a43fc5c110fb 0x190c32048818382))) (q (q (w 0x17042f44641800e 0x221628984ae9107 0x1a82443c27b04d5 0x1c18b86370d92) (w 0x222e053826c9113 0xcaa446c3410959 0x18da447c425086e 0x18e600386378c72)) (q (w 0x17431a86cd0c99 0x6142524891800e 0x16c244ac48f1127 0x2fc135489784fa) (w 0x226e1f085b29133 0x16c244ec153057d 0x7b415e489f8b36 0x1952450c2890bd2)))) (q (q (q (w 0x1a6c321c05d0c86 0x228e13d826e8cab 0x12c10448a5817e 0x22a620585e6914f) (w 0x9b2455c0cf04e5 0x1b2c32248ad8182 0x191602e80470c96 0xeba457c0bb04d9)) (q (w 0x225a059c0b3070a 0xe041e248b18b36 0x22d61c185989167 0x35a45bc5570aed) (w 0x166204fc139013e 0x167c2da41398ba6 0x9a245dc3db1173 0x130a45ec25f0172))) (q (q (w 0xe041e548bf8a12 0x230e1f085b49183 0x16742d848c584fe 0x232621683ae918f) (w 0x17e2465c5cd0bed 0xf7446448cd8876 0x17e429d888e9193 0x10bc1d748cf8bee)) (q (w 0x234e1d084b291a3 0x9aa46ac59d0b5d 0x16442d848d78b22 0x1b3434f48d984d6) (w 0x17418b864d11b7 0x237e12e826691bb 0x1662470c13d0215 0x97413648e38b9e))))) (q (q (q (q (w 0x239e1a085fc91cb 0x1852474c27d0b6d 0x9ec3b948eb8b46 0x189441648ed84fe) (w 0x1d72477c8271062 0x165413348f184f6 0x199c361867a91e7 0x23d631187c08cf7)) (q (w 0x1e6e3cd86e10025 0x23de37c880900e1 0x4a47cc6270b6d 0x96c13347d78fae) (w 0x17ea47ec27b11f7 0x1b3433c48ff8b2a 0x240629f85f68cf3 0x240e12f80b104d1))) (q (q (w 0xf22331c6cd0cc5 0xe6a482c4610b46 0x173c447490786ee 0xeba484c5f70bfa) (w 0x4dc038490b8706 0x163414d4217842e 0x233e2e688ce921b 0x17a2487c5c10bd5)) (q (w 0x2262488c5bb0a5e 0xf8c47c491384f6 0xd0c1a085f491f3 0x245629f84ae8beb) (w 0x16ba48bc21b00e1 0x11f248cc59b0c42 0x188c467491b882a 0x1d343aa87570e72)))) (q (q (q (w 0x173c2e8832a919f 0x247e060826a923b 0x3da490c27d04cd 0x9140384923817a) (w 0xa7c09b8916924b 0x112c30241378536 0x249e15c829a922f 0x24a62e985d910b5)) (q (w 0x24ae21d8381075d 0x77414f492d817a 0x11842d18618925f 0x24ce0c7817a9263) (w 0x24d615782b100e1 0x1e2a49bc5050521 0x1eba49cc845054e 0x2ec443493b8542))) (q (q (w 0x24f631085f8910f 0x1c4a34fc69f062d 0x155c2ba493f886a 0x250e2c186049283) (w 0xc1a4a2c5c70511 0xef24a3c30900f2 0x13fc251494986ee 0x1d4160494b89f2)) (q (w 0x87414c494d80ee 0x253e28485690446 0x15f24a8c5bb0bd1 0x2556120895386da) (w 0x181a4abc48f0949 0x128a4acc5570896 0xc5a1c8c58b0722 0x1d0a319c6330d3a)))))) (q (q (q (q (q (w 0xe0c1d6469d89de 0x25761c183b292b7 0x17a24afc2ed0759 0xffc08549618a42) (w 0x10944ae49638136 0x13540cc81b492bb 0x12942bf85e892cb 0x25a61d182ee92cf)) (q (w 0x25ae012802704e9 0xc2a4b6c19904e1 0x3924b7c4f306ce 0x12bc42749718082) (w 0x25d60cc84c092e7 0x1e544bbc04f0411 0xafc16082a1044a 0x25ce271897292f3))) (q (q (w 0xa840e382070f29 0x162407e828b0522 0xb541a2839b0242 0xc5c31e86a292f7) (w 0x1454351c6b10c7b 0x16141cf84a3083a 0xb6c402497d86f2 0x1fbc410897d12ff)) (q (w 0xa8415e497d865a 0x25f44bf839a9303 0x25cc4bd84b5109e 0x54c423862710b2) (w 0x24742f085b9028e 0x173c41188690bfa 0x60c0dc48698fe2 0x25ee29e84ae92e7)))) (q (q (q (w 0x3a24bec3e30b65 0xb541cf497f8082 0x261616d839e9307 0xe6a4c3c2db120d) (w 0x262e25389898b0a 0x12aa4c6c15301c5 0x38a4c7c2db09ca 0x123c251499188e2)) (q (w 0x17f420589849327 0x8f402081b8932b 0x1a863508316932f 0x144c3ab886912f1) (w 0xe6c1cf85850722 0x174c3d885b9014e 0x17343f88823123a 0x1f2c39a825104da))) (q (q (w 0x1ec42ca88f304f6 0xe4616d85cd0ba6 0x9b414180bb0ead 0x17342d4859504ce) (w 0x165444543918722 0x23ce1b3847c90d3 0xc324bcc2db1315 0x189c423899986ce)) (q (w 0x9fc39a8041132a 0x6143ca854304ce 0x1fc4411891d0b2a 0x17341c8885905b6) (w 0x24843bb499592f2 0xe4442c8595132a 0x189c42343918b9a 0x13944348390932b))))) (q (q (q (q (w 0x21a6128896c8723 0x1fc4411897b1239 0xe462e68391109e 0x1d5a4cdc3450969) (w 0xddc1cc499d915e 0xcfc19e85fc933f 0x17341c88804867b 0x1aa4365864a8723)) (q (w 0x13c10349a180ba 0x269609e810e9347 0xecc4d3c0c10ead 0x24742c989090686) (w 0x1fc41c88831111e 0x223e2e688230b9e 0x164c1d680f10765 0x247616a83089213))) (q (q (w 0x12f24d4c2811135 0x26b617a89ab891e 0xb0a326c64d00b9 0x269c41849af846e) (w 0x19fc02e49a78722 0xf5c2d942438486 0x26c622283ce8cff 0x26ce16a85130969)) (q (w 0x22424c9c2db1325 0xe624dac0cd0192 0x10541cc49b78b02 0x26ee16d839a9373) (w 0x26f613585970761 0xec44dfc59704d9 0x170415185ea9383 0x27161b4830a9387)))) (q (q (q (w 0x17ea4e3c4250811 0x96c13649c98a26 0x1a9e35383169397 0x16d24e6c34900a1) (w 0x9f413749cf8b3a 0x274e2d0859893a3 0x1a4a324c6c90c91 0x18c400346938d92)) (q (w 0x16ec30246318d96 0x275e081811e93ab 0x8024ecc1dd02f5 0x143c0f349db83ba) (w 0x277e370807093bb 0x17aa4f0c0c50791 0xd9c2be49e38b76 0x279e1bb83be93cb))) (q (q (w 0x186a4f4c581072d 0x129a30dc61d0b1a 0xe5a1cac585072a 0x12c08e461d86ee) (w 0x1ec422587a493d7 0x153c26549ed8f4e 0x27be28985e68997 0xa5e14e8595052d)) (q (w 0x194214ec3b90981 0x63c13846518d86 0xf1c2c783cc93e3 0xd6c1ab848a878f) (w 0x122e2a7857a879b 0x19ae32586cb0cd5 0x1d8a0abc05d02ae 0x169426649f389d2))))))) (q (q (q (q (q (q (w 0x27de2d1861e93eb 0x27e623b83010775 0xe5a335c66b00b9 0x114446e49fb872a) (w 0x16ec2f3445188aa 0x277e3d089de93fb 0x8161a383490409 0x27fe1fe83f90c31)) (q (w 0xad615b806b0569 0x3fc00386370cc9 0x18de0ef817a856f 0xa62332c5db0531) (w 0x11143024a0183ba 0x85e04782169407 0x80a502c4150bcd 0x8fc46e4a0783be))) (q (q (w 0x28262ba857d0aa6 0x1a505c4851021 0x236c35946358c6a 0x17246dc457062e) (w 0x13e430046518ca2 0xddc06783bc941b 0x28462308486941f 0x155c509c48f097d)) (q (w 0xd6c1ab8a0a942b 0x27e016809e9417 0x269a4b1c11512c5 0x8744ee49a78b9a) (w 0xbfe16882fe93bb 0x119a17ec2d105f9 0xd6c235446786b6 0x15a61ae856888d7)))) (q (q (q (w 0xe32178c2cf05e1 0xd6c234438d85a6 0x69e01781a688d3 0x6a22b3c35d0acd) (w 0xb406b41a9805e 0xdce1ab837281af 0xbba024c02b0091 0x9406a42ef859e)) (q (w 0xdbe1a7836e81ab 0xbe217bc02905ed 0xa417d42f98052 0x10e011804285f7) (w 0x11a022c0230089 0xb1c17340478046 0xbae16382ea85cf 0x115a22cc35308b1))) (q (q (w 0xd4c22d445786a6 0x158e1aa856288b7 0x1262174c2c705d1 0x9c0d04499859a) (w 0x285e12882728343 0x25a24abc4d112ad 0xe0c4e34969859e 0x19160118644938f)) (q (w 0x253a44ac4d51129 0x1d04467494f86ba 0x26d601289b4919f 0x1a4cbc4f3132d) (w 0x18fc003463b8c76 0x18fe327805c800f 0x172325c64b00b9 0x1a9418b405d8ca6))))) (q (q (q (q (w 0x126635f8498862f 0x195a325c6cb0c95 0x1b34341464f8d9a 0x195e36686908ca7) (w 0x18d2341c6cd0d81 0x1b3434f46358d9a 0x1a6636486988d23 0x197a32cc6c90cb1)) (q (w 0x1b24337465f8d92 0x19d636486748cdf 0x18ea24cc6c90931 0x1aec35c463b8d86) (w 0x1a5635d86948d3f 0x172003c6bb000d 0x1aec18b405d8d76 0x19a63468668862f))) (q (q (w 0x4a345c68d0d15 0xc6c00942cf859e 0xb4e16980128637 0x4a193c3270025) (w 0xb4400942c5858a 0xc96192801285a3 0x4a346c6e70025 0x1f4c00946a58fa2)) (q (w 0x1aee3e680128d73 0x4a35fc77f0025 0x1fc400946c18ec2 0x1b263f180128d87) (w 0x4a365c7410025 0x1f6c00946cd8fce 0x1d063da80128dcf 0x4a3b0c7e90025)))) (q (q (q (w 0x1fb4009471f8e3e 0x4e3ef80128eff 0xcaa007c00f0655 0x1bac19540118022) (w 0xbde16482f68657 0xbea17cc2c905f1 0xd4417b42fb8592 0xbe61a882f885ef)) (q (w 0x1ae217dc35105f5 0xd6417f46b98dea 0xbf61ac82fc85ff 0xb42162c6e90589) (w 0x8434642d18062 0x1a3637986a48043 0x271a195c6f50655 0x1bbc35d46a58ba2))) (q (q (w 0x1afe36e86be8d77 0x1b0a360c6d90d81 0x1c1436446c38e22 0x1b2e36a86ca8d93) (w 0x1b9a366c7070d99 0x1be43eb46d58dfa 0x1b9e37287408dbb 0x1c7a374c7090ec1)) (q (w 0x1c343bf46eb8da2 0x4e38080128de7 0x1b9a37cc747119d 0x1ae4038471f801e) (w 0xeca3a0c1d903ba 0x165c1308761859e 0x1ed622589d48eff 0x7843e6c00f0db9)))))) (q (q (q (q (q (w 0xc923e8c80903ba 0x98c14f47d38212 0x1f5e2ee83250fa6 0xa7a3edc5970765) (w 0x17743eb87df84c2 0x14843b743ff87fe 0x1f8e249858a8faf 0x162a3f3c5911219)) (q (w 0x1f4c14d47e98922 0xd0c1d947d38bba 0x98419247ed868e 0x169417f47f184c6) (w 0x1022467c3c70792 0x1994008490d8bba 0x1844242466583ba 0x159428849c7891a))) (q (q (w 0x286e32186bc9433 0x2876117851711b9 0x1f7440786ff1121 0x28862c983ae943f) (w 0x288e3b2875f1121 0x28962d085650985 0x944513c19704e1 0x28ae0c281b89453)) (q (w 0x12bc516c34305dd 0x28c63a78a2f8966 0x1cdc519c2311301 0x1cea51ac7390e76) (w 0x28e639c8a378542 0xbea51dc2370af9 0x17e232ac3510caa 0x233a51ec5af0b1a)))) (q (q (q (w 0x26d251fc0c51406 0x189c3e04a418326 0x29161c885f89487 0x180a520c1971481) (w 0x443e64a478996 0x2926020896e8f9b 0x1b2a525ca4104e1 0x150c526c011001e)) (q (w 0x17e42fe85cf0ba2 0x294611e82c0949f 0x29563a68a5382a6 0x293e3aa8a4f0c4e) (w 0x295e008800f0f35 0x17f42e785d10a86 0x3c3754a598bf2 0x17442a18a5b8022))) (q (q (w 0x29762fc85fd0b9e 0x1c4a52fc23d0579 0x99a527c753149e 0x237c3cd8a6184be) (w 0x9445258a1694c7 0x299e2c685ae94cb 0x1e2a534c25d0b31 0x15f2535ca3314a6)) (q (w 0x54c1604a6d8a26 0x1de43d3823114df 0x28f651e862714d6 0x29c638b8a330e31) (w 0x29c2539c4c90e0d 0x153c2624a3d947a 0x29aa53ac60314e3 0x22ac519878907ae))))) (q (q (q (q (w 0x4435f4a6b84a2 0x29ac51e4a77801e 0x28f45198716947b 0x6144cb879c947b) (w 0x174452b853d0f52 0x29ae2fc85fd0b9e 0x29ac3138a6f0f4d 0x28f43bc87190462)) (q (w 0x48405a810e947b 0x1b41908053024a 0x28d451e831900ca 0x11a40358568946b) (w 0x63c1eb83cf099a 0x9c406286d50d9a 0x94450b88ab12da 0x28f6007801105a2))) (q (q (w 0x8f4535ca6f1021 0x29e61ad83570912 0x150c53c8a3d0b5d 0x16342e685cf0ba2) (w 0x28f62fc85fd0b26 0x29e622282f3078d 0x237253dca53104d 0xb741844a7d86ca)) (q (w 0x29fe0a78a650caa 0x1fec160804109e6 0x22ac3ee880f047a 0x285c066896b12da) (w 0x2a061288271032e 0x2a02541c0ab01d1 0x2a063138a7b14a6 0x2a1612f80b504d1)))) (q (q (q (w 0x2a0451e4a878026 0x188453a8734947b 0x9c4397818f0b3a 0x1cd42e3825112da) (w 0xb5c3904a818c42 0x1c945408a5c9513 0x294c3d34a3d947a 0x1e8438c8a590c4e)) (q (w 0x299251aca35147a 0x33453f4a3d9506 0x26fc1e44a7f8082 0x13cc53f82c09503) (w 0x9c40cb8803047a 0x20743f5870b142e 0x1ccc128896d1156 0x2a2e12e86f294ff))) (q (q (w 0x2662546c8df0de5 0x20ba547c04109e6 0x14944c74a7f94fe 0x28d453f87ae9523) (w 0x3fc33d81d2946b 0x29663d08a588cf7 0x1ba253fca0f0f49 0x237c1378a93816a)) (q (w 0x28d4141881b149e 0x293c5198790949f 0x193251aca350f5a 0x5441568a4f8ca6) (w 0xd45414a958296 0x3240c986391507 0x1b8c3428a1704e2 0x2a5415682510f66)))))))) (q (q (q (q (q (q (q (w 0x289c52187b90dc6 0xfdc07f4a9584a2 0x25bc3db4a978c0a 0x25b450b82fb01be) (w 0x544321869b1156 0x289c3dc86e30296 0x10451e496f84a2 0x47c07e828a944f)) (q (w 0x1cf43db897f014e 0x2a544b782510b8e 0x28f652186210f96 0x1c7e3dd80110e3d) (w 0x17f454ac5430a76 0x1ef254cc5f90ba2 0x28f60f48a99147a 0x15f254dc4f30f6d))) (q (q (w 0x289c04081b903ee 0x1edc02084f306ce 0x1ee43bd823312de 0x290c040c7bd0f66) (w 0x25be2ca826c83ef 0x2a760538a278bf2 0x1efc3e283d711a9 0x7dc12888ab12da)) (q (w 0x20651e80810f82 0x17e20fbc6210f95 0x32404b4a3d911e 0x20438d409786f6) (w 0xe1c2cc4081946a 0x2a862798800953f 0x2a8e02084f30371 0x54601d815101d1)))) (q (q (q (w 0x2a96224844f11b9 0x199c0e980ff0521 0x199e02e86510cfa 0x1e5c51a80810f8d) (w 0x123c2604081946a 0xbe2553c19909aa 0x1f2217cc63f0d32 0x180a040ca350102)) (q (w 0xbcc1834a358aae 0x2aae2a986909553 0x2ab61b483611549 0x1a9a557c35f0911) (w 0x2792558c40d0826 0x15a2559c2330a4a 0x2ad626184c90442 0x245a55bc5c71469))) (q (q (w 0x1043db4ab98b8e 0x2af60a9874c9577 0x1d0c46f80b50d75 0x2b062848566957f) (w 0x130a561c6330d51 0x8c0724ac58a9e 0x133440b4ac7804a 0x173c29b85fa9593)) (q (w 0x1ac030824a9597 0x2b3e26d88b6959b 0x2b462a985150aed 0x2b4e2bd84730c0d) (w 0x2b561bc840d0731 0x2b5e28a84910949 0x2b6623d856f0c0d 0xb0a56dc4f313c9))))) (q (q (q (q (w 0x7ac4a24add82a6 0x4400786c083d7 0x2b7e29186a0928b 0x26324d9c9b30ae9) (w 0x97c3604ae1819e 0x132a571c8df04ce 0x2aa41e544cb831e 0xb6c272839b06ea)) (q (w 0x1dac062876306ce 0x2b8638a8ae1142e 0x1b04572c25f04d9 0x29c5704ae791ca) (w 0x1d6448a876f15ce 0x2b8c15085ab0b5a 0x1d743b68153057e 0x19fa570c7150c4e))) (q (q (w 0x1d9c4a2467f8b3e 0xf5c09e846a928b 0xd2c24684890242 0x173c2e88945067a) (w 0x1db439b85fd0bf2 0xa8415f446b82a6 0x17444a285430eb2 0x11ac2fe85f90b9e)) (q (w 0x291457087150bfe 0x1dd43b98ae10eba 0x206040875b0ed2 0x12ac235c2e10d21) (w 0x127c1cd448d95ae 0x61c31a837b0b16 0x11ac4c54ae182fe 0x18d2235cae115ae)))) (q (q (q (w 0x95c12c839b05ca 0x180a235c46b0b12 0x2ba62e38ae38ab6 0x15f42bb83651555) (w 0x146429586909557 0x181228cc2331556 0x2bae2e3852b889e 0x2bb616582cd0b15)) (q (w 0x2bbe1aa83530c01 0xada24ac4950d21 0x4ac30242b7812a 0xe6c19a82e895e3) (w 0x1a3c31a837b0732 0x1812579c64b0c9a 0xada57ac5c70262 0xab414742b787ee))) (q (q (w 0x5f612b817d02da 0xe621fbcad508d5 0x241a235c37907e2 0x1adc22b899f066a) (w 0x4c40714af78d22 0x53c1604af98292 0x2bd40714afb8476 0x162a57ec5c715e2)) (q (w 0x32c16b82fb092a 0xd9c186830b06f6 0x18d434c804112e2 0x2b1c326863f15e6) (w 0xb5e2788ad515da 0xafa24ac53f0bf5 0x28343484af38292 0x11d423882c71412)))))) (q (q (q (q (q (w 0x2bbc1cc839b0826 0xab41454a0995aa 0xdec28c80ff141b 0x13c450485890596) (w 0x1934331864b0d02 0x2bf42e38aef15d2 0x299228ccad5158e 0xe6a504c0e9006a)) (q (w 0x282257fc2cb058e 0x2bfc2e38aef0a32 0x2c0e23584569603 0x2c162e388ab0c0a) (w 0x194435b825115fa 0x171c5778ac715d2 0x2c12580cb0115fa 0xce429a4b058d66))) (q (q (w 0x18d400f8183073e 0x324582868315c2 0x60e0b58aff0b8e 0x60a29ac6350ce5) (w 0x15ec0dc84f904a2 0x2b1c278857d036e 0x1ec072815115fa 0x60e01d80e900fa)) (q (w 0x11b457b46839602 0x154c316864d0ca2 0x2bbc2ff85a915d2 0xcd420e4ae18b8e) (w 0x115c1bb89070732 0x192c32886af0d6e 0x1ac420e46af88d6 0xe6419a8af78c7a)))) (q (q (q (w 0x2c0657f8377120e 0x2c161cc83350735 0x180c57d846b15c1 0x2bf457f86830c0a) (w 0xb5a341c5c7158e 0xb5e002800104b2 0xa3c2bb82330559 0x1a4427f850509f6)) (q (w 0x2bfc2c58b0501fe 0x11da147c66315aa 0x2832282c3650826 0x1a4407f82910396) (w 0xa3c1bb845b0a0a 0x2bfc278866315aa 0x2bfc1fb82d704a2 0x1934325868109e2))) (q (q (w 0xa3e56386510d6e 0x172416bcb050d21 0x2bfc326828f0b02 0x6d2147cac715aa) (w 0x15641098499093e 0x127417443f7845a 0xfdc2bd857706ce 0x8b431986a10d1e)) (q (w 0x13fc27d857687ef 0x9642c583f787ee 0x126611680050002 0x5be0c8816f0369) (w 0x127e01a801f0371 0x5be116816f07ed 0x15dc1b3851505d1 0x1a8434785550af6))))) (q (q (q (q (w 0x162c12b86390c62 0x2c1424c849f02de 0x2b1c56a8aff0736 0x3fc0be416f845a) (w 0x2bfc3208191036a 0x5f6345866915aa 0x1a9a1fbc197036d 0x5f656a8aff02fa)) (q (w 0x155424cc9c90aed 0x141401a817c89f7 0xddc1bd845b07ee 0x13c45638ad502de) (w 0x9c20b7c6b3045a 0x83c143417d8426 0x38c0da82ad012a 0x15dc23a84a10a4a))) (q (q (w 0xe64174817d0af6 0x13c4116839b093e 0x18cc34786a70d16 0x83e56a8aff160a) (w 0xd9c0db82130af5 0x5d21fbc22d0082 0x190425081cd0322 0xba40be820f0aee)) (q (w 0x127c35386330d1e 0x15fc2c0839b160a 0x2b5457f816f0b06 0x13c41fb822d158e) (w 0x15f419b839e82df 0x5bc34883650826 0x13c4147822d09f6 0x2b5457f83910f72)))) (q (q (q (w 0x5d62c48a4a82df 0x6461a7835308f5 0xba20b7ca5302dd 0x190434782570fc6) (w 0x162a0e6c6a70c66 0x140c2bb420f926e 0x614156828d0366 0x1a3c1748ad70a2a)) (q (w 0x95c31c86310d0a 0x2bfc1cd81cd041e 0x19040e482ac839b 0x1c34441c98d16) (w 0x1a9c0e581cf055a 0x1624148828b0392 0xa1a0e4caff039a 0x14940da82ad02e2))) (q (q (w 0xba40bf84a50ae2 0x18cc34586410d1e 0x16042e4839b0d4e 0x13c40e485830afe) (w 0x11e42098a5115fe 0x31c096803508f6 0x25fc07180e90262 0x2b1c0b780590296)) (q (w 0xb4c2cc40c795aa 0x144c1b7857c82df 0x18f20e4c5fb0d52 0x107435886510aaa) (w 0x73636285628397 0x72e11e81cb0931 0x158c0db81950319 0x1b1402082db1546))))))) (q (q (q (q (q (q (w 0x192c02e866d0392 0x7220c6c49f0722 0x95c12c80410c62 0x8441098291036e) (w 0x17ec2898577031a 0xc542e583f31466 0xe641cd849f0396 0x63611e8aff0722)) (q (w 0x192c0e4817512e1 0x8f4278849f158e 0xa4433480fe82eb 0x15dc2aa82110d4e) (w 0xe7c0ba85fb0a26 0x16041bc837b0396 0x2bfc1c8818d0b12 0x5d62788ac7047a))) (q (q (w 0x636198832f073d 0x5d42fd85130afa 0x5d6278823d0722 0x15ea0cac14914a1) (w 0x5d40e4c34f06aa 0x5d6278823d032a 0x5d40cac8f50f95 0x53c07440c7818e)) (q (w 0xec0a8819502eb 0x31e0408683018e 0x16a40e5c28304dd 0x1b0a108c0a7041f) (w 0x39a116c8e515ca 0x11e212cc0250046 0x9445764287881a 0xa3e05381ca851b)))) (q (q (q (w 0x31e0408211018d 0xdec1cc847514a1 0x846278823d0afa 0x842156c14d14a1) (w 0x155435042119392 0xba631a86390c9a 0x72c18ac0b50dd5 0x5c0db433782d2)) (q (w 0x94414843f7836a 0x3fc2e48503083b 0x84c32686630d22 0x15dc1b282e907ee) (w 0x144c19b89550afa 0x16a456a82110bf6 0xab439186cf0e3a 0x1c6c11e84f10e26))) (q (q (w 0xe44311872b051e 0x2bda108c5a90e6a 0x11ac1cc82ad960a 0x197c06a8a16866f) (w 0xcdc22b837b0d6a 0x2bc4302846b1602 0x154c14785c70582 0x8f4316846d0c06)) (q (w 0x17fc391871d0b52 0x42108c2110b8e 0xdb432644fb92ee 0x12d227fc57d1556) (w 0x174452d45558a7e 0x1c6a2acc7250b9e 0x31e04080c70422 0x1e9c108ca530e31))))) (q (q (q (q (w 0x5d2340c7b10c46 0x171430246838076 0x156c32686af0d22 0x15f42bb818d0aa6) (w 0x180c2ad86ae8d13 0x144c2fd85b90c0a 0x11b452881490d12 0x16a4278823d0c5a)) (q (w 0x17fc3cf87990dbe 0x1a042d4828f0d06 0x2d43cd46818e32 0x1a260bf84a48d07) (w 0x20406386810f2d 0x8cc11e877a818f 0x1ac654c877a8d03 0x2bfc50481530a31))) (q (q (w 0x14662e38aef0306 0x115c2a9837705ad 0x2bbc302860308d6 0x1af4326851915fe) (w 0x2b1c57481830c86 0x2a742e38aef15fa 0x84c0da4183948a 0x89e2e382270c06)) (q (w 0x1c7a16bc4af0f85 0x1e7228cc5cf0ba2 0x1ea411981851546 0x17f452c853d0ef2) (w 0x17e42e785d114ae 0x31c04081830f42 0x2a94244872a8307 0xcf403c8605088a)))) (q (q (q (w 0x8cc2a4857d0372 0x171c39186cf0e3a 0x17e42e785fd0a26 0x1c9452e8717044e) (w 0x1cb4119818515a2 0x1c5c2ac832d0a7a 0x17f439285f914ba 0x1c82113c719148a)) (q (w 0x31c0c1822709ea 0x29ec3de40c78102 0x61c53241838c46 0x12ac197836e844f) (w 0x192c35482271546 0x2bec2be846d0292 0x16a411e862d0582 0x20243e646a995d2))) (q (q (w 0x201c3ea82268f9b 0x1bdc35487bc844f 0x20c428988070faa 0x28cc3de41838306) (w 0x20a429f86a98f0e 0x92c27d41838306 0x43c36e806b00c2 0x13c0928121016a)) (q (w 0x1ae3a487cd1012 0x89c13680a702a1 0xd401d8a6482a3 0x89e40387d50372) (w 0x2b5c11f8aa50c09 0x1f5437b8151044e 0x54657485c7100e 0x17ec2e785d100d5)))))) (q (q (q (q (q (w 0x1e8c0c187a30d52 0x60e27a87f680d7 0x280c244406b80d6 0x14f44148151104e) (w 0x17443e6832d067a 0x17f42fc85950b9e 0x60c3938a3d0b8e 0x31c3d1872700d6)) (q (w 0xa0c133406b8102 0x1bcc0a8c25d018f 0x2042d481cb016a 0x4400786f28307) (w 0x26841b74227903e 0x8fe2bb857d0426 0x1ae03581830ea9 0x2b5c24685230d21))) (q (q (w 0x12360668a168307 0x1aa6136825f1515 0x23d60dc816b036d 0x17242e58b050d4d) (w 0x61c0dc49378b02 0xbbc25a4971806a 0x28260a7863e9343 0x28361388a4104e5)) (q (w 0x200a4b9c03512e5 0x8bc5374a4b861a 0x29764e4895494b7 0x1a44545c5510979) (w 0xbdc2c284130342 0x33c1cd839f04e2 0x1914001801904a2 0x19d434c864d15aa)))) (q (q (q (w 0x125c2c54a998c7e 0xddc0658a2304ae 0x11ec209845b0d22 0x2a6401b836711e6) (w 0x194432186b7126e 0x1d7c36b87650c9a 0x54c074898d15aa 0x263452e80cd14b6)) (q (w 0x1ddc1c886230eda 0x1abc4a681748197 0x2bf4316860508da 0x32c2ff85c715d2) (w 0x1dd436b87650b52 0x1d7438a85a9051e 0x29143b440cb8ed2 0x2bac11c84fe82eb))) (q (q (w 0x12243b68449154a 0x181430184450aa6 0xcb419e85430eb2 0x173c2e88513128a) (w 0x1b5c3b285f90bfa 0x5d457485c70ebe 0x2512065c0cb0eea 0x13bc3b141758ba2)) (q (w 0x1ac3ad80cb051f 0x1c0c46e40818102 0x2372065c8130fc2 0xcf63c186db0efa) (w 0x125e5638aff11b9 0x1b9a381c2a314bd 0x16a40a8c0b502a2 0x288e2d481cb0e7a))))) (q (q (q (q (w 0x144c2f289830969 0x1a2624986889307 0x296e1a783550ae9 0xe5a52ec24f04d9) (w 0x11da54cc2cb058e 0x179a54ec34f06a6 0x2b4620c8aab8a4e 0x54639e81510395)) (q (w 0x2b863a680b50025 0x180a20dc6a30835 0x1c0c51146a38aa6 0x53c1614a238102) (w 0x2bb6053898295d7 0x1eda57ec379072d 0x2b940094b0185b6 0x2c2612e86c2960f))) (q (q (w 0x6640db4b0b84be 0x2c3e12f86ea961b 0x9b412f825d0dd5 0x2c4e053839e9623) (w 0x2c5617281871315 0x2c5e12f825d0f35 0x288c2d4828314c5 0x2c661188adc9447)) (q (w 0x278a58dc0cd01c5 0x1cfc46e4b1d882a 0x124c31c4b1f8da6 0x2ac31c4b218d42) (w 0x2c9605a868c9647 0x1fca593c4910945 0x2ca61a78351060e 0x6d2093c1270515)))) (q (q (q (w 0x1f8a595c213041a 0x2d436e425784ae 0x49e09382be8fc7 0x2cb6094813108f1) (w 0x29fe222846114fd 0x12ca597c4911125 0x2d43664b3185aa 0x10542f54b338ea2)) (q (w 0x1ff259bc5c1166b 0x166259cc4eb09ea 0x28121c5c38b04be 0x10544e14b3b8a42) (w 0x97c12e86e8967b 0x2d0605a826c967f 0x28425a1c5290bd1 0x17aa508c62507ae))) (q (q (w 0x19a43534b458822 0xa2414584fd01fe 0x128c2c283968cd3 0x2d2616d84ed168f) (w 0x2d2e2cf83d70b5d 0x13242618221034d 0x14bc4494b4d8b3a 0x2d46290887e969f)) (q (w 0x128a5a9c44b0c01 0x2cec16d8b558afe 0x2fc4e54b578a42 0x25d42c3896c96b3) (w 0x95431a497589c2 0x8cc4b24b5b84a6 0xdfc4444965830a 0x14745974b5d86fa))))))))) (q (q (q (q (q (q (q (q (w 0x2d7e2c18602965f 0x79a5b0c5c70f5d 0x40c14d4b6382ee 0x9845004b6584c6) (w 0x2d9e5b286f31403 0x23ea5b1c21916c5 0xf4c4594b6984fa 0xa8c5314b6b8b3e)) (q (w 0x2dbe0a682be96db 0x295a5b8c4ef0f39 0x13243d54b73886e 0xb3a5bac18f0332) (w 0x9ac4de825f04ba 0x22fe45f84ae96ef 0xbc25bcc31d05e1 0xd0417845f58bea))) (q (q (w 0x18842d94b7b875e 0x2dfe12e832696fb 0x2e0621686270bf1 0x23624bec27f12f9) (w 0xf8c2db48d984fa 0x25d617a89749707 0x2dce3d0842516e5 0x25fa5c2c6271695)) (q (w 0x173c5b94b8782a6 0x2dca5c4c5f70bfa 0x29665c48a590a76 0x295a5b9c5cf14ad) (w 0x17f42e885cf0862 0x21d25c4c7a10bee 0x2e225c5c377071e 0xd0c52b4b898c4e)))) (q (q (q (w 0x164c2e885cf075a 0x134c4c94b8d8f42 0x264e44b875a89a7 0x289a5c7c38f145d) (w 0xe6c053873b086a 0x189c5a587a506ee 0x1e745c787a905b6 0x10b45c685f8944f)) (q (w 0x2e2451387a307ba 0xf8438c4a278c4e 0x2dca5c6c7a31713 0x17f42fb8429087a) (w 0x1e9a5b9c73b0f42 0x1e5c11e8a2715b6 0x2b6e3ce8b730a26 0x15da44dc27f1135))) (q (q (w 0x13cc2bd4b738a4a 0x111423d4b9186ce 0x2b6c4c94b938c2a 0x166c4ac87b09327) (w 0x167c3d2859d0f56 0x264e4c98a270f4e 0x1e9a56dc3770775 0x167c3d587a512b2)) (q (w 0x29f24acc7b10b3a 0x10941d74a7d86da 0x193432982aa972b 0x2e662e288dc972f) (w 0x2b7a5cdc3810759 0x25642da4adf8a2a 0x256651389930c42 0x54c5cec2410581))))) (q (q (q (q (w 0x2e86209847c973f 0xd9c2ad8553154a 0x2e9611782c09747 0x15ec01982250389) (w 0xd9c529875b061a 0x1c640a98b9f1746 0xf4c3d1879707b6 0x1ec44ac89ed0f3a)) (q (w 0x289c3d389930c42 0x7163cf87990dbe 0xb5416d84b30f51 0xf4c3ce87a3038a) (w 0x2564513862113da 0x170c5cc41c59326 0x2e8e1b3879c9733 0x154c5a94ba788f6))) (q (q (w 0x103423b4b538b86 0x2eae2ad86069753 0x19345a98ba90d21 0x1e8c1b385051756) (w 0xf6c1f0879d0f4a 0x5340a981550e32 0x1e643cf81c5174e 0x18843d887a70dbe)) (q (w 0x264c4ac8a270f2e 0x19340aa847a838b 0x2d4e36f879f1756 0x54c5cf8ba51549) (w 0x2d4c4f683db0e32 0x1b7c3cc879f0d22 0x2d4e3d383670f62 0x24543bc82370af1)))) (q (q (q (w 0x1ea45a98553110a 0x1ec43d3836709ca 0x256451387970c42 0x7163ce81c51326) (w 0x11dc0a9840d1719 0x1e9c2248ba308f6 0x289c3cb86210f62 0x2e222bcc99312b2)) (q (w 0x141423d87a302a6 0x1e9c1b289590f2e 0x54c5d04b53944e 0xf6c1e987190f46) (w 0x1e9c1b28b5313da 0x256451387970c42 0x5345d349599326 0x15e44ac81c5089e))) (q (q (w 0x1ec43cb8a270f4e 0x12ba0e2c9930c42 0x256655a85798a6e 0x13fc53e833908ed) (w 0x156c2a985c511ba 0x181c48b814d02aa 0x170c30149938582 0x12f25a9c56f14fa)) (q (w 0x35a5c4ca350afe 0xf2c1e281410132 0x9fc108875a8133 0x1e9c3cb81c504fa) (w 0xd9c23d41c5944e 0x12bc29e82ee8423 0xa9c15e4a278966 0x2e8616a84a2971b)))))) (q (q (q (q (q (w 0x39a4dec0bf1379 0x179a5d1c04102a6 0x14843d44ba78afe 0x26b62ab89ac9753) (w 0x28525d6c0bf16ed 0x155c4d54a15899e 0xbd41854baf899e 0xf8c2da4bb189b2)) (q (w 0xd9c26c89409767 0x156c2a988dc9283 0x2ede2de85e8976b 0x2ee61178a1d11ba) (w 0x237228bc517176d 0x11da223c44d088e 0x5541614bb786ce 0xf845174bbb8476))) (q (q (w 0x10545c54bbd939e 0xf8c1f087a70f46 0x2ef44e781c50f5e 0x16da4bac9750f56) (w 0x22ec3d24b8b87b6 0x1c6413f871912ea 0x103c2df85ea9177 0x2ef61408a6292eb)) (q (w 0x25f62cd862512f9 0x1c6445d8bbd0eb5 0xf5c1e348bb8f3a 0x2ac31a4bbd88c2) (w 0x18942d74bbf8152 0x2d2e3128b4a9783 0xf5c17e8b75036d 0x1b842cd86250b5e)))) (q (q (q (w 0x13225bac8bb0082 0x6643d58bc38b3a 0xedc17e81b7031e 0x1b8645d80410dc2) (w 0x63c0cc8a750f55 0x167c0e287af0b76 0x1ec40db86e10f4a 0x10452987a716ea)) (q (w 0x30446841c59176 0x33c17a89e68dc3 0x23460678ba29177 0x22220e2c4f30389) (w 0x11a253ac51b02fe 0x2640a083af07f2 0xf4c2cf8b6b1182 0x31407344698702))) (q (q (w 0x2dd63028445119e 0xefa0e2c23d0389 0x66413b4ba38b12 0x2f1e5ad864c978b) (w 0x54c5e4c41508f1 0x7160e2879c9797 0x18625e6c3dd0b5d 0x164c1c480d7027e)) (q (w 0x2f3e23083c5078e 0xbd41df858904e9 0x7143cb4bd1819e 0x5060a080d6838b) (w 0x22460cb81931121 0x28725e9c6b308b1 0x22e250ec2410a4e 0x9f45314bd587a6))))) (q (q (q (q (w 0x2db20e2c1c50eb6 0x166c5e64a6384fa 0x147c2f44bcd8c4a 0xf4c1d74bd78b7a) (w 0x9f445c4bd98702 0x167444b48b987a6 0x2f762c188aa97b7 0x15f25aacb550bd1)) (q (w 0x1eb203cc07700f2 0x7025b8c1c516e2 0x1a3c1734bdf831e 0x29643bc46318c62) (w 0x2c862488b2094b3 0x128a5f0c5870949 0x2f961cd8be38b0a 0x2f9e2de851b0bd1))) (q (q (w 0x35a5f4c9b70bcd 0x168c1e783c507b2 0xb4c16886d508c2 0x2fae195800f0022) (w 0x2a7a4cdc34b1335 0x5ea54fc5d70b46 0x89a5f6c21b043e 0x2cd25f7c5d30bba)) (q (w 0x26e45f485811306 0x15fc3004bf1882a 0x2fce17a844b097a 0x2ad25fac509095d) (w 0x293245fc59d117e 0x96c14d4a4d8e8e 0x2fde272857a956b 0x2360df808d0385)))) (q (q (q (w 0x6fe53e856f0a0d 0x12fe24784cf097d 0x185213cc25104f1 0x1b9a5fcc35d06b6) (w 0x2ff60bc8bfb84be 0x27f213cc0cf04f1 0x14ac3264bff8a42 0x3006290872c8a57)) (q (w 0x79a601c6210b61 0x2e41674c058436 0x1e1a603c3af075a 0x1e52604c7bd046e) (w 0x1e22605c7930c42 0x17e2606c7bf046e 0x174c55a4c0f8816 0x1b2405a874e956b))) (q (q (w 0x304e29089509823 0x305654288df0da9 0x28d260bc8fb16d9 0x237c5874c198b76) (w 0x15843014c1b84ce 0x307e2948950983b 0x308612f825d0dcd 0x16625bdcb7b0761)) (q (w 0x16ec3004c23871a 0x12602481c2984b 0x112c48b85810775 0xb6416f8888984f) (w 0x30ae44289509853 0x48a616c0c113a1 0x55423e4c2f8206 0x234024436986d2))))))) (q (q (q (q (q (q (w 0x12bc1d48a2c8093 0x23647488d90966 0x236626c855717e5 0x28b646f8a850dcd) (w 0xbf25f9c5970789 0x14dc2fb42fd8062 0x2e862898ba09863 0xca43e98c05053d)) (q (w 0x4260848263001a 0x20e23e9c53b0bf9 0x1b0a602c82d0702 0x9f45428c3391be) (w 0x6fe2b881be986b 0x208c008800f0d85 0x107c2158010986f 0x30ee0cc8bd09873))) (q (q (w 0x1ddc39a8c3d900a 0x1dda61fc27d04fe 0x30fc42e4c3d987a 0x167c41e859d10aa) (w 0x14ec2fb48558b36 0x235e13e88d6987f 0x1b0a620c1e1053d 0xd45e34c438162)) (q (w 0xbdc5454c458076 0xdec320869b0d4e 0x40c3614a8b86f2 0x7143d64c47823e) (w 0xbfe01882fe8f5b 0x2fba58bc25b162d 0x1e8452b4bef8bb6 0x29de3c28a7694af)))) (q (q (q (w 0xc5250cc5d51431 0x3043f143158176 0x195601486548fc7 0x4225a0c25f1681) (w 0x14e450341098bba 0x1dfe131877e940f 0x2d1204bc255012d 0x133c4d64b458b7e)) (q (w 0x19961308664935b 0x2c7a035c1ab00d5 0xb2c5ae4b1f8e8a 0x18c616386308597) (w 0x1142552c3531549 0x9c448445186a6 0x111e1a984469123 0x2ed253ec34f14f9))) (q (q (w 0xd4c5564b5d86aa 0x2ed61638c28955b 0x2aca614c0231889 0xd541744ab389e6) (w 0xcde1a9833685d3 0x8fa357c3530d5d 0xd3c0df41c98392 0x8fe1208bb8837f)) (q (w 0x9324c9c44b1325 0x1532124c24900c6 0x131a126c547063e 0x295a2a3c35906ba) (w 0x15362ec85d50bae 0x25a084c0090211 0x13945ab40978152 0x2ee601e89c496af))))) (q (q (q (q (w 0x72219bcaff066d 0xd3c5a941c9804e 0x311642a85ae96a7 0x29c2486c1071219) (w 0x2645bd4c49831e 0x13b45154c4b8702 0x276613089d89457 0x20ea626c94312d9)) (q (w 0x22440db4c4f9156 0x314e05389ca98a3 0x3142546ca851519 0x2132628c0a90156) (w 0x315e0c38c55945e 0x2a8a520ca4101c9 0x6dc520880318ae 0x29440a4814f18a2))) (q (q (w 0x1041c7881d0fd6 0x290640184f3047a 0x130a0acc66b02b1 0x104073466b8b42) (w 0x14b420b85ec98a3 0x2d3e26a8b4e98af 0x275a62cc25b1159 0xa6a4ebc0b102c2)) (q (w 0x1f7a62dc5dd020e 0x2c5c13647df8bb6 0x317e3ed826c98bb 0x482630c415073d) (w 0xb6c5f24c63820e 0x1f7a633c4e918cb 0x6f40bd4c6983ca 0x291621a8a44837b)))) (q (q (q (w 0x1124300856b08ed 0x1fc44974c6b8b8a 0x17ea3f8c1070bba 0x9a2497c53f0ba2) (w 0x2140294c6d84b6 0x1dda637c11f0246 0xfc4e24c7191b2 0x1f2c31287c0938b)) (q (w 0x23fe47f826c98e7 0x31d62fb83470bf1 0xbf263bc6210b9a 0x14842554c7987b6) (w 0x139c27987fc98f7 0x31fe5f682b898fb 0x31c43b84c8184c2 0x31c63b687630ed6))) (q (q (w 0x1dd2641c5410021 0x1db4642c76b0f6a 0x150c29d8010990f 0x1f2c46c87c49913) (w 0x31fa645c7c10f6e 0x4449a87df0276 0x1fc4130804f0096 0x3142646c1dd0016)) (q (w 0x14e46414c51819e 0x31f4272876e9907 0x324611e876c991f 0x1dc2649cc83040d) (w 0x325e3bb8c959832 0x215a64cc5d31199 0x249264dc84b0a42 0x249600589db048e)))))) (q (q (q (q (q (w 0x19924ecc1a313b1 0x2c3f8804f191a 0x32760498890991b 0x6d264fc2611159) (w 0x323410349339266 0x2b4c1604ca183ba 0x2ec520873295a7 0x29063e4882f1396)) (q (w 0x2fbc651c3470241 0x40414b829f042e 0x9845208775124a 0x323464f8ca11912) (w 0x80400587f103ba 0x20b2520c1dd191a 0x32863b4882909d6 0x2372652c2250579))) (q (q (w 0x10441744ca78252 0x32ae02081b69953 0x2ec3968c7d0ffa 0x5ec112818f1396) (w 0x323464982610402 0x32b600587f103ba 0x8040bd82150495 0xc146548630995f)) (q (w 0x4a42f382c7065e 0x160c12a84a3004a 0x9c44368277036e 0x5ec499818f030e) (w 0x5a4160857d0aee 0x1cc290823d09ce 0x7746468261195e 0x18c65208cad13b2)))) (q (q (q (w 0x9840bd8bed0351 0x2494332893383ba 0x32340ee87df0202 0x18c400587f10022) (w 0x1d8c64789789953 0x102c09280a70ede 0x9c24bcc7690bce 0x25e64bc8c8f8b06)) (q (w 0xba2658c0bb04dd 0x10642088577003e 0x52404b8be917ca 0x2fa2174c4e30582) (w 0x28443b68cb3882a 0xba43b98599071a 0x29c4b180bb0e2a 0x1d7c07e8169001a))) (q (q (w 0x16843b4876f0dae 0x63c039897904da 0x32bc6408225042e 0x32a4499820102f6) (w 0x324c64f8a4104c2 0x40449286650bb6 0x144c64681dd0fbe 0xba600587f10022)) (q (w 0x4942058c8f0bcd 0x1eda499c2830176 0x28443e0897996ae 0x272c4e98963071a) (w 0x24cc3de8261001a 0x1f0c64081a904ce 0x176c6498c9f1482 0x40449282e90a26))))) (q (q (q (q (w 0x80410b8bed0fbe 0x5ec0c78665191a 0x77400587f10022 0x774646820704c2) (w 0x199610a81a885d3 0x5ea3efcc3b0f6d 0x323413082010cca 0x24ce0d5866583ba)) (q (w 0x17640808925192d 0x7746468a01052e 0x328a499c9331482 0x199449282070202) (w 0x323449989db042e 0x1996174800b03ba 0x31a492c1470581 0x32bc04781250176))) (q (q (w 0x9841008207068e 0x276417481dd191a 0x18c433242e98cca 0x139c65587b68c63) (w 0x9fc318871b1267 0x5ec1338225031e 0x77464682610402 0x1d8a174c2e9195a)) (q (w 0x29c13885891376 0x1da40bd89cb031e 0x19944ec82e90ede 0x7746468c93193e) (w 0xba6130800b0fe2 0x17b2318c27d11bd 0xf5c17e47f1882a 0x28465ea82fc93b7)))) (q (q (q (w 0x1852640c3dd1889 0xd741ad88230c42 0x10d42fc4c8d90aa 0x10a40084c8f8c4e) (w 0x9441384c97887a 0xc644568a4c993f 0x1ae2651c3210646 0x130a654c1210206)) (q (w 0x32413a4cab8b3a 0x8d43264cb584aa 0x32de15e86910452 0x32ae1ac835d1955) (w 0x9d265cc23511b9 0x176415c4cbb8126 0x1b414bc29f052e 0x2a9a65ec25b00de))) (q (q (w 0x8c45c64aa785ea 0x170415285e8997f 0x330e2c1896c9983 0xf3a5e7c5a3179d) (w 0xb6c2554cc5818a 0x205c0c789f4998f 0xd641ae896d04e2 0xd742c684cc9993)) (q (w 0x6645644ccb86b2 0x16341ac835d031e 0x333e0aa8642999b 0x63c0cc89f5102d) (w 0xf641e380c504ee 0x33461ac835b06ba 0x285a669c25b115d 0x245c3d0880d198a)))))))) (q (q (q (q (q (q (q (w 0x164c2c685b90ba6 0x2932662c35906b6 0xc84191831919a6 0x335e04d826c99ab) (w 0x31a66cc4c3102d 0x17641594cdb84b6 0xd6c1ae861b17f2 0x35a5fcc06f00da)) (q (w 0x2fe266ec3c70712 0x2025fcc82310aa 0xd6c66e4cdf828e 0x69a66ec35900da) (w 0x32ac40b4ce182ee 0x1eb2672c8d919c7 0x30ec6714ce791f6 0x30ec5644ce38fea))) (q (q (w 0x1bc1ae825d034e 0x99c2c881ab06b2 0x33a63fa87251593 0x19fc40683cd07c6) (w 0xf340b08ce8879b 0x1c921e6c67f101a 0x338e1e6827f19c6 0x167c1eb8cdd0789)) (q (w 0xf3413f8ce3101a 0x33721e6c35906b6 0xd6c2d983c504fe 0x1c9266ec59f06b2) (w 0x33741ed8ce394a6 0x33943fa4cdd8f76 0x20445fc8cdd101a 0xc8c18c8a4d079a)))) (q (q (q (w 0x1d040bd43cd8642 0x1eb45a0825b0d72 0xc8c18c82a3149a 0x1bd4190806d00ca) (w 0x1bc65581a9057a 0x1eec11e85a90356 0x245425f88148353 0x32ac40b81990aae)) (q (w 0x6a440f86211046 0x335467141a9879a 0x1eec2d488690f5a 0x205c1e686271022) (w 0x32fc3c243cd9956 0x6a41e6881f097f 0x174c2fd41a98f76 0x2fe621a8a4c879b))) (q (q (w 0x99c14180bb1499 0x93c0d481ab04da 0x32ae19183210632 0x205c0c785a10999) (w 0xd641ae896d04e2 0xc645fc4cab9956 0x99a5fcc3210646 0x33241418cd5849e)) (q (w 0x33460d481ab19a2 0x6ac14188fb1445 0x33760a381a91036 0x18144a485c5194d) (w 0xd8c2ad855308a2 0xd342be857700fa 0x8f427887cf0de2 0x99a653c1a91036))))) (q (q (q (q (w 0x17ec47f859501e2 0x33743fa8ca70a26 0x2fe42428cd1101a 0x51c1ab835b071e) (w 0x20325fcc23d0582 0x1c9414187f51592 0x10b424283df07a2 0xb040a38bf91012)) (q (w 0x8f40d5835706b6 0x327c3d047f58352 0x29344668c99199a 0x2b2619083230632) (w 0x2d6c1cb82e31549 0x332420585891286 0x154c40685f90c9a 0x2b4c4c98cc50ab6))) (q (q (w 0x20245288155029a 0x1f3c378834d1592 0x6a440d823d09e2 0x208c3fa862d1022) (w 0xb8e0d4881f1956 0x236a3facbbf0d5d 0x236e2e185c50666 0x27d250ac1991429)) (q (w 0x1eea4fac35906ba 0x44c10042e385c6 0x2e343c28a4d04da 0xb8c19083230632) (w 0x1eec125823d04b6 0x6ac03780650526 0x1b403287409593 0xb8c25f8ad38dea)))) (q (q (q (w 0xc645268b650f76 0x96c14c83210646 0x2fe604d89ca897f 0xc840368ca78216) (w 0x8cc10087849957 0x154c5614cc5844a 0x15dc2be841106de 0x1f3c1a689fd140a)) (q (w 0x6a440d84f115a2 0x81c3c24ac385c6 0xec56185130a52 0x63c66281b70082) (w 0x202408986b902f6 0x32ac08188ad04da 0x16e42a682951046 0xc6412d8ac9097e))) (q (q (w 0x206c39282e309e2 0x335a01dc2850352 0x1b401d810f0146 0xa8c15e403b8642) (w 0xb8c38187ba8353 0x12fe4e58a56852b 0xc8c1908319052a 0x1b4653803b0176)) (q (w 0xc8418c829514ae 0x297c3dd403b8646 0xc6405a8a4c852b 0x97c13683210646) (w 0x2b262a584ae9587 0x1eec11e8b8d05c5 0x2b4c12d8296994f 0xc6414a82a314ae)))))) (q (q (q (q (q (w 0xb8c190806d0646 0x1bc3dd8ac30076 0x17b201dcca70f0a 0xbd41dd42958a4e) (w 0x8bc19a88dc852f 0x2d542f681290482 0x138c13982bd057e 0x14843e786f1069a)) (q (w 0x17ac1f9823e85c7 0x149c14582bd024e 0x295e2e082510bd2 0x1bc41a689cb0f42) (w 0xd3452b4ac38f9e 0x1d9a52bc7cf0de2 0x2d04028403b8076 0xc6410482030e82))) (q (q (w 0x14637a806d00ca 0x8fc1e884191011 0x51c0a4880d1416 0x18bc15f88ab08da) (w 0x16fc411840b0c2a 0x25442f685830b72 0x9ec28987250bd2 0x8dc3c288fb00a2)) (q (w 0xd6c1ae82bd044a 0xec3e786f1069a 0x6ec100434d8bc2 0x1ae465e811302f6) (w 0x9b447d80b50e82 0xa9c3c2874704b6 0x1bd40368065069a 0xa8c52b434d8076)))) (q (q (q (w 0x1bc41a687a08de3 0xec5b48a62869b 0x12cc1d482ee8ecf 0xec13e85b50632) (w 0xd361a687671586 0x1e823b3c25113e1 0x1f3e47d86f18de2 0x208c2d188ab1019)) (q (w 0x144c2f489510b06 0x1c941a68ca500a2 0x1bc43e7803b04f6 0x178419183191592) (w 0xae4305848880a3 0xa6440881150222 0x20243a08bf1197a 0x272c65180b5014e))) (q (q (w 0xa9c3d087850e8e 0x16442c680510546 0x1941ab835b069a 0x14637a806f00da) (w 0x1d0465e8113040d 0x1b40328b4104da 0x1d1c032c25b0dea 0xa8c15387a10f0a)) (q (w 0xc8c18c85e10a8a 0x16fc171411380a2 0x14842f485830b7a 0xb8e0898051102a) (w 0x167442a8a35102d 0x1c338818a869b 0x2da444187a0800f 0x206c02888150a42))))) (q (q (q (q (w 0x146089803b05c6 0x1eea089c52109a5 0x314c4dc405180a2 0xd5e12082c285c7) (w 0x15161ad835d13ed 0xf441e785a30c59 0xd641ad83c70702 0x1bc60a989ae8ce3)) (q (w 0x14440f843b0e8d 0x54c44387248deb 0xb043a384351022 0x14440f825b0076) (w 0x258c31189268e83 0x1b403289cb0882 0x17dc12d832100de 0x14440f831917de))) (q (q (w 0x1d0611b874080cb 0xa6c40688eb0571 0x17cc0538963133e 0x1d043c280651396) (w 0xc641ae8bef04b6 0x1eec037806d06b6 0x20242058051103e 0x2adc40b40658dea)) (q (w 0x63c41189f50e83 0x94440682710a8a 0x9b405382b3133e 0x2024205806f00da) (w 0x1f3e03287a10dea 0x63c41184cd0e81 0x164415982710c3e 0xd6c1ae87cf049e)))) (q (q (q (w 0x1e841ac806f00da 0x1d9c665474180ca 0x1d041c88ab7102e 0x1bd44048051103e) (w 0x22da032c0650f42 0x2d8c2a3881709ae 0xc8c2ff82b90532 0xc645f7806f00da)) (q (w 0x1eec3c2823700a2 0x208c3118a6a8647 0x1eec3c282370646 0x144c028881f04b6) (w 0xec47d827b0e4a 0x151e00c86448647 0x20341e3867107d9 0x54c07180c5019e))) (q (q (w 0xd641ad86231022 0x1eec2d48051103e 0x444654435b8e4a 0x28040fe809b0216) (w 0xd6c15c82990536 0x9ec19189cb014e 0x96c2fd85f911f6 0x1bc036831917de)) (q (w 0x14440f803b0642 0x99c2c884cc8633 0x2034455872504f6 0xd7455b881713ea) (w 0x9c40c7803b06b2 0x269c2a2432184a2 0x22ac190880d1046 0x237c472827b0e4a))))))) (q (q (q (q (q (q (w 0x1e841288b410d72 0x1d1c01d8051103e 0x1b403283190566 0x1734646406580de) (w 0x146028881f1046 0xd7455b834d19b1 0x206c02885c706b2 0x171c301405180ca)) (q (w 0x1be31385b280db 0x1443d08b690075 0x23e201dc0651036 0x2f6441740518502) (w 0x10dc52640659076 0x89a159c43b084a 0x20bc3aa8439084e 0x1d4c21d88568633))) (q (q (w 0xf5c41d4321905a 0xc22191c857108a 0x139c252434d85e6 0xd6e1c3890c86b3) (w 0x17d41d6435d8846 0x176413089d28a8b 0x10a429d8c368beb 0x1ae620a88728ce3)) (q (w 0x1c237ac03b10f1 0xec09b40718076 0x1c9601d8934826f 0x4210bc03b042d) (w 0xec00740118076 0x13ee01d84fa801f 0x29023a0c03b17d5 0xec64947478076)))) (q (q (q (w 0x1e1601d8c388ecf 0x32223d0c03b1905 0xec65647bb8076 0x199601d86648f9f) (w 0x325a174c03b05d1 0xfc422d403b8076 0x5041e2480988fa 0x20362e688cc8283)) (q (w 0x20ba408c4370e3d 0x211240ac8310c42 0x216a40bc6210c4a 0x251240bc817132a) (w 0x1f3240dc4290a76 0x207e2fc853b0852 0x208e42384350ead 0x21ce41384350e91))) (q (q (w 0x21e641f84d31081 0x121a443c88f1199 0xbfc1e248b78dea 0xb401883ca91d7) (w 0x24d611e82c2924f 0x12c617685410961 0xcac0078011059d 0x44009496385da)) (q (w 0x4436a4995801e 0xb4445949af801e 0x10ac1e88785001e 0x22ce1c485988f0b) (w 0x27c621b8425186d 0x175c4fac9630965 0xe3c159831893ef 0x13bc27187fc8633))))) (q (q (q (q (w 0x290619a83069417 0x166252bc4371329 0x2641d84a6b8baa 0x2b2629b84b49587) (w 0x133253cc0c514f1 0x107c3c24ad38aca 0x17343118614883f 0x1d5c33887948f0b)) (q (w 0x19c62fc8c750bee 0x102c1d780bd0ea5 0x2e4611e8b9097d7 0x258a5f7c5210e9d) (w 0x14ec4ca4bf18bae 0x206c3ac4c398f16 0x44364481b8e6e 0x57c0384c83801e))) (q (q (w 0x323611782bc9913 0x158a649c00f0dd5 0x150c2ac4c9789f2 0x2d92652c5fd1947) (w 0x19541854ca78bb2 0x32ae29c84b49953 0x32b62ea85d70021 0x10dc649c0111925)) (q (w 0x331605c816e997b 0x47a495c0c11255 0xe0c4864cc98076 0x332e05786dc921b) (w 0x17da666c7ed0a91 0x2c43744cd18ba6 0x33760a6847899b3 0x261216ec2dd072d)))) (q (q (q (w 0x332a671c2db13f6 0xd141784ccb817a 0x1744484896319cb 0x10ec05e81250b9e) (w 0x20ec55c87ae9213 0x33ae31685f899d3 0x8c40da4ced8816 0x1d2c55c873a99df)) (q (w 0xa44f386fa99e3 0x309c3ec4cf3804a 0xd4417c4c278592 0x2b6e2258ada85f3) (w 0x27b441282a31669 0x27b62dd89d50f6a 0x1c259ac429023d 0x27ae004810313d6))) (q (q (w 0x33d611e84f11325 0xf0267bc58d19d5 0x1d0a67cc0250052 0x10f461b4cfb85ea) (w 0x33fe03a815899fb 0x5341b085611731 0x11e423b86050c0e 0x8ec0ac4d0186d2)) (q (w 0x55a681c2bd057e 0xf843a4415780fa 0x11c415f4d058ea6 0x34262e386049a0f) (w 0x180c60e855d1549 0x56e0ad8c889a17 0x4a3b0c2d30ec1 0x11241434c89815e)))))) (q (q (q (q (q (w 0x34361598748850f 0x33aa687c07f08f5 0x17ea688c43b1442 0x33a2689c43b1442) (w 0x123c5a749ed93da 0x24063168900969f 0xe044718d0d075d 0x112c41b4ce9871e)) (q (w 0x345e202838c9a2b 0x5ea688c0bd1a21 0x10944084d19838e 0x346e2e38a029023) (w 0x3e268ec3670fed 0x2cfc1364d1f8056 0x33be0cc8cee9a43 0x348e328823b07ed))) (q (q (w 0x35432e866116b6 0xd542b082c9089e 0x130412a8943004a 0x25b45e2887110da) (w 0x16441364d258332 0x34a64e587969a4f 0x181a695c4df1a49 0x160c1388adb0976)) (q (w 0x2b6e22587690c0a 0x9b2696c3b707c9 0xf0c2644d2f81e2 0x5340aa8c9c8787) (w 0x250c23c827104e6 0xb6c3c04c9d953a 0x24c1cc4d318f1a 0x18d45ad837b04e6)))) (q (q (q (w 0x6cc6714d339532 0xc24239846f0582 0x2c5269ac2db060e 0x18fc3248045002a) (w 0x6e40a68155032e 0x5627582c1036a 0x1e0258ac2e5094d 0xf3a69bc79d1466)) (q (w 0xb442e38d399406 0x97c2cb8591162e 0x34bc1f280eb04ba 0x153c0c784c681d7) (w 0x327664e83989a5f 0x9b269dcaad060d 0x1ec6874c219842 0x34f600786ba9a1f))) (q (q (w 0x18d2075c27f01d5 0x35432e86611a46 0x94c12a81310ac2 0x25b46268bc510e2) (w 0x96c09c48718332 0x9b42ca89009a47 0x297652e82709a7f 0x31345e2886d0539)) (q (w 0x56214ec19909be 0x41c59a4c4d80fa 0x350619c84aa966b 0x3526a1c2e10c3a) (w 0x18fc699865f0002 0x61b48b2d0c9a 0xe5a692cd251055 0x196c0564d33865e))))) (q (q (q (q (w 0x5fc0c3837b0c76 0xb6c6718985072e 0x16ec5688b5c8c77 0x2e6423986048cb7) (w 0xc1c0d883610582 0xda459686550612 0x3ae0758cb086c3 0x55e23c815708ed)) (q (w 0xb4a6a2cc6d16d9 0x23326a3c0110656 0xf8407989090c5a 0x233607580bd04de) (w 0x20ec4e587030f49 0x33d2484c0bd07aa 0x309c67c87b5103a 0x1ed442b4cf98896))) (q (q (w 0xf841ea890919f2 0x3ac1ea88cd190a 0x23343da87c89213 0x3ac1ea89090f7e) (w 0xa8c5148d029213 0x275422a8b590f4e 0x1f0441988cd108a 0x242440786ff0eda)) (q (w 0x3ae06c80eb07aa 0xe1c220862d18e9 0x1cec2e98ceb1a46 0x23363a885a51466) (w 0x18ec205896f19d5 0x1cfc3698d3f0e9e 0x24263a184f50e92 0x2c46a4c8df0d95)))) (q (q (q (w 0x233439c890901e2 0x1d0c27a887101b2 0x36436987450e7e 0x94013827681e3) (w 0x24264f48602804b 0x34b407580f107c9 0x196a078c0eb0ea6 0x1124227874306d2)) (q (w 0x16ec20a89d50c06 0x1cfc3a483e58eaa 0x3c607580f10da6 0x264a667c14d199d) (w 0x28bc3a784ed047a 0x1d1439f874b0e86 0x1d2a4c9c3db0da6 0x264c0784d2d8f6a))) (q (q (w 0x3c6075873701d6 0x99a4c9c34105dd 0x1e5a6a5c25b04fe 0x1cf26a6cab911f6) (w 0x348a078c0eb01e2 0x33ac205839706ea 0x6145484d4f8ba6 0x3ac078874c9aa3)) (q (w 0x1cfc67a874a81e3 0x341439b86d30e8a 0x3c41ea838f01d6 0x295a078c0eb0e7a) (w 0x3c43a64a57884a 0x16445f940eb81d6 0x16e467640f184da 0xb725f9c605176e)))))))))) (q (q (q (q (w 0x19341398b5b0b12 0x601283690002 0xb0411d81b11951 0x20d8c47108de) (w 0x65c0c981b11532 0x2fcc1a9844f14ba 0x334c69b8d2b09ea 0xedc05d80d91a7e)) (q (w 0x16e450183c48477 0x102c6758cf70b26 0x212417f87ff0c76 0x941db8d2b0fca) (w 0x34d43f042dd9672 0x33b443a43698592 0x18142dc85810b8e 0x64c0d8800088df))) (q (q (w 0x2974000c353032e 0x334c2378369089e 0x3641db8d2b0176 0x31454043699672) (w 0x1e742378a17088a 0xb742d2836919a6 0x3ac11d80d90176 0x27545b086048477)) (q (w 0x1eac1518b1c85bb 0x2a64000436990a6 0x2974000c1970362 0x11be2278d2b09ea) (w 0x9ca31dc3f70089 0x1f96127859713c2 0x11142d2887584da 0x8ec66982dd06d2)))) (q (q (w 0x2ec07580d91a56 0x28cc3c3423b876e 0x2ec6698d3f0f46 0x20ac26f8d2486d3) (w 0x2a945cc87e893c3 0x65c0d8836105b2 0xdd44e2844f04e2 0xf1c1e487f705e6)) (q (w 0x285c30280c5088a 0x272c3d182510b8e 0x3ac1b48ca11052 0x201c3ea86f70176) (w 0xedc4f085a5096e 0x1b181b2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1159777601648112637008781398936091987103957016),(3,163421384845592134983488684036),(7,128657491853459),(8,128657491853475),(9,123156175143008),(10,1349332574705952406050974701346635543895801862),(16,10872832007),(18,7),(29,1139539363417579677),(33,9740061028098951421956),(34,9740205143287027277828),(35,9740205152083120300036),(36,101166412513432),(40,1139547610023272601),(46,14942214005766452543494),(50,76171514105143635567362132),(53,66498742336049359281422377),(54,8523726907),(55,9335174032859279851704),(56,95668115996806),(60,59380607361033),(64,66498742336053757865033852),(70,140754200338601),(75,46730989215763),(76,74356907868128918665101461),(79,10403119255),(89,990910679572750483),(99,136351388598424),(101,564532698138107373520033136656),(106,10256777031044749778962),(107,86871620378770),(117,9371954915069270368383),(120,999917878962077844),(132,120409074008211),(137,563006585048834121),(147,4501298320950218342431),(155,75564763609927145485369478),(156,1139545959749345458),(160,609131789255712101704511185042),(168,136350717378624),(171,1967626492089769514082201051004934),(172,237708063293524588112805756934),(173,783714856385847430),(183,9224480020230516654214),(186,9335183033460055146536),(190,7449493551),(193,973052306676266550019525984292),(198,46734680629268),(200,6510207008),(202,1157564200911634496),(208,10847144907794660253730),(211,95668787273890),(212,68723839295536),(216,1557204809251609730701787175781123455591768671221705089065),(222,6826097041476037140617),(223,166074080067982920634036317751200314540038),(226,16711630906),(228,2190757757739575665019350268755984),(229,136350717378708),(230,14905536726140376105006),(245,38385608647793190537371685),(251,1157564209166270528),(258,995408229403304106),(263,92369178493049),(264,53332622778400),(267,105015240040582),(275,1135035763589218428),(278,17046863998),(285,190088020704964032000716483043675772035786920694390825),(287,20771013044145257318815126102156230662),(289,1582186420220897410657437207363590),(292,11879678120),(294,138554371768492),(299,549494685379813411),(300,2147688455),(316,47832715542553),(323,572010485097603104),(326,8187830331),(327,92367097765928),(330,68725651382332),(331,463922444504809545),(334,572023680042459177),(342,20605184107796781495969785073182982164),(345,139103926198485),(346,17047216314),(347,235228555994759613458237407236),(354,10872832067),(357,262469585527588075253608267780),(359,108312768168070),(360,13355991186),(361,116009349562502),(363,15838511168),(366,138550948388958),(369,842241856305274962),(371,11953868503918762827780),(372,102815948365981),(373,11953940565911115702276),(375,14228750533),(376,15302492357),(379,179226167279687),(380,30830265051100522454581254),(381,179227241136199),(382,1753287),(383,1884359),(394,89070979162136),(395,14942340130748496445506),(396,128657693253756),(397,112710814679174),(400,1117014211945234516),(401,9298136362446528184406),(402,120407396073606),(403,129203489095814),(405,128657491853447),(411,37480611550194927575646228),(414,425883413369146834369548369936),(422,896273505350877192),(427,35738154696721),(428,486444291670220836),(429,8191345281056015605917),(430,8302034752697527656605),(439,12396644407632368042000),(441,14027423888),(453,137455464046739),(454,981902380739747986),(456,139105066270805),(458,3837377677628765667349),(481,9076838535090463727782),(483,999917878962077846),(486,139104060407995),(498,623968932592706519706727096326),(507,468400752277372933),(511,995415926722871430),(525,262472305979671137239970709570),(526,67074169061402),(527,74357571995958167096451285),(547,2150175607069896720337866078683142),(552,2576128491667288936085706539925510),(555,12913153249393756520478),(556,12913288357932669026334),(557,12913288357382577635358),(563,1008928926708973726),(564,76775977033002188277334168),(565,52232909922324),(567,201468265166040407034435039281862372827160),(581,131398619496496),(582,3959676953),(586,1139548160047939757),(587,17614096571487847502423012084151386128),(588,9335178522157537624112),(591,3837233542096906035205),(600,125908377247917),(607,1053962173263544378),(613,1108012515214614567),(617,486445391383535689),(637,71335257415371104779002013),(639,172881389083390622154782520503118493630470),(642,53332622876749),(651,8389484604),(652,139105066909760),(661,970583378695953346030236467206),(666,10883876259756947587076),(674,633901773896604304574244364498),(675,193140409339130255956431208457),(678,140204578537530),(682,139103590449325),(684,1139548708125474840),(689,13503584176538450182190),(691,131407344877742),(692,139654017663150),(700,16980467941),(762,1148544912666878115),(781,1153061708313116862),(782,50583374045252),(792,16711491747),(793,14352044320389790793794),(794,14499438098204019703812),(795,1058443780578132131),(796,14647012050793696116740),(797,5354813648654648176182131672875017),(798,14794766178158820032578),(799,14610172612439680614406),(800,15089733908562725355524),(801,15089787958356128956422),(802,193140408490553001469529890820),(804,3252489),(805,14351918195407746891782),(806,14462598659850004201478),(807,3219733),(808,14794640053176776130566),(809,3219773),(810,3763523139640452431888),(811,3219781),(812,3252501),(813,2576175538224595779991507235373062),(815,3252503),(817,3219739),(818,1035930730243580061),(819,11145132046658270135612322542753264408291493150726),(820,166075907614470545595699793420136657174546),(821,140203706343622),(823,3252517),(824,9445877019149641695276),(826,3252519),(828,3219755),(829,2150158261098418866108090116431890),(831,1153058408905760952),(832,11543126057),(833,837758601670074426),(836,486445941138989091),(837,3350845),(838,10872832079),(840,14499618272979467206722),(841,3252549),(842,3318085),(844,3252551),(846,10469974121),(847,3318111),(848,14610298737421724516418),(849,8523825259),(850,1139532766214004890),(851,15053020595190753755202),(852,16912646268),(855,2515256504055474295104290190131206),(856,1153060607592235052),(860,4612140935321771196489),(861,10872832072),(863,94568872820780),(864,92369849565224),(865,139648849559678),(868,125355198398564),(869,10872914066),(870,126454710026342),(874,117658617004118),(878,116559105376340),(880,1013428677710069917),(883,10872832064),(884,136350314676344),(885,89070643593240),(888,436884902009741337),(889,138549337931900),(890,1013405584475791494),(892,7859015606219693621292),(897,68723839295529),(911,128657491853376),(914,1148522920890466438),(928,77077655090088882574966870),(931,842268249014116476),(944,8117526748223207784582),(947,8449590665596907053196),(959,8117526761969183522950),(962,9408979023553500029150),(973,102265454215226),(976,1067479020399337635),(982,12483231802),(986,69827377766487),(989,1139541012483776675),(998,1053962173800874068),(999,6899861495923641974825),(1000,65894279507321682803384404),(1001,1153060608600146093),(1003,1026913082406707240),(1005,990909029164671124),(1007,463918594670272537),(1009,89070979162196),(1010,1108007568621101235),(1011,135802438246554),(1012,549497985189953586),(1014,1067470223769706644),(1016,563009333559468092),(1018,4382265227517923221590739509708530682389725190),(1028,866596112242180292797012377630),(1030,1153061709319676061),(1032,1139539363417989184),(1034,9482747966750614061140),(1035,1157562001888608352),(1037,76473302842723912737194024),(1039,5192923331761314468430139832377428),(1041,1144053408405110880),(1066,16712130686),(1070,2023608),(1071,4362567725),(1072,4362559533),(1073,6308945942),(1074,6510272543),(1075,57181517660207),(1076,6912696361),(1077,47834259308569),(1078,811046),(1079,60480119693350),(1080,21103604058725962131971427563536056326),(1081,1139532215987470420),(1082,1108007568621101204),(1083,136905708208297),(1084,69521647352004485703180361),(1085,71333670855769177309012108),(1086,563017030878896187),(1087,68726725025851),(1088,9150418323259165704328),(1089,68726724984891),(1090,1876077),(1091,1153060607123234942),(1092,2150158270771006118228631549427716),(1093,1458197),(1094,129757741818061),(1095,140754468954238),(1096,193138594917351635189179219972),(1097,3984965149814423920681),(1098,486445391383207977),(1099,140754200477865),(1100,117110337847449),(1101,1153058410315030681),(1102,53330676514841),(1103,140754603155640),(1104,37783433161278111927910445),(1105,11342651540),(1106,14295572633),(1107,1062946280693801105),(1108,121504424476780),(1109,5838880793),(1110,14295646365),(1111,11946664089),(1112,140754603155625),(1113,1126035161202704531),(1114,1126035161471426738),(1115,633893310382813303043425280134),(1116,136903627808937),(1117,463918596079820825),(1118,14295695507),(1119,1144051210053787846),(1120,9076770979996407218326),(1121,1121531561441165465),(1122,136905708183705),(1123,140754200355000),(1124,9335174021313602404500),(1125,140754603188460),(1126,345768926657632420674068225942223310921769),(1127,8191327264458147020934),(1128,3579060203603771072537),(1129,125908645748947),(1130,140754200355032),(1131,136905774932116),(1132,572013784035156041),(1133,21103989439366734926962461730285305886),(1134,2150158270771006118235229424582662),(1135,1507491),(1136,1004422574141300882),(1137,1139545961427255474),(1138,1335444),(1139,1153060608667132101),(1140,140754200232105),(1141,9076834034239682568402),(1142,101715094208552),(1143,9482581286284998475860),(1144,101715093749800),(1145,53332488560672),(1146,468400752277348360),(1147,954858789118541908),(1148,1139547610023395481),(1149,1532088),(1150,12550742169),(1151,139104060407956),(1152,76776124724066511281193133),(1153,12349284499),(1154,9408852906269715611798),(1155,47834460618772),(1156,572017631990292548),(1157,990912329042010260),(1158,8191345281055881388189),(1159,68725651243067),(1160,572025878931275821),(1161,117109935120537),(1162,16980418733),(1163,69827176439895),(1164,140204713124056),(1165,563003285440167968),(1166,887266306096152584),(1167,117110337847453),(1168,16711565481),(1169,65289853292827638014066824),(1170,10805059632),(1171,1108004270019068039),(1172,138001259675772),(1173,1139529467410686109),(1174,9335025397028340605081),(1175,1139536614571860141),(1176,9445881521098324631742),(1177,3726530559656511979545),(1178,35738154770464),(1179,123314971882583162079371284),(1180,9298167914030587977789),(1181,9297996750854388424749),(1182,1148557009979646172),(1183,1139534415615164440),(1184,572016533216960585),(1185,8523595827),(1186,1053962173263708200),(1187,468414498119122961),(1188,51682885672982),(1189,499958389490360388),(1190,4362215433),(1191,9372072020758840697010),(1192,69827377856572),(1193,486445940870610961),(1194,486445940870750225),(1195,544994935452770340),(1196,9372085535405611196614),(1197,990912329042010308),(1198,1139531116543770772),(1199,8449599696438547857613),(1200,68727664844860),(1201,1053968221517553861),(1202,56631627194409),(1203,4612172464368527048740),(1204,116012168552597),(1205,409607),(1206,6912622633),(1207,2056340),(1208,3837377657284981891077),(1209,3837138964855463813125),(1210,68725987041340),(1211,1062962223813861533),(1212,563005485268770880),(1213,16980418765),(1214,140204444491929),(1215,328785314934104084),(1216,35738087718957),(1217,8449171795641484419092),(1218,454914145604149268),(1219,454911396825079828),(1220,54431530385428),(1221,3837377677627759034388),(1222,436884899660742676),(1223,486444290798067748),(1224,3579096243393221804052),(1225,14832795845),(1226,1053965472738410592),(1227,328798509677707289),(1228,468427692459982856),(1229,15369609357),(1230,139649923358846),(1231,50583374045204),(1232,129757741744332),(1233,1062962223612510365),(1234,1004422576154566802),(1235,139105066459262),(1236,9445854497300731469977),(1237,495453140528439366),(1238,572013784303591497),(1239,1053962173935091798),(1240,9076766473646993752159),(1241,1031384794787348549),(1242,193138595101796555179694358532),(1243,67626139820052),(1244,563003285440184340),(1245,454910297112125460),(1246,972894630655230105),(1247,1728660),(1248,118761551593620),(1249,68725651284027),(1251,77077323026176458423263392),(1252,139104999932013),(1253,1532052),(1254,121506505031821),(1255,136904701575352),(1256,16711491732),(1257,1148555359436816562),(1258,8523849822),(1259,8302025727902194278547),(1260,1040434329870999715),(1261,136904298930375),(1262,131403183644834),(1263,837765198806908986),(1264,38219605064125649063699968208702611480),(1265,69827377725500),(1266,486445940870815792),(1267,47834460635158),(1268,67626139820100),(1269,463042169349179571497212215443),(1270,5152356028815066179089316564443201),(1271,130300517498972),(1272,9372085528807870210174),(1273,756671264898981928),(1274,128658230165717),(1275,1148555909394112725),(1276,29319919527919614859747397),(1277,31435797966661147397750805),(1278,69827377856604),(1279,9445881518899032973502),(1280,1126004372998037667),(1282,563017030879158357),(1283,1058471818326024355),(1284,980472087565787576298069237766),(1285,15301812329),(1286,23576488677905521602330628),(1287,51682885672985),(1288,136903493476536),(1289,495453140528439334),(1290,69825901404201),(1291,483350),(1292,1148547663124029610),(1293,12949965645805820968966),(1294,2535571098588731946571302363709446),(1295,554626153516774707917492453380),(1296,1130524467246309524),(1297,544757697216952384430357291049),(1298,140203505017030),(1299,16980418772),(1300,3959808041),(1301,3726571092053426774024),(1302,12349317184),(1303,1876180),(1304,14228357220),(1305,35738087694377),(1306,8523825255),(1307,837755296960454701),(1308,837764099160416317),(1309,486445939729899565),(1310,140754468700286),(1311,65289927304971268092018711),(1312,3837341646082565283910),(1313,1157564209166024768),(1314,9445872500150610411605),(1315,9076838524641814241402),(1316,436889300727308313),(1317,9297717516683381866504),(1318,128657491853468),(1319,11695587048793571459078),(1320,4362412064),(1321,53330676359193),(1322,1008892082800369689),(1323,9335106466769972928608),(1324,9445872493555486244908),(1325,7248609359),(1326,1212454),(1327,4362567721),(1328,1507475),(1329,9187316311155169304637),(1330,23576488718437918248665092),(1331,140754334720216),(1332,137455463973027),(1333,1148553160681996466),(1334,130299107868720),(1335,53330676416537),(1336,135255433724015),(1337,1107994371125469286),(1338,1393944954803470532306562123364968728857985028),(1339,1053962173263740972),(1340,972895723387936791),(1341,8265096154326732447769),(1342,262472608100405034160608231430),(1343,77077323039670756375478297),(1345,382828510462550021),(1346,12349317267),(1347,1008907482473668704),(1348,684593877772443672),(1349,9500909264433572053588643959194514098613980807172),(1350,138550814417020),(1351,436889300593090585),(1352,454910296507916324),(1353,1116981778567045240),(1354,1139541012483776576),(1355,10404535681797085945874),(1356,6174711875),(1357,7046955049),(1358,6510313551),(1359,140202431144114),(1360,136347495768105),(1361,328789163828871193),(1362,2576128492272046993798200480104454),(1363,463926292795433001),(1364,896273505820680260),(1365,68727664771149),(1366,2576128492272047016320048250077190),(1367,9445746397716004733009),(1368,123314344747336099095494722),(1369,454916893577682985),(1370,139100973129882),(1371,8523669563),(1372,69825498636347),(1373,35187123757065),(1374,1008892082800304153),(1375,12349251656),(1376,131407546204334),(1377,609131789255725619103550439576),(1378,135255433986159),(1379,1677885447),(1380,139103993372868),(1381,139103993372892),(1382,11879645343),(1383,572016533216559145),(1384,68727664713805),(1385,9408947492308324499622),(1386,53332421550100),(1387,58830852235300),(1388,572010485298634784),(1389,64079267117597896703926312),(1390,436884902009765913),(1391,14610312254268725903426),(1392,123156175167584),(1393,8523825199),(1394,1212563),(1395,11275501608),(1396,8523309103),(1397,292766964349345809),(1398,8449279890830245142589),(1399,8523825231),(1400,69827175915551),(1401,35738154688537),(1402,69822948040727),(1403,307041169819187842248950251586),(1404,427877700808679444),(1405,35736879570961),(1406,50583642480708),(1407,5704802324),(1408,55531042021440),(1409,105784551419031454325391380),(1410,46734747738132),(1411,123156175159392),(1412,139649990410366),(1413,17047117950),(1414,468430989316923400),(1415,98417163567128),(1416,10201759768),(1417,81919790981188),(1418,3837377684775725465605),(1419,1466426),(1420,3578961117263801163801),(1421,17594266624020),(1422,572025878663045180),(1423,47152018080079915230937104),(1424,2048768509300306193827614299308036),(1425,982950083301382103002163331078),(1426,89070979162191),(1427,486447590608248900),(1428,6979969092),(1429,499956736397221924),(1430,53332488216599),(1431,481942341511651369),(1432,1876037),(1433,126454710050918),(1434,9335038892430503157908),(1435,563003285440004155),(1437,563017030409396309),(1438,563003285440045115),(1439,16644464760),(1440,1286291),(1441,68727664508973),(1442,68725584339004),(1443,3984965149814021595204),(1444,3984951634066867298345),(1445,140204444491991),(1446,1121523314097193122),(1447,563006585048506409),(1448,68726255263803),(1449,2576106207235203118748245250260998),(1450,4612172464368527114300),(1451,563005485268770889),(1452,14295720089),(1453,1769950940862922756),(1454,314470320990737138909272211462),(1455,8523726899),(1457,128654404575399),(1458,1126004372997906579),(1459,76171550863545237931008124),(1460,16711639209),(1461,1121518367436087494),(1462,837770694149808189),(1463,53330676514847),(1464,12483108922),(1465,495453140393787437),(1466,4381532852079203354294823766138888),(1467,972894629849628806),(1468,15302615237),(1469,1026939476592181396),(1470,9408979025203304267960),(1471,129204629946502),(1472,1139548161390158037),(1473,1153058408905506969),(1474,139104932864215),(1475,3578997148809330630676),(1476,572017632795746374),(1477,1153058408234418329),(1478,68723839205421),(1479,1876053),(1480,495449290224181289),(1481,633902378359595186569741991968),(1482,9335038908376978964628),(1483,2515211927937194430517762773352454),(1484,2576170576490284032236265043787782),(1485,990910679707459780),(1486,4362338321),(1487,53330676228113),(1488,1067461420562292834),(1489,47833453846550),(1490,4362461216),(1491,68726725304412),(1492,1026922978011357242),(1493,8523595823),(1494,972894629849669766),(1495,69825901404230),(1496,463918595744276488),(1497,1121531562246471833),(1498,2150185509078721673959301611405318),(1499,53332622934089),(1500,3837359656632313913361),(1501,436884902009708561),(1502,9408960997608574730390),(1503,118780098020886115820675078),(1504,1148554810687758552),(1505,136904701427878),(1506,6912548886),(1507,193138595286318041860627546116),(1508,563003286044188704),(1509,4612122919273994133529),(1510,140204444491989),(1511,77380661308242536896708760),(1512,463918595274227737),(1513,14462814860124271362078),(1514,136903627808952),(1515,68726657876013),(1516,1121517267924459668),(1517,140754200354985),(1518,8255103001),(1519,96768365756455),(1520,486445941139071012),(1521,486445941139333188),(1522,3984965149813551693844),(1523,68726658211900),(1524,563009333223923732),(1525,74961370768929030977552477),(1526,105015307264163),(1527,125354795573357),(1528,9408970009756571443397),(1530,16040943845),(1531,495451489717264432),(1532,12550627475),(1533,12013813824),(1534,12013854784),(1535,69827377799260),(1536,1026904286313685016),(1537,1148557009912512696),(1538,1117008714118381652),(1539,8117540287063797284998),(1540,116559775957041),(1541,9482747944760381505580),(1542,117659287601201),(1543,140754468946013),(1544,125355198423140),(1545,69827377799228),(1546,117660093489238),(1547,101163458895933),(1548,8523849831),(1549,12349276184),(1550,69827176489007),(1551,69827377463341),(1552,1212480),(1553,75566940505900969258008722),(1554,69827377872990),(1555,117656267792451),(1556,193138595286318047908881178633),(1557,125902605230140),(1558,136903493230749),(1559,8117409651884117090444),(1560,1153060609606901989),(1561,139650325954686),(1562,1144051205892448382),(1563,1144042962843959422),(1564,76473302856242410617045036),(1565,463918595274252313),(1566,9371702663457995939865),(1567,1153060609606901933),(1568,9224430485583491866778),(1569,1144003376062832766),(1570,140754200232062),(1571,628940037776863938931837796478),(1572,135255433273383),(1573,74357350594493037107789976),(1574,237708971168539468246924066822),(1575,1135024762163445785),(1576,391853302507372569),(1577,1531925),(1578,138552693194852),(1579,563005485268705340),(1580,14295720093),(1581,986392784549593245),(1582,1212474),(1583,120960574849172),(1584,563003285440069652),(1585,8117553783565672751244),(1586,3984965149813551734804),(1587,4464598510128509558804),(1588,129205166956698),(1589,572017082570080347),(1590,12550865044),(1591,8117486221324723634324),(1592,9371981940518412419112),(1593,1157562001888378944),(1594,140754468946125),(1595,140204713124045),(1596,136903761911961),(1597,563007134804508708),(1598,15301681193),(1599,1144019320659271838),(1600,1153058408905744510),(1601,1053967671761666148),(1602,9298122875837371654184),(1603,9298167937125164507176),(1604,8264871014483444801632),(1605,1144040764222398528),(1606,4362567727),(1607,1139548161390157981),(1608,1008898681950707761),(1609,1053962173263577112),(1610,1035920281795797032),(1611,13503584176538651508782),(1612,1153060607123480733),(1613,1135043460841013357),(1614,21103462059577629510197512105693093892),(1615,483366),(1617,9335183035107242082328),(1618,77380587638362028574441496),(1619,1148522371134759059),(1621,129207985799341),(1622,140204578537635),(1623,53803582312004808348926092),(1624,12349317273),(1625,563009333559468052),(1626,2550341651),(1627,17614096554156082120668584333721976838),(1628,144294678971646624732516993322805295824902),(1629,27490341003283),(1630,76473192162267170082062360),(1631,68723839180841),(1632,68726724976685),(1633,8255234089),(1634,75566940483363176556175494),(1635,3984965149813551734820),(1636,76473191901026502099288212),(1637,729669461565677652),(1638,71637488915331101794599060),(1639,123616244075262640916799494),(1640,140754468831419),(1641,12550643865),(1642,1507379),(1643,11946647699),(1644,1116981778298609784),(1645,136351992578200),(1646,436900847075991583),(1647,66498742336053757327933473),(1648,95668988608679),(1649,3837377681477190885412),(1650,15302434957),(1651,12349014074),(1652,626472016786270549665547255956),(1653,9372085537605775261916),(1654,9372085537605775261789),(1655,3837386673830354034724),(1656,963872585308692577),(1657,14361993223),(1659,9372085536506196525276),(1660,623986462017199024819296280617),(1661,85768819892295),(1662,76776124651994073097543806),(1663,237708063293524588112805699590),(1664,21103583761463496377078551234965151750),(1665,1947304460243947265236514482880518),(1667,436901396898914364),(1668,8523595835),(1669,2576168108166766727939127672700934),(1670,1139539363417522260),(1671,53332622581777),(1672,628950013665657790582075138201),(1673,9335115469570643828884),(1674,8486466114052485292127),(1675,963886882651070610),(1676,97867676278827),(1677,14966317115),(1678,116554742792273),(1679,7969822186296669536391),(1680,16644210808),(1681,139104731414715),(1683,2023572),(1684,9932636218),(1685,314473343784996107988297392152),(1686,963856090688102497),(1687,127006881472551),(1688,1026915278745280556),(1689,414377900465856589),(1692,74356870952116172817948794),(1693,172881056776391677436787119654297764478982),(1694,1053962173263659080),(1696,3837377682026409787428),(1697,3837377678728411848740),(1698,828743703685767229),(1699,1053962173733765266),(1700,12349309074),(1701,16711639193),(1702,828732156934807616),(1703,628950013665756874170178379844),(1704,454910296507916329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16944ea844510e9 0xba436e4361905e 0x27840d8836086d3 0x2ec07580d90476) (w 0x2ec69041b1876e 0xd865a086e88477 0x8ea43ac1871629 0x272c3d641b18362)) (q (w 0xcbc66786a6938b 0x102c23b8479072e 0x17141388ceb0426 0x181c2dc85810b86) (w 0x1f924f0c6051286 0x11141368a038b22 0x2c564e5875a9503 0xb0259cc6050b8e))) (q (q (w 0x2ce25b0c155046a 0x6c405d80eb1502 0x181c1aa89e08363 0x18402949e1804a) (w 0x112c23787f89503 0x309c05d80d913c2 0x1e8a237c1b10476 0x11bc4128ab91396)) (q (w 0x27b2237c1b10176 0x69c26249ed9396 0x2ec23789ec834f 0xbf4697446f8362) (w 0x1dc42c1860704e2 0x1dac2258adb0c0a 0x27820d8c1b108de 0x233439c446f8e7e)))) (q (q (q (w 0x327c39d85d31202 0x13d4237844f0002 0x1d241db8d2b0e86 0x6c406c87370ea6) (w 0x21d46768c9c88df 0x18142dc857f0b02 0x21d63a984eb0e7e 0x464f8d4f0e75)) (q (w 0x21d4227874305b6 0x1694237874f09d6 0x3641db8d2b0ea2 0x6c439b87490ea6) (w 0x1d2c22589e08003 0x6c43a4873f0002 0x1b4c39f874907ca 0x2d7c13840018362))) (q (q (w 0xf96105820d0363 0x33ac2058b2d02ad 0x16e41388273032e 0x275430289430f92) (w 0x22ba0abc6e30f72 0x112c3df846f9406 0x1cf406c8157088a 0x40abc0eb0eba)) (q (w 0x21d60cc8a128003 0x2ec466c27f04dd 0x27b613f85b493c3 0x31040074a038b3e) (w 0x2eda131c2630206 0x2eac2a986431562 0x844303814d02aa 0x2b6e4f080009427))))) (q (q (q (q (w 0x27b259cc27f0b65 0x284c3a149ed8b3a 0x1d2439f87450da6 0x330c51a4a1395b6) (w 0x112c501874a9757 0x40758adb1426 0x42e09d810a9427 0x35256dcd4b0389)) (q (w 0x162a5dbc37706f6 0x14145cc4bf39732 0x141630386050ab6 0x309e5ae8b990c05) (w 0x139464ec2db060d 0x1efc4e78c8a9943 0x284c075827f1406 0x16744ac40018002))) (q (q (w 0x278c683860492b3 0x34aa509c5bb1407 0x346c39d4c8b853a 0x1694674825b0fca) (w 0x32a64968751017e 0x32a262ec0bf18b9 0x407580d91916 0x24b649687529953)) (q (w 0x330e12f825d0d91 0x40758ca91259 0x340422280f0925b 0x1d7c3b2876305fe) (w 0x2fc1d7840b0dae 0x1b02078c4b70702 0x1694471825f04ba 0x10dc4a280f10ee2)))) (q (q (q (w 0xe0405f83af084a 0x3c600080eb125a 0x284c1518cd30f55 0x24b606c8c8b10a6) (w 0x322e3c982a30ef1 0x249c1368b4116fd 0xec44b1892d0b4a 0x2fc1c083af084e)) (q (w 0x2dfe1c08b7a925b 0x1cea496c92d017e 0x1d5450982a316b2 0xa8c4f1492d925a) (w 0x2fac62c87ad1953 0xe0449688570ea6 0x24b6078800101d6 0x102c62c8ca90eb5))) (q (q (w 0x1dd405f8737075e 0x3ac1c080f1125a 0x344467840f18002 0x3c400080eb16b2) (w 0x11ec1098a7c925b 0x171413888650c0e 0x112c30285830b86 0x1e941518a1294fb)) (q (w 0x20ec696883b18b2 0x1ed441c4a1399f2 0x24b46428a1310ae 0x4e2078c00101e2) (w 0x2fc46647b584c2 0x3c60788001125b 0x1e32509c3430a91 0xa7a5f5ca771596)))))) (q (q (q (q (q (w 0x285a085c2990216 0x55a51fc5c7147e 0x1b945bb415781e2 0x3c407580bf04fe) (w 0x21c2000c00102ae 0x1e9a078c4df053a 0x1f04519874d19a6 0x24043c541578eda)) (q (w 0x2ec3a6429d82ae 0x240600089bf10e3 0x12d44ca862d11cd 0x1e2c2e885cf0a7e) (w 0x1e9a0abc157053a 0x1c042d28a3f1a46 0x33ac2dc8a46853b 0xb6c30e840b19ee))) (q (q (w 0x63c41987fb05fa 0x1bfc078884114ba 0x210c06c880f0fba 0x21c4000876d0f82) (w 0x24040ab883f053a 0x209c078884101d6 0x1bfc3b687c11086 0x406c880f0fba)) (q (w 0x1114237874c81e3 0x272c3d3415793aa 0x29740cb8d030546 0x275422a86ff01b2) (w 0x203c422874d0176 0x3c442281571066 0x43e0876d01d6 0x55e570826e81e3)))) (q (q (q (w 0x1e9a14ec9cf1081 0xa7413f886911f6 0x1db407580f104fe 0x34443a640f18002) (w 0x2334078800101d6 0x1e9a075c0f1017e 0x8f415e82a316b2 0x3c407588450eda)) (q (w 0x1322000c0010f82 0xcc1a640eb8346 0x181a078c1c30992 0x242214ec35506a6) (w 0x19440568213003a 0x35432e86610c9e 0x19421a6c29d0126 0x2edc30186610426))) (q (q (w 0xa741a683990b02 0x11be05d88a2869b 0x193e46f8cd904dd 0x228e46f89030dcd) (w 0x9ec46f89030db9 0xb0403f847c91cf 0x554282407f82aa 0x942258a7d10ca)) (q (w 0x8345a94505853a 0x3372480c2c108fa 0xd341394909889e 0xb1c30e434d84e2) (w 0x1fc1a645058a0a 0xd3601285051212 0x240c46f846f0d95 0x291e000850584f6))))) (q (q (q (q (w 0x338a52ec16b0341 0x13444d54a7d89d2 0x228e13d88a29357 0x139429283671475) (w 0x2c405d8d48990b 0xa9c58e4ca984de 0x193e13d864e99b3 0xa0431889030da9)) (q (w 0x33a6658875499bb 0x252a678c2131731 0xe0c5ca494b89d2 0x237c4818012972b) (w 0x162a67bc27b19eb 0x155c5c44cf982e6 0x97c12e80129713 0x8d41614d0184d6))) (q (q (w 0xfe01f88909a07 0x341661b84290ead 0x61400a4d078a6e 0x2084387853b0f2a) (w 0xd9c683884f1a0a 0x17dc63a85130afa 0x8f4278862d0bf2 0x211c42c839101b2)) (q (w 0x291c4188a470f96 0x34163168886802b 0x1d5a683c9cb0f61 0x291c3bb80151a0a) (w 0x237c48186c2802b 0x54688c27b1a0b 0x9fc6824015948e 0x5652380151a37)))) (q (q (q (w 0x26763d8825b1339 0x5442d8831167a 0x5652387cb108e 0x2c22690cb590f61) (w 0x1d5c05f826d1682 0x1ec200aca47002a 0x2dbc65b4a4791f6 0x171422486049613)) (q (w 0xcd619a8d40996f 0xcda320c6410d79 0x180a692c5810b86 0x191c0234d2b9202) (w 0x15740d04d2d8c6a 0x34de2a185fa9a6b 0x10a46494d3f887a 0x113c5ae4d41887a))) (q (q (w 0x309c2278ad89a9f 0x11f256ccba50582 0x318a6a9c41306ca 0x98c1934c638852) (w 0x174c1748701132a 0xde41bd80fe9aab 0x32e65eb8cb89aaf 0x353e3018d4f0c09)) (q (w 0x1c7a6acc5d30bf1 0x17ea6adc43d0852 0x93c1a64d5d8a7a 0x353a6afc0a704da) (w 0xe641cf85811512 0x1c7403f8d5f15aa 0x2d8438b4a898d9e 0x16e42ac8d4f0a86))))))) (q (q (q (q (q (q (w 0x104c20685f90bfa 0x1c743168a890816 0x2a2600a872b0d9e 0x1c826afc0151621) (w 0x54513872d130a 0xc526afcd5f014e 0x2e745524d618c62 0x154c5588ccf0422)) (q (w 0x104c1b38bf70ab6 0x28bc3968721047a 0x357c367871d0e46 0x27425fbc0150e56) (w 0x2fdc38a4d5f9ac2 0x5454487131abe 0x2fde46f83149513 0xd6a6b0c5f100d5))) (q (q (w 0x90456c435b8852 0x8c45154ad98582 0xaac34586a69ac7 0x1a2e2e385c30b8a) (w 0x240648489010c06 0x12a616384a90fc1 0x2a642c08d330d15 0x34cc2b786029a67)) (q (w 0x11f4160829d057e 0x178411b8d6582a6 0x12a26b3c1530582 0x2b64166877d122a) (w 0x17f411b8513053a 0xa1c6b3840b0826 0x18b40a982590582 0x359e11b8a6e8953)))) (q (q (q (w 0x2832254c4a91511 0xb1c6a74d6996b6 0x9641cf89b7031a 0x8ac5cb4d6b9116) (w 0x8bc5a94b978bc2 0x11f444e8b970ebe 0x24840a98191050e 0x2d4e537825b050a)) (q (w 0x2e5e5b4823d0dad 0x2e5c5a9807701d1 0x54c5378c531212 0x2e5e12f86be96a7) (w 0x8f46a9875f1201 0x171c302844906a6 0x71444e85e10582 0x2afa480cb5302a6))) (q (q (w 0x24041b389d104fa 0x54c12c815308fa 0x2afe4e581c49203 0x2d4e36b875f1a9d) (w 0x2d43604d6d847a 0x35be39b875905d2 0x96c55f823d1242 0x2afe0a982c1038a)) (q (w 0x171c0a98d6d0581 0x171c5a94d6d93a2 0x1cfc05a82c496a7 0x18c412c8d4f1ae3) (w 0x54c160823d16a6 0x104c55f8d6d0b8e 0x2a242548901081a 0xb02254ca89173e))))) (q (q (q (q (w 0x359c2544901846e 0x2b8413644a99512 0x96c3a68abf85d2 0x2e7e46f815696a7) (w 0x1f962c883ed0fc9 0x29c074894d0d5d 0x111437f87e504da 0x53c06d86ae9a9f)) (q (w 0x22ac10988331a9e 0x285c64f86030c0a 0x1e9c2e38251091a 0x1bfc2f0878b16a6) (w 0x35b62548a89002a 0xe6a156c2ad136d 0x1abc00c86050b02 0x38c0b480cd136a))) (q (q (w 0x272c0538ae101d2 0x8a411a82a10f4e 0x203c2f082c1057e 0x287a11ac6ff0fba) (w 0x160c12986030426 0x2a406d827304ee 0x33c43034a1f8156 0x16046928271160a)) (q (w 0x162419b4cf18b06 0x1abc109855f04e2 0xcde67886030c0a 0x8d40a78149143e) (w 0x1f7440785e11ada 0x157e2548a890dfe 0x2a406d889104ed 0x2c1434548918156)))) (q (q (q (w 0x65c6144a1f8b02 0x30a60da81b9141a 0x14440ef81db034d 0x10f44ca85cf0a76) (w 0xaac14280810852 0x153c2ad86510d0e 0x203c2f08a1f0c06 0x1d343c586ff0fba)) (q (w 0x52444882bd0b3a 0x203c1608147029e 0x2eac4208c910fba 0x33c4f341a78eda) (w 0x287e21e8d5c93cf 0x15e61c385791329 0x287c2bc89e71065 0x174c4ac82f31a46))) (q (q (w 0x25c46b445798b3a 0x19342bc883f09ce 0x1db437f87dd101e 0x180c69286068af3) (w 0x2eac42085790ab6 0x53c0a488910bc2 0x1db4118874d0582 0x1e9a2bcc80f0fba)) (q (w 0x69c3b685791466 0x12a42af8a89002a 0x18c413e8a86834f 0x12a43a681a70af3) (w 0x1a7c33b41a78abe 0x1a7e4848d2a8953 0x1c5c174831504d9 0x1c64153889184b6)))))) (q (q (q (q (q (w 0x2cf458e89098e26 0x112456c49e78e66 0x16ec50286050a4e 0x294c3ba875f0eca) (w 0xd82543c15304b2 0xa9c44e436185d2 0x69c54389e69513 0x14b42f34a87802a)) (q (w 0x146e28d85e6963b 0x3594209840d15b1 0x54c12c87eb103a 0x112454c869e99e3) (w 0xd843a9469f8c0a 0x1a7a1b0c7910f5a 0x96467885bb082a 0x1cca4f3c9e702a6))) (q (q (w 0x35ac23e4cd999b2 0x214a678c153050e 0x7043028d0b0346 0x1bcc06680331732) (w 0x29c05a898d01d2 0x20743f5815304da 0x8941148cf10826 0x1ebc5b082c104b6)) (q (w 0x9643aa82bf0542 0x279c66c81531512 0x2d86174831493cf 0x17aa678c0b50de5) (w 0x279c5434d0b854e 0x2a4a4f3c015034e 0xc544e54a8785d2 0x34ae0e28a9385d2)))) (q (q (q (w 0x2db46a28b610e2d 0x283a5b0c713054e 0x294c3ba4d5d8896 0x17fc1c789e69acb) (w 0x35ae517872c93cf 0x29ba6b6ca8d0ea9 0x2a1c3a941b38366 0x2a4c38c4a878f22)) (q (w 0x336438b8b3d0e26 0x2a4e2f085ff002a 0x9b20d9c1b301d1 0x1a7a543c25b150e) (w 0x16ec549815304b2 0x5460d4a93882a 0x1c4a60dca530bfe 0x1b5266cc7151abe))) (q (q (w 0x285c06282d11a72 0x165c12f825d1aba 0x306c66c82670b22 0x5447d81c50b8e) (w 0x6146b54c1b8bfe 0x9b418a87470e2e 0x1c4c4f3838f04b6 0x306c13e87151526)) (q (w 0x81a66cc5ff002a 0x10a401d87bb03be 0x1c5c0358d398236 0xc541608a33028e) (w 0x714399823d071e 0x2a4c3898cd91622 0x5460d827d0e2a 0x54c0d94cd98bfe))))) (q (q (q (q (w 0x279c12d826d014e 0x29c442941b399b2 0x29bc0d68c9e9abb 0x33640d981c513ce) (w 0x54c6a98ad8835b 0x35ba0d9c6050892 0x54c12d826d1202 0x306c66c827d035a)) (q (w 0x1d7c36b81b29abf 0x357c0e285c70eca 0x6b460d827d19b2 0xe642c4834c835b) (w 0xd363168d588367 0x171c302847115b1 0x102c209834d0e32 0x1b3c0538ad50366))) (q (q (w 0x2a4c39987230e3a 0x2c442ff8015035a 0x1a7a0d9c5ff002a 0x104c56c434d936e) (w 0x54c143834d0b13 0x1a7c699847c869b 0xa1c0f885890d3f 0x1fac40e82bf0582)) (q (w 0xb02143c15304b2 0x16260a9889d03e2 0x29c14e8aff0699 0xd360d9815304b2) (w 0xa742c48ced0d3d 0x9641368595057e 0x6b40d9828702a6 0xd342ff89e71526)))) (q (q (q (w 0x1d3455f878a835b 0x32fc0d9c1ad04b6 0x6b41c781a7108a 0x324415e42878bfe) (w 0xd360e282a30356 0xe3c0d38845050e 0xd32143c1ad0bfe 0x6b43a6878b05d2)) (q (w 0x6b43a68b410026 0x1cac55e82c0869b 0x16260d685ff002a 0x162434fc74715c1) (w 0xd343c581ab1922 0x24940354589835a 0x2b846488d39136f 0xe3c00a81ab0e9a))) (q (q (w 0xd34422878b0bfe 0x4a1a6c589035a 0x2394583458984be 0xd360d6834d13cf) (w 0x2ad414f821f19c1 0x348c4a78405098a 0x180a10fc5d104b6 0x712549cc9f1892)) (q (w 0x14f44ca821f1466 0x21042ce84af0a6e 0x6ac65f88451756 0xd340c2883f0bfe) (w 0x2e7a10fc1ad050e 0x6b410f81ab0506 0x31a210fc5ff002a 0x53c3264287822a)))))))) (q (q (q (q (q (q (q (w 0x9f43188156869b 0x55e0d6821f0eda 0x17a415e84111439 0x1e9c1518af313c6) (w 0x1bfc40785bb0366 0x17fc00a872b0fba 0x53c35741b3835a 0x20cc0038d4f0036)) (q (w 0x22ac064816b0426 0x327c24686030c0a 0x1e9c2e38251142e 0x6cc422855f16a6) (w 0x1f7437f878b02ae 0x17fc1c780150e56 0x32e20abc1ad043e 0x2e3415f82290292))) (q (q (w 0xa9c4f184190822 0x1cac3ee86ff101e 0x55c0d685ff002a 0x5240a783368367) (w 0x96c13680a7046a 0x21143ee86ff101e 0x5439581570366 0xaf210fc1ad0bfe)) (q (w 0x1e9c150825103d6 0x6cc42281a7043e 0x6b42ff838f02ae 0x69e1538c1e82af) (w 0x31ea0d6ccb10e85 0x2ecc3b941b385b6 0x87e202829e83d7 0x2dca11ac3e3139d)))) (q (q (q (w 0x2f8c1ce455f846e 0x6ce27281b2873b 0x1dc24f0c9e10ea1 0x2eac4294abf946a) (w 0x2ccc4e54ad98eea 0x176c00746658cca 0x108c219826384c6 0x4dc2ee8262960f)) (q (w 0x712588c04f0096 0xa9c151878f0cca 0x2cce5d5875114be 0x2dce0118027036d) (w 0x7145cfcd6f1395 0x2ccc64a4bb38546 0xf8c4f64ad995b2 0x1c5c69587129667))) (q (q (w 0x2f8e52f82a70546 0x306e0818b07023d 0x2f8c52f82a315b5 0x16a413f81ea95b7) (w 0x2b6c38a81570b3a 0x30444e541eb95b2 0x53c3214adb85d2 0x104435382c10292)) (q (w 0x1df436d8ad10bce 0xb342514c1f847a 0x35c44e54c49858e 0x2dcc32d4c7b85d2) (w 0x5240a78b1f18f6 0x2b442f384110582 0x180c2a9855b183e 0x307e2dd823d09ce))))) (q (q (q (q (w 0x2b6e3a78adb0f19 0x307e56d8521183d 0x2c7c3e78b4105a1 0x2b442f38411067a) (w 0x130c1608149029e 0x180c2a785530ab6 0x167424d85bb047a 0xa8c0e28c1f110a)) (q (w 0x7ac56c8a5f054e 0x6820f5c5bb15de 0x17a23e7c28902e2 0x307e61585bb0fae) (w 0x2ece60f82a71765 0x2eca60fc56d0579 0x2ccc56c41eb83d6 0x2b660f5873302ae))) (q (q (w 0x9b4599ccf10ea9 0x6143a3c7930e8e 0x30a25d9c25b0eaa 0x20743f58bb312e2) (w 0x25c45324bb389ce 0x20743f58bb3038a 0x8f40a4814f09ce 0xb040f5877515b2)) (q (w 0x31540f58775047a 0x28220f5c38f03d6 0x87c2cc4a098292 0x29960958158843f) (w 0x19963a886650f1d 0x6823c7c88b0735 0x1c5a56cc27704a6 0x10846498d510a76)))) (q (q (q (w 0x174c2fb85f918ea 0x32946474bb38c4e 0xa843898717086a 0x1cb45d9871914be) (w 0x2ece0ab86270e42 0x356247cc27f11f1 0x23e45d94c29886a 0x1cba47cc15703d6)) (q (w 0x10845264bb39756 0x17e463a853718ab 0x28bc47c4c7b8bee 0x14ec62a48f9871e) (w 0x102c589826c98ab 0xb6c2e9825b0bf2 0x10c42a185fc9627 0x173c2e88a4c992b))) (q (q (w 0x17e462a85f6994b 0x28e464a8ca518ab 0x2496492808099b3 0x8f45898cd9086a) (w 0x7ac31385e1071e 0x2c4e52f80d902ae 0x320a676cc290e9d 0x323c64a87d30ba2)) (q (w 0xa843a7878d086a 0x2c4c52f8ced038a 0x23e40ab81eb0c4e 0x2c4e614874291f3) (w 0x1f4c2e887bb1a79 0x10d46478c950bfa 0x71415087430f02 0x189c47c8a5f1626)))))) (q (q (q (q (q (w 0x358a47cc15703d6 0x32544d04b138082 0x30a463d49a18a7e 0x14f453b4c7b8ba6) (w 0x2b2c2fe85d11907 0x28e41508435191e 0x189c4d08c7b038a 0xe3c678ca5f19db)) (q (w 0x55c0f588f91a57 0xa7c66b810a91f3 0x335e2a4850d04b6 0x14ec2fc84211289) (w 0x34ce2e98cd1192a 0x2ce42ce8ab70ee1 0x55c0f5862707c6 0x1c546a581c511f2))) (q (q (w 0x108466b4d4b91f2 0x34cc2fb85f918ea 0x337a614c5d31852 0x178439b82bf086a) (w 0x30a46a5838f01b2 0x55c0f5862711f2 0x32543e9817499bf 0x1cdc3ac8435191e)) (q (w 0x30a40e28cdf0542 0x23e40ab81eb0c4e 0x8dc4d0875882eb 0xe3c3138ced057a) (w 0x5d447c81eb02ae 0x1ccc5b0896082eb 0x7ae2e3817504fa 0x7ac1f189cf13c1)))) (q (q (q (w 0x2adc0ba827d02ae 0x1cb411a884883d7 0x9f40ab8ab703d6 0x5d45b481c502ea) (w 0x14845b685e883d7 0x23e655b81c48fa7 0x171c0ba827d0fa5 0x94445549a1838a)) (q (w 0x214c4e7832313c3 0x55c23688f91342 0x7140ba827d0b52 0x3ac60889d08647) (w 0x21242ce89cf13b6 0x2da40e28323156e 0x7ac0ba827d02ae 0xc8e0a4834c83d7))) (q (q (w 0x3343398ad904e5 0xd362a98b5d0d22 0x21b434886730341 0x23e62518b270926) (w 0x6b24d0ccdd0e51 0x26844d687210502 0x5d413e867f02ea 0x6b60ab81eb0c4e)) (q (w 0x99c46f825f0da9 0x26860ba88bb04fa 0x276e13e8cd51155 0x2e140ba89a10ff2) (w 0x6b60f581ad02ae 0x9f45ed8b830e5d 0x276c41b49a18c4e 0x5d413e8bdb0cfe))))) (q (q (q (q (w 0x5d44d081570c4e 0x6b60f581ad02ae 0x1ff402888bb0e59 0x5d413e867f106a) (w 0x6b40ab81eb0c4e 0x189c5ed817480a3 0x21220bac15703d6 0x2e3c0d6817500a2)) (q (w 0x12613e804880a3 0x2d720bac6270119 0xafc3018149029e 0x30645d58774835b) (w 0x19fe56d87a883d7 0x1d6a41bc4191639 0x275c3744849973e 0x1d4c17489fd0816))) (q (q (w 0xa9c15187910f5a 0x212c64d87311826 0x2aba4d0c05102ae 0x275e4fe857d0816) (w 0x51c4eb85210cfd 0x55c30282c1088a 0x13c42ff80510c52 0xa8c2dd81a7047a)) (q (w 0x19fe11e89a1057a 0xa9c1b0c2a306c1 0x276e02882bd1343 0x1eaa557c02319fd) (w 0x2aa43ce47ab8cca 0x9b42c8825b099a 0x1eac25a82d515da 0x15ac0c785130546)))) (q (q (q (w 0x2bc455789d7036e 0x153c2ad8445028e 0x180c30282bd0582 0x276c2788aef034e) (w 0x55c236823d0cfe 0x7ac2ff80510c52 0x15b44a841eb8b76 0x2e7c3ad82a3057a)) (q (w 0x16ec0f58603034e 0x32fc1b082bc83d7 0x2efa1b0c23d00a2 0x196c23580e111ea) (w 0x53c0a4823d0646 0x179454c8b730ab6 0xaf40a3844513ae 0x2bbc52886030c0a))) (q (q (w 0x55c11e836109e2 0x16ec2ff80510c52 0xa8c424436183d6 0x181423581ac8cb7) (w 0x72c3ad80a70546 0x1d7c0d38ad1173e 0x7ac06c83610dae 0x292a0d6c5bb00a2)) (q (w 0x31340dc857d0942 0x180c578855b155e 0x2074385815708da 0x215c278823d0582) (w 0xcbc34541eb80a2 0x15fc449857d0946 0x148c292868a86c3 0x20743f581eb06c2))))))) (q (q (q (q (q (q (w 0x215c278823d057a 0xb5452541eb80a2 0x2abc2be8513096a 0x180c578855b189a) (w 0x2074385815708da 0x215c278823d0582 0x22bc3aa436180a2 0xd842e387af04b6)) (q (w 0x1dd439981eb109a 0x25cc6b441eb835a 0x29c357436189e2 0xaac2e381cb0c0a) (w 0x11b4191865306c2 0x52415e80d902ae 0x215c11e82c1029e 0x1c2c3f5881d00a2))) (q (q (w 0x7d40dc43618eea 0x349434580e103eb 0x180c2bd86070666 0xb041b0855b0aee) (w 0x8f427881eb057a 0x1dd43f5881d10ae 0x1440ab846d035a 0xafc578823e81c3)) (q (w 0xab20d6c411057a 0x170c2e281eb8b02 0x1c4c0d38890855b 0xcce2778720834f) (w 0xa8c4f18ad10359 0x1c7439181a70e32 0x17a20d3c5bb0d9e 0x11bc39d41ad983e)))) (q (q (q (w 0x6b430143618546 0x23f41b081ad8b76 0x2e720d3c0e1034e 0x11ac24b4361829e) (w 0x10441a644a195f2 0x156c2908c4913fa 0x36c139467f804a 0x15b45ad82c10d17)) (q (w 0x104422985e70c9a 0x9433f87e1069a 0xd8425080ab146a 0x2b4430185530ab6) (w 0xd362dd8aef13aa 0xd845778c530941 0x2b4430185530ab6 0x114e0d385bb13aa))) (q (q (w 0x114c5b88a2f0699 0xa8c07081ab071e 0x115a0d3c1a7035a 0x160c2e282730772) (w 0xd3651a86071712 0x114e399827b19d1 0x15ea250c0e1034e 0x3574301857711b6)) (q (w 0x1fac236880309de 0x29c4303456d903a 0x52442981570ada 0x15b602888570582) (w 0x3340558b051731 0x67c0ce8273136a 0x28d443785830b02 0x2c6a2e2c55709ae))))) (q (q (q (q (w 0x11b419bc3370292 0x9ca33fc36102ae 0xc8c06d884996b6 0x682437c2bf191a) (w 0x2d6c2b68673045e 0x9dc139818f04a6 0x169433f80ab0356 0xd842e288531076)) (q (w 0x1fac40e805110ae 0xde422b456d8e16 0x171c0b982dd0b16 0x1adc1558271050a) (w 0x26d4328865316b6 0xb045d282370c9a 0x11b42b680cd01b6 0x2ac437836102ae))) (q (q (w 0x1c2c3f5881d0cfe 0x180c2ad864c85bb 0x218c2c18b5b08aa 0x2ac16e80cf1156) (w 0x1c2c07083610cfe 0x69c250881d0fd6 0xa3e278828e81c3 0x8f416ec4f1036d)) (q (w 0x8e01180270dae 0x9e3a784950e71 0x31b2250c9031a91 0x864670456d97ee) (w 0x171612e88ac8433 0x2b4a339c59b1805 0x166c5be467f8b42 0x23d62168a5691b7)))) (q (q (q (w 0x24ba075c59d01d5 0xa417c492f8852 0xbe61a3881a8053 0x2a3226ac4d510e9) (w 0x6ac511481b84fa 0x25ce1748c4690eb 0x3132166c2cd1641 0x16ec15649d7869e)) (q (w 0x276e14e8c26855b 0x331a511c2a71971 0x8a45114a4b89d2 0x295e1bb8a8a9447) (w 0xafc15e807b14c9 0x1dcc327873080f7 0xd362ab834c8c9f 0x6c2532c1dd0215))) (q (q (w 0xe720d8c1970ab6 0x336a1cec2e10a46 0x31943904a8b8356 0x250c1394a8d89c6) (w 0x327a096c12f025a 0x4be12885c70f9e 0x1f3e3988cd30ea5 0x275c55781f50af9)) (q (w 0x2bc42c1827283eb 0x7943654aa98252 0x10840588a4d0216 0x17ec13684350862) (w 0x144c2e9825b1516 0xb0455489d70afa 0x1f3c27881b1004a 0x55c23680e100a2)))))) (q (q (q (q (q (w 0x144c47f47cf847a 0x8ee11d87529517 0x21d2568c0510e62 0x75c038493f927e) (w 0x434005817b028a 0x2c42ca85d10d96 0x822086c8ff0bf6 0x14440ed824b139a)) (q (w 0x10c42f88421149a 0x18140628445021a 0x1cec66c85c7142e 0x2ec47f410d8e72) (w 0x63c49f810d086a 0x1cc0db854f0a26 0x2abc0fa857b0afa 0x51c55489d702b2))) (q (q (w 0x9414e82bd0582 0xad456884f10362 0xe3c0d5823d0f9e 0x55c23680e10bfe) (w 0x5164eb857c821b 0x15dc2ad81db9552 0xb042fd85130666 0x193c2e9846d046e)) (q (w 0x10d408686cf00a2 0x7d6070871302ae 0x1b3c4eb8a710af5 0x3546a18bf28667) (w 0x684002816b02e6 0x1af4330834d176e 0x17432186510cee 0x138c38e87230d9e)))) (q (q (q (w 0x1c4c0fa8890800b 0x7d613d84a082e7 0x43439b88fd02e5 0x128648a874e869b) (w 0x5ca2f8c4cd0d99 0x1cda0b9c34d19a6 0x1d6a1a6c71303ea 0xaf4150871908de)) (q (w 0x16341994661846e 0xb040ed85130bf6 0x245439680050482 0x2adc0c78af50e5e) (w 0x10d464f8a1715d2 0xd3433087170d9e 0x384086815708da 0x1c6412880510e62))) (q (q (w 0x2454396400582e6 0x1cc438b800509c6 0x5cc028834d0cc2 0x2b9a002c0e1021a) (w 0x4341a680050176 0x4341a6800508de 0x4361f1806e800b 0x345a0b9c01102dd)) (q (w 0x267a052c599014a 0x2d7c45541db9116 0xd360a785468667 0x11b407085e1066d) (w 0x141b0829d02ae 0x55e0028ac715fe 0x2d6c2c18ae30645 0x222c0ab433784e6))))) (q (q (q (q (w 0x1e6419b466184b6 0xb0406d8a17053a 0x171c54b8290866f 0x193433186530556) (w 0x9cc4da80cd02e2 0xa74136824f04e2 0x194e05580a9014e 0xa363cc85c70519)) (q (w 0x8bc11b865310dd 0xd8414e85e1066e 0x3840ab828d0156 0x1601280050cc2) (w 0x55e0c084930949 0x19a219bc52d0945 0x2e4375452d8672 0x17fc1ef80008ca7))) (q (q (w 0x1c4c060826e8cc3 0x20aa334cad10e4e 0x17fc00a8bab046a 0x21be47387688f9f) (w 0x1f3e56886690f9e 0x1f3c05f8d4514bd 0x165c5bd48918cd2 0x232247fc26b11fb)) (q (w 0x214a086c10d0b1e 0x2fc0868bab046a 0x17fc0d588910002 0x2eb2000c6690f9e) (w 0x235c2da410d8db2 0x43605f83e1021a 0x43211ac8fd1225 0x633487cf0002)))) (q (q (q (w 0x541ef870916ed 0x441680bf0bfe 0x1c4a000c66915a2 0x19a613f810d8182) (w 0x9fc13e8be30e29 0x10e421382628f9f 0x224644285ec8873 0x164c2ac83430759)) (q (w 0x189c21685f90bfa 0x9fc3e7873307ba 0x235e3dd85fa9193 0xbf42258ac50c0d) (w 0x2ecc2ce83d30e52 0x23f613f827d0e2a 0x10dc6498b0f11c5 0x167447289bf075e))) (q (q (w 0x2e5413e87151766 0x19a4464872b11fa 0x10de13f87cf0e66 0x12ba334c5971159) (w 0x10dc39345f38be6 0x26fc1d7443784fe 0x171405986e88f9f 0x9ec3308753085e)) (q (w 0x10dc3988015105a 0x62ff8ad10002 0x1512059c0b70dd5 0xfa21bc58f0b1a) (w 0x10dc037403f8072 0xeb2037c627085a 0x164c2ed85dd12c6 0x1fdc4cb8768886f))))))))) (q (q (q (q (q (q (q (q (w 0xba43f1454580a2 0x1d24374c9cb0cc3 0x23f643f87a31193 0x1da40c285210f0e) (w 0x1514028882f1052 0xccc69782768a8b 0x15140004913819e 0x16ec5b487d28a8b)) (q (w 0x144417882904fa 0x63c02445458a8a 0x1f8a49fcbd10fa7 0x2736137826704ba) (w 0xeea538c22f1411 0x312a54bc3f106fa 0x492554c3d30b3e 0xed415f8ce5028e))) (q (q (w 0x492562c0c1085e 0x2dea563c3b519ca 0x22743b64ad18182 0x2b66616874a95a7) (w 0xb3a571c27d139d 0x1b2a05bc3ad016e 0x22b43a54ae7917a 0x22b43a14b0f84b6)) (q (w 0x132c0db4b1b84b6 0x16742dd823d0c06 0x1042768c3b0cca 0xbf41538b0f1636) (w 0x316448b874c8997 0xd0c0ee820689db 0x2e467282f10d96 0x179c2058bd91736)))) (q (q (q (w 0x16ec37087390a42 0x2dd258dc38107a6 0x1d0c55e80410b76 0xf4c2cf8381124e) (w 0x132c12d8b1b115a 0x1eb415385450002 0x2e7a265cc130546 0xa9c12d826704fa)) (q (w 0xa8c3d684cb1637 0x2b143a744cb9826 0x245c41f4ac587ba 0x20d641a85bb158a) (w 0xa8c1538adb0f59 0x2e8c4554835906a 0x20d641a8544958b 0xe041e98ad10e9d))) (q (q (w 0x132e2658545106a 0xed241ac8bd0de5 0x10bc5634ad199ca 0x39c0a387550182) (w 0x20ec067804107ba 0x2f7448b4ac79006 0x15145638845163b 0x2b1e26580011076)) (q (w 0x1dd413e86311069 0x20d62658545158e 0xf4c1c086e10ea9 0x2b1c5248844958f) (w 0x132c55482f31006 0x406c8545106a 0x2b1c5718774958f 0x20d41e98aa905fe))))) (q (q (q (q (w 0x151400080d90996 0x2de05b83ae8997 0x2afa2a2ca2f0995 0x166241ac5bb14be) (w 0x12cc1d183ab086e 0xf742ce825b1396 0x2e7a41ac835157f 0xa9c55f86651756)) (q (w 0x20d62a284cb106a 0x28d43b8859d1525 0x20d43d685bb0e06 0x20d60678ac48ee3) (w 0xf7413e885d0b69 0x2afe2cf88c090bb 0x1dc62a2885d0ee1 0x176c21b847f083d))) (q (q (w 0x258a20fc3810b32 0x30ec420447f8bba 0x2c3a42ec7fb1066 0x13b62dd84ed07a6) (w 0x2b16151889d10b9 0x12cc0bc83a904d9 0x2b142ce84c9169a 0x13b43d682a315a6)) (q (w 0x132c00083d305fa 0x2c3a1d4c7710a8a 0x321c42e85bb122e 0x2b1e31588d489db) (w 0x27d2276c5ff09da 0x96c2cc85db0bba 0x13b627683810b3e 0x17fc5698ac71589)))) (q (q (q (w 0x2b1c17f49f58546 0x13b43d689f508d2 0x406c85ff0752 0xea63b885450996) (w 0x22e444e89e11065 0xea45b487ad14c6 0xea600085450ee2 0x20ec61d88bf10a5)) (q (w 0x13b63ba880305fa 0x1eb220fc25b083d 0x235420f8545947e 0xe042cf8bab10a6) (w 0x42ff877509da 0x20bc1ee870d0996 0x24fa20fc3a900a2 0x22fc429880301b2))) (q (q (w 0x42ff82fd1076 0x22e41d484cb083e 0xea4028882f083e 0x54c06780e6883f) (w 0x20ec46888028997 0x41d4841f108a 0x11a41798a4889db 0x3642ff8051105e)) (q (w 0x13b43ba88451006 0xea420f80010eea 0x1240c78276883f 0x13b606c883b019e) (w 0x13b402888b9105d 0xea600083a9083e 0xeca20fc8ad0ea5 0x2cfc20f44ed99ca)))))) (q (q (q (q (q (w 0x176c2cc441f905a 0x14cc28f86a68ee3 0xce619c841a8d4f 0x214e4a889e317ae) (w 0x20d448982f510a1 0x4400883905fa 0x215a49fc3a910a3 0xf4437041a7834e)) (q (w 0x210c562c75313eb 0x1022563c001113a 0x2b1a571c3cf013e 0x69c41683b7180a) (w 0xea442b89a1127e 0x174c6478748834f 0x54c22582108753 0xea4563c827127f))) (q (q (w 0xea602888250fee 0x2eac0a98d150421 0x21762ff8c7110ba 0x1daa587cc53170d) (w 0x2b42587cb0f163a 0x30448f81250b5a 0x39c0a38abd0876 0x1db44198041019e)) (q (w 0xea45c0825b161e 0x2c3c47a491f8ba6 0x17e42128cd70a76 0x247c64c8c750bee) (w 0x1fea48fc5d30752 0x247c3b18ad194a6 0xea62e983a91702 0x1da411e8873136d)))) (q (q (q (w 0xea42f080d900a2 0x1443fb491f88da 0x1445638824936f 0x209455c8826958f) (w 0xaf248fc91f00a2 0x2c3e313823d19b2 0xf7464785930dc1 0x1d2c61d8750963b)) (q (w 0xea458787369643 0xeba587c91f163a 0x16542cb85f90b5a 0x10ec1c789cd04da) (w 0x2c3c48f8a550182 0x1dac55c876c923f 0x1d0a48fcb0f123e 0x2ae43fd4b0f963a))) (q (q (w 0x1eb2587c7f9161e 0x69c00083a9123e 0x108429b87cc8753 0x34ac2fc8c750bee) (w 0x217248fc6271702 0x217617e85ff12b2 0x174c48f8ad1123e 0x2e044ac8c70923f)) (q (w 0x1d8a568c5d305fa 0x1dac3b6844b0422 0x144568876896bb 0x1ffa48fc5ff123e) (w 0x2c744ac8b211756 0x1ffe17e85ff19e2 0x21724dbcac7136d 0x1ffc4db8b0f0ffe))))) (q (q (q (q (w 0x1da458e87368fff 0x54c5ae485d80a2 0x1eb43ff885d0eda 0x69c00083a9123e) (w 0xea45c281a68753 0x21760028a7a8fff 0x21741e9892b14a9 0x41d481a70ffe)) (q (w 0x1f3421e87488fff 0x1cda42ec3fd0b9e 0x1443b483d31256 0xea63ff81a70752) (w 0x1b72286c50d053d 0x1d2413e8a850c62 0x1ba028c3a900a2 0x1be13e817507ba))) (q (q (w 0x237c45e8a350d99 0x244c41941758b8e 0x1ffc55c8ad88fff 0x1bc17e827d02ea) (w 0x1440008b690f5a 0x9f45ea81a70752 0x20b2000c0510752 0x2142028c001000a)) (q (w 0x3014562406f8002 0x14416806f076e 0x1654675406f8002 0x17fc3a98321115a) (w 0xe3c03781a70bc2 0x157a000c00100a2 0x6744da40518aae 0x1be1388273033e)))) (q (q (q (w 0x24220bac0090dd5 0x104457e41a78546 0x1ffe27488028753 0x9ec65888fb0e75) (w 0x23945a086dc90a3 0x1d2439380bb1213 0x69c399491f800a 0x26de00780c2834f)) (q (w 0x24ee64582a71275 0x29ee617804f04c5 0x2d46178b111835 0x336a542c25b0012) (w 0x3102562c5a901b2 0x29d42514ac78bb6 0x129e1d482cd094e 0x31a286c5db0a19))) (q (q (w 0x1bca063c5a901b2 0x106414a4a759682 0x2b4628b8497052b 0x17b22bcc5790ed9) (w 0x143c5b14ad98a66 0x316c5b28c2295fb 0x2b62588c5d9161f 0x1bec46e4ad98832)) (q (w 0x29c56846fb8fb2 0x53c0a4825b04da 0xa9c35f4ad1968a 0x29c4cf86d4963b) (w 0xba45a086c296bb 0x238620188e096bf 0x203c5b0c1530321 0x8fc57588dc96e7))))))) (q (q (q (q (q (q (w 0xa545a2851715d7 0x21ac180879c96eb 0xc063d283770c3a 0x22da435c3d7179d) (w 0x202c37d48b787d2 0x16fc2de8aea8df7 0x2dde1db8cf295d7 0x2df62e685d90f5d)) (q (w 0x2e0e37f815304b1 0x8dc3c58d3f1aa9 0x16042c281be970b 0x84432280190736) (w 0x3a457f845b08f6 0x6fe32886b715aa 0x7441088003008d 0x3a456a81bf08b6))) (q (q (w 0x194435b863f0c92 0xd6a001c05d0cfa 0x10cc422404788ca 0x111460784788423) (w 0x3c0b9435b8c32 0x2e1e1bc83988c8b 0x308a5ccc6231489 0x53c1ab4b9d801a)) (q (w 0x1916195864486af 0x2e8e287821d0acd 0x31d42fb85090c89 0x2eb60c484a49757) (w 0xe6c5d9c3750b31 0x19c61508670979f 0x17ea5eac11504d9 0x2d1451148239046)))) (q (q (q (w 0x2d1411f4a2395b2 0x1df43c18ad9852a 0x52401282370f26 0x8fa5eec2bf057a) (w 0xafc15e8b450292 0x168c322823f865a 0x84162868d0daa 0x2f745b38a0103c2)) (q (w 0x96c5b28c5b0532 0xaf41178ad096cf 0x2d9c3aa8745057e 0x2d9e42f8a8695a3) (w 0x25dc101850f0e81 0xa546468517067a 0x118430a835d046e 0xafc0a781490b46))) (q (q (w 0x2f765a282bd044a 0x1b5443d8b070241 0x288c3c482e90096 0x202c3ec86fd0e4a) (w 0x51c01282b117ba 0xaf411282bf0292 0x21ee453878a8fb3 0x1f743808a230e4a)) (q (w 0x52401287d916e6 0xaf411282bf02a6 0x8dc45387928fb3 0x1f643868725114f) (w 0x2b623ecc2bd044a 0x1f643aa873f0e8a 0x9415f82bd0292 0x80c0f087408fb3))))) (q (q (q (q (w 0x1bec19e835d12ee 0x8dc64682950a2e 0x2d140a4814f044a 0x184415882bf057a) (w 0x5246468b7483c3 0x1b4c3a28295857e 0x21ea0f0c1e10e7e 0xaf40a482251446)) (q (w 0x1f743808725057e 0x1d065c18b73113a 0x1d0443dcabd057d 0x89445341e183c2) (w 0x1c343aa8725057a 0x78656887d903c2 0x1e6436f879f0529 0xd1c24442958f5e))) (q (q (w 0xd742848645067e 0x168c37a84610c2a 0x1f6627787f28e83 0x36c105849714b6) (w 0x160c2de827304e2 0x17a40a4814f0832 0xafc15e8b450bda 0x8dc3a348a796ce)) (q (w 0x144c4538755057a 0x78614a825b03c2 0x1e6436f879f047d 0x7842ec8b7d0a9a) (w 0x13f40f6867a83c3 0x17a4064820b02e2 0xa2c14482bd168a 0x1704246827304e2)))) (q (q (q (w 0xe620f6c1e104a2 0xa2c07f8d5707e6 0xc8c3218663126e 0x32406d820b029e) (w 0x9c424682bf057a 0x1fac11fc25104e6 0x7840f6870b103a 0x11641058a1a83c3)) (q (w 0x20d4507827706a2 0x7b61db8cf3019e 0x7b214ac3e9090d 0x2d140a4814f02a6) (w 0x78400282bf057a 0x54c3fa832283db 0x94c1058149029e 0x22ac13b82bf057a))) (q (q (w 0x1fac2a6c0cf1292 0x7840f6870b103a 0x7b6277880283c3 0x19ee3b5827d1829) (w 0x15e23a3cb4b03c1 0x19ec3a38579913a 0x217c5cf467b83c2 0x18940028855112e)) (q (w 0x229e4f087ac8feb 0x15e62bc85a90fea 0x143fac855112d 0x7842bc867a926f) (w 0x1d2c3a3887a8af3 0x2da4453467b8af2 0x78439b85a90cf6 0xabc37a41e18af2)))))) (q (q (q (q (q (w 0x1b5405a8c1b194e 0x7822bcc6fd05d2 0xb6c3c741e194be 0xe3c4018a2f109a) (w 0x2c1c542467b86ee 0x19ec41d47478206 0x1dd233dc25b1696 0xdc037478f9036)) (q (w 0x2eac3c2481b807a 0x10842d1846104b6 0x8fc2fc874b0e76 0x1cfc1c885e10a9a) (w 0x188c52287450da6 0xe5a3c2c00503c2 0x188c44b4949981e 0x1ce463b8c5492ef))) (q (q (w 0x2c4c3a14a1b8c46 0x25dc39b8a2f0e9e 0x291450d8855071e 0x25de00283910c46) (w 0x1e9c0238b850579 0x1bfc2a6823f1066 0xe442f087dd101e 0x1e1444e81e1000a)) (q (w 0x2b8a0f0c78510f6 0x7aa2a6c38708ca 0x2420f5c5c90b96 0x206c074478586be) (w 0x288e1ba83ce9037 0x23aa522c5210bd9 0x2d7c3ca48eb87da 0xaf43d88237150b)))) (q (q (q (w 0x20843878757047e 0x78600281e10fde 0x8fe0f08a531271 0x2d4a568cb1b03c1) (w 0x8fe568823f14a6 0x2efc1cd4ad19696 0x65c0c98d310646 0x1040db80e7145e)) (q (w 0x1e0c1bb80cf09e6 0x1e2436d877d0f02 0x26ea56cc23d071e 0x28bc1918adb177e) (w 0x6dc07381970326 0xddc06784f30082 0xb1434686bb1377 0xba43a385790042))) (q (q (w 0x2e7c56c823d071e 0x1d2c4dd87428d1b 0x1a3439f86d30e8a 0xa9c1c78b9f047a) (w 0x8fc0f0825b1242 0x102c5f4423f95a2 0x1eb411f89a08d1b 0x359211fc1e10546)) (q (w 0x19ee33d884516d2 0x2112490c27d1ad9 0x313c3ba8b4b14a6 0x19ec3d682511242) (w 0xf2211fc23f10ae 0x210a1e4c38708ca 0x145cc8a871ace 0x23aa33dc753047e))))) (q (q (q (q (w 0x1eec1c3846513a6 0x9b40b78d390bf6 0x23ae2d18b410e12 0x23ac05389871071) (w 0x24544258b3f04da 0xa843c887531732 0xe3c06c867b0f5a 0x1411f839103c2)) (q (w 0x2a7c220467b9002 0x19ec31089369097 0x2f5428648eb847e 0x31dc42a825b0c8a) (w 0xe442fc84290bee 0x8fc33d8621000a 0xbe45298c389243 0x23ac49087ad0542))) (q (q (w 0x10a464785f718ee 0xe440f086210bf2 0xbe611f867b000a 0x17e463b8b4b1095) (w 0x19ea425c25b0c42 0x2462490c23f12ee 0x364425892107ce 0xe4433d82f9071e)) (q (w 0x1cda1f3c005047e 0x1eb41508a1b14aa 0xe440f0867b11d6 0xf9c17c8005047e) (w 0x2c58e870c847f 0x29428642f98012 0x200c16d884c814b 0x12d41cd8d31054e)))) (q (q (q (w 0x29c2cc82ef06ea 0x12241b88089024a 0xbe437a87250e82 0xabc230825b071e) (w 0x12cc56d43e79262 0x1aec1cd82db05aa 0xb4406b83cf06ea 0xba44e58747014e)) (q (w 0x24c415883e703d2 0xa4c28843e788c2 0x2243228121014a 0x271c22f861306e2) (w 0xabc37a825b090e 0xa9c3c440a58e4a 0xfa405244879076 0xe3c06c8b1105f2))) (q (q (w 0x96c11f85a903c2 0x643208458814b 0x11ac286c25504a6 0x22ac0728af9120e) (w 0x29c01080cf141e 0x15e44e587471ae2 0x3641f380a505d2 0x29623681e1000a)) (q (w 0x18542878bd5053d 0x96c219864508c2 0x76c24343e78846 0x2941f3825b0816) (w 0x45456341db83c2 0x108c32281db1396 0x29612d80a50866 0xdc42fa83c30909)))))))) (q (q (q (q (q (q (w 0x1bd403886450ace 0x2bf4080850f13ba 0xa6414d861f043a 0x2f3a0edc46106ba) (w 0x6ec048421d85aa 0x5bc46f81bd02f6 0x49409080b50526 0x13612d8371009a)) (q (w 0x79428884b30499 0x96c05a82ef02de 0x134322826d0123 0xabc30787250dea) (w 0x11841ae825b03b6 0x76e12d8b0e837b 0x2d4048810702e5 0x121404481250242))) (q (q (w 0x13612d83e9009a 0x132003c255000d 0x3642d486110c1e 0x76c39282af0dea) (w 0x8fc052838f037a 0xcaa026c1e105f2 0x2b6c25a85410a72 0xe6c37782d505b6)) (q (w 0x11841ae83cf06ea 0x1d1c17482d103d2 0x22601689cb014e 0x10440728af90a19) (w 0x33c50788ab120e 0x29c044857916ba 0x8416286f302de 0x1417489cb0e8e)))) (q (q (q (w 0x5ba044c46d04b6 0x96c05a811518d2 0x108c322809184da 0x22417c804d0866) (w 0x2cca026c25b03c2 0x44414a4089963a 0x22da052c5a30fce 0x2962d180a5055e)) (q (w 0x1cc00c83031a59 0x1c416480e5120e 0x4040f18835012e 0x182c3f3829901fa) (w 0x2242228169014a 0x29c05a8b77141e 0x8fc2d4838f01b2 0x121c06782f904b6))) (q (q (w 0x96c13681e10b46 0x67c1a640978356 0x38c0728af9120e 0x33c50782771176) (w 0x15e43328b25014e 0x6ac0f482e91396 0x2246348010814b 0x108c13680b5022a)) (q (w 0x168405280970866 0x96c0f0804d0b46 0x96c063823e809b 0x8a44da404d809a) (w 0x2bfc1cd80190f26 0xb044c680e91372 0x78449c815316e6 0xb0407480771766))))) (q (q (q (q (w 0x29c05a808902d2 0x78449c815304b6 0x48c042811e8113 0x96c044826c812f) (w 0x25341058bc68113 0x9dc13982c10156 0x263407382c910ca 0x121c067883516e6)) (q (w 0x54c04485a304b2 0x26c2044c1e11272 0xe645ae8bc906ea 0x29c0168153082a) (w 0x5bc00982d10de6 0x96c1748b4104da 0x10545ae40a58112 0x2d0413680130de6))) (q (q (w 0x22417480a50b46 0x2fa2026c25b009a 0x22620a847d0ae2 0x70a052c52518cd) (w 0x1aaa063c02b005e 0xb941b7827116b6 0x2bec50640e78392 0x1614283849682e7)) (q (w 0xe6c50e84190bc6 0x640e883a9073e 0x8bc02e89b50cfa 0x168c230861f0a9e) (w 0x334067894d0f4a 0x29c0b480e301d2 0x7a45a0826d0f36 0x2c5c3cf87990dbe)))) (q (q (q (w 0x6f616081e10546 0x260a0e1caed1751 0x1ea4136824f0d16 0xaec2bb85210386) (w 0x2dc430f854f037a 0x7460f082a314fe 0x2c1413b85e50391 0x267c0a4814f0576)) (q (w 0x6f41bb80cf1176 0x9b43d287ab014e 0x7442c885a30b42 0x7841518b7103d2) (w 0xdc3ce41bd88da 0x3a44a6822f136a 0x1e6c053816901c6 0x1e7c3cc8b4104da))) (q (q (w 0x7841518b170582 0x7463d084b48393 0x1e7463387a9153e 0xd7c4e383e9043a) (w 0x70c5f4857d0816 0x2d04136879b014e 0x2dc42d4838f01b2 0x63407341db962e)) (q (w 0x39e2be8c6717ca 0x7240a382bb03b5 0x78415181bd047e 0x3940cf8546831b) (w 0x22ec0a4814f04ee 0x72405380cf120e 0x168413687a50f56 0x7a40c685910b46)))))) (q (q (q (q (q (w 0x6ac0f082a30f3e 0x9b406c87e4831b 0x11140448301014e 0x10545e582c108fa) (w 0xe3c0c687a702a6 0x8fc0f082a30b52 0x6341418b6c831b 0x8fc2d481e101b2)) (q (w 0xbdc4c484bc831b 0x3a440d84d70032 0x22ac5df86390342 0x1a6413980c904e2) (w 0x7260b48a74837b 0x12e42c583790ccd 0x6840de81eb0aa2 0x9cc0648271177e))) (q (q (w 0x19dc31f864d04a2 0xd840edc48d00ba 0x7a45a086f302d2 0x11b438587eb103a) (w 0x944138820b0356 0x8fc0c682c10f5e 0x78e0f0804d1276 0xc241cd82f31445)) (q (w 0x87425a884d05b6 0x1e8210ec6f304ba 0x144c073884d153e 0x87412e870b0fd6) (w 0x3145a085a30de6 0x200c3d7825104e6 0xaec06d80df03da 0x20ec23081e3029e)))) (q (q (q (w 0x8fc24688ab04e6 0x11b40c687af04a2 0x37e0f0804d1276 0x102c278849f073d) (w 0x3a40a382bb00d6 0x3640b980ab006a 0x8fc3f5881d071e 0x37c3ba87af04a2)) (q (w 0x1340f0893b031a 0x3fc2e48290806b 0x18e4331869102e2 0x116c05586b50d66) (w 0x343c209840d01d2 0xb04002807f129a 0x140c0de406b82a6 0x2b540df88dd039e))) (q (q (w 0x19dc31f864d1156 0x9c4105848d00ba 0x2efa06fcd5304a2 0x1fac0d580df0392) (w 0x2074246864d108a 0x944138820b0e16 0x2a0c0b940ff8f5e 0x32403580ff0eea)) (q (w 0x22ac13882730582 0xd44228153091a 0x1fac38587af04a2 0x8fc002818d103a) (w 0xd60f0804d1276 0x1cfc5ad8bdf04e1 0x1b4c3a2864d0066 0xcc01b87428067))))) (q (q (q (w 0x38c4a680cd045e 0x314c160822501d2 0x1364c18bee8067 0x1a7402680e71461) (w 0x8fc369873f071e 0xaec0a7814908da 0xce629803303c2 0x1d341608c530111)) (q (w 0x8fc5628033157a 0x1cea019c0350eaa 0xcc3aa804d8546 0x1ea2019c1e1006a) (w 0x1e8400b80191316 0x89411784fb136a 0x13407182c101d2 0x2dc41b0879f0f32))) (q (q (w 0x5e0b481e10546 0x1ea401ac7a1095d 0x5c0a482bb01ce 0x1a0c0e18361140a) (w 0x1e6436f826d014e 0x7841518b71009a 0x175c2dc8595047e 0xcc2ec893b0baa)) (w 0x1783c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523808833),(1,6327913221900235367034172887612003915839707487714118975225862),(2,8523522113),(3,163423500613363925623444127748),(7,128657491853459),(8,128657491853475),(9,123156175143008),(10,17047486617),(11,9408974453423150211097),(16,10872832007),(17,92367097438215),(18,7),(19,9335178522160624599084),(20,3763460089245669244944),(25,9408974522142626947097),(26,125908712530083),(29,1139539363417579677),(31,193140711459882176623574925321),(33,9740061028098951421956),(34,9740205143287027277828),(35,9408979008708549238941),(36,136900540416152),(38,837755300987019325),(40,4685941425715100000301),(46,14942214005766452543494),(50,76171514105143635567362132),(54,8523726907),(55,31132717844417264813735940),(56,95668115996806),(60,59380607361033),(61,237713202408993702686436294662),(63,53332488495121),(64,66498742336053757865033852),(70,140754200338601),(72,619044377251561550121228542086),(75,990878240020267153),(76,74356907868128918665101461),(79,10403119255),(82,4464566976134219407380),(89,7859042644861767557144),(91,66498890031626627358892166),(99,12349415559),(101,564532698138107373520033136656),(106,10256777031044749778962),(107,86871620378770),(111,94295447315325375107275116765306374553257834316955654),(112,138546988621889),(115,1349342103775625251763181951434177507389210630),(117,1121523314097201315),(120,609136321583652858813794033732),(132,120409074008211),(133,75565907348601459046580370),(134,117108190126104),(137,563006585048834121),(147,4501298320950218342431),(150,8523079707),(151,88860733674070117867438120),(155,75564763609927145485369478),(156,1139545959749345458),(160,609131789255712101704511185042),(162,2190757757738542530249385280995334),(168,136350717378624),(171,486445941139021859),(172,237708063293524588112805756934),(173,783714856385847430),(183,9224480020230516654214),(186,89070643503128),(190,7449493551),(193,973052306676266550019525984292),(200,6510207008),(202,1157564200911634496),(208,10847144907794660253730),(211,1134990673343651864),(212,68723839295536),(214,69827377504316),(216,8523210793),(217,563005484463366180),(226,16711630906),(229,136350717378708),(230,14905536726140376105006),(232,1031444174590025891),(237,760208339988874509678749547929030613811866354171989065734),(240,46733606748185),(245,307046307753885169028048576532),(250,11342676121),(251,1157564209166270528),(258,995408229403304106),(263,92369178493049),(264,9298154421377741848672),(267,105015240040582),(268,11476992167),(271,9224480042772183007402),(275,1135035763589218428),(278,17046863998),(282,8412688192240398573716),(285,16644251768),(287,1148483881381928985),(289,1582186420220897410657437207363590),(292,11879678120),(299,549494685379813411),(300,2147688455),(305,8043699253277296402579),(316,47832715542553),(323,8670965112976415367317),(326,12483289155),(327,11275280489),(331,463922444504809545),(334,1040463),(342,38387933104198907553398804),(345,139103926198485),(346,17047216314),(347,235228555994759613458237407236),(354,10872832067),(357,262469585527588075253608267780),(358,250093812170447533423001124868),(359,108312768168070),(360,13355991186),(361,116009349562502),(363,15838511168),(366,544961945942671368),(369,842241856305274962),(371,11953868503918762827780),(372,102815948365981),(373,11953940565911115702276),(375,14228750533),(376,15302492357),(379,179226167279687),(381,179227241136199),(382,1753287),(383,1884359),(394,89070979162136),(395,14942340130748496445506),(396,128657693253756),(397,112710814679174),(400,1117014211945234516),(401,118477608307068424572575750),(402,120407396073606),(403,129203489095814),(405,128657491853447),(409,69826371051545),(410,468429892825489444),(411,4612154448320548937796),(412,269902968640626434002379194434),(414,425883413369146834369548369936),(427,35738154639377),(428,486444291670220836),(429,633902378470293669814796558368),(432,4362280977),(436,7822261755501461258324),(439,12396644407632368042000),(441,14027423888),(453,137455464046739),(454,981902380739747986),(456,139105066270805),(458,3837377677628765667349),(462,3837377681477190918164),(468,68725584339012),(483,999917878962077846),(484,9408947483511224983702),(486,139104060407995),(498,8523227183),(507,468400752277372933),(511,995415926722871430),(525,262472305979671137239970709570),(526,67074169061402),(527,16643981396),(539,9261296970277639069883),(540,8154420250116200046739),(547,2150175607069896720337866078683142),(552,2576128491667288936085706539925510),(553,138549807513624),(555,12913153249393756520478),(556,12913288357932669026334),(557,12913288357382577635358),(563,1008928926708973726),(564,76775977033002188277334168),(567,11342684313),(575,9261319493223376789691),(581,131398619496496),(582,3959676953),(586,1139548160047939757),(588,9335178522157537624112),(592,139099832025188),(595,1393938149156030701489274671420268841783050244),(596,2875687),(600,125908377247917),(607,1053962173263544378),(613,436896996973027336),(617,486445391383535689),(618,60480052568105),(630,8412706206641659478157),(637,71335257415371104779002013),(639,172881389083390622154782520503118493630470),(642,1384601),(651,8389484604),(652,139105066909760),(653,563017030812082268),(661,970583378695953346030236467206),(662,166075907675347485572060563625890577367058),(666,10883876259756947587076),(674,65289927304999855864143992),(678,631424986976058851116046663832),(682,139103590449325),(684,1139548708125474840),(687,495453140393926701),(689,13503584176538450182190),(691,131407344877742),(692,139654017663150),(694,102816686514200),(708,123157316124768),(738,14295523485),(760,74357719448282776548294758),(761,141304224587997),(781,1153061708313116862),(782,50583374045252),(792,16711491747),(793,14352044320389790793794),(794,14499438098204019703812),(795,1058443780578132131),(796,14647012050793696116740),(797,5354813648654648176182131672875017),(798,14794766178158820032578),(799,14610172612439680614406),(801,15089787958356128956422),(802,9224480051020600803506),(804,3252489),(805,14351918195407746891782),(806,14462598659850004201478),(807,136347495235608),(808,14794640053176776130566),(809,959355791273533464),(810,3763523139640452431888),(811,3219781),(812,3252501),(813,6198668994458052558888),(815,3252503),(816,842268248611397716),(820,14295916701),(821,140203706343622),(823,3252517),(824,633902076238838700178416312379),(825,140204713124024),(826,3252519),(828,3219755),(831,1148547113099509926),(832,11543126057),(836,486445941138989091),(838,995364244374069268),(840,14499618272979467206722),(841,3252549),(842,3318085),(844,3252551),(846,10469974121),(847,67706745759911858353963104),(848,14610298737421724516418),(849,8523825259),(850,1139532766214004890),(851,123315045777652445849600045),(852,16912646268),(855,2515256504055474295104290190131206),(856,1153060607592235052),(860,4612140935321771196489),(861,10872832072),(863,94568872820780),(864,92369849565224),(865,139648849559678),(868,125355198398564),(869,10872914066),(870,126454710026342),(874,117658617004118),(878,116559105376340),(880,1013428677710069917),(883,10872832064),(884,102815948316756),(885,89070643593240),(888,436884902009741337),(889,138549337931900),(892,7859015606219693621292),(893,529870376669163829950157144080),(897,68723839295529),(911,128657491853376),(914,1148522920890466438),(944,8117526748223207784582),(947,8449590665596907053196),(952,1108014715043799218),(959,8117526761969183522950),(962,6493974569610130817105),(967,1135044005832130600),(973,102265454215226),(982,12483231802),(986,1139545959749345443),(989,1139541012483776675),(998,1053962173800874068),(999,120960776315028),(1000,65894279507321682803384404),(1001,136900540301351),(1003,1026913082406707240),(1004,8121032783),(1005,990909029164671124),(1007,463918594670272537),(1009,89070979162196),(1012,549497985189953586),(1014,1067470223769706644),(1016,563009333559468092),(1018,140754199847038),(1023,1134975283939319909),(1028,866596112242180292797012377630),(1030,1153061709319676061),(1032,1139539363417989184),(1034,9482747966750614061140),(1035,1157562001888608352),(1039,5192923331761314468430139832377428),(1041,9372085537604969152608),(1050,5839044633),(1051,563017030409297997),(1060,1769950938916765700),(1064,11342651450),(1065,2576175533691123951939647688900653),(1066,16712130686),(1070,1139548709266817108),(1071,4362567725),(1072,4362559533),(1073,6308945942),(1074,6510272543),(1075,57181517660207),(1076,6912696361),(1077,77380661416333875755925656),(1078,811046),(1079,116558500888616),(1080,123155571187808),(1081,1139532215987470420),(1082,66498742336049359281397801),(1083,136905708208297),(1084,69521647352004485703180361),(1085,1008892082800525337),(1086,563017030878896187),(1087,68726725025851),(1088,9150418323259165704328),(1089,68726724984891),(1090,1876077),(1091,1153060607123234942),(1092,2150158270771006118228631549427716),(1093,1458197),(1094,129757741818061),(1095,140754468954238),(1096,125902470742076),(1097,3984965149814423920681),(1098,486445391383207977),(1099,140754200477865),(1100,117110337847449),(1101,1153058410315030681),(1102,53330676514841),(1103,140754603155640),(1104,37783433161278111927910445),(1105,11342651456),(1106,14295572633),(1107,102262635159577),(1108,121504424476780),(1109,5838880793),(1110,14295646365),(1111,11946664089),(1112,140754603155625),(1113,1126035161202704531),(1114,1126035161471426738),(1116,136903627808937),(1118,14295695507),(1119,1144051210053787846),(1120,9076770979996407218326),(1121,1121531561441165465),(1122,136905708183705),(1123,140754200355000),(1124,116560783319124),(1125,140754603188460),(1126,16711360660),(1127,8191327264458147020934),(1128,3579060203603771072537),(1129,125908645748947),(1130,140754200355032),(1131,9335178522164785946787),(1132,572013784035156041),(1133,1148557009912266936),(1134,2150158270771006118235229424582662),(1135,1507491),(1136,122606016749714),(1137,1139545961427255474),(1138,1335444),(1139,116559575195732),(1140,140754200232105),(1142,101715094208552),(1143,9482581286284998475860),(1144,101715093749800),(1145,53332488560672),(1146,1139539363417989216),(1147,954858789118541908),(1148,147019264542846490786640585676071392100392),(1149,1532088),(1150,7822198678715110162497),(1151,1026939476591968404),(1152,4362444832),(1153,12349284499),(1154,9408852906269715611798),(1155,47834460618772),(1156,116558769848404),(1157,990912329042010260),(1158,8191345281055881388189),(1159,68725651243067),(1160,572025878931275821),(1161,1040440374097272857),(1162,16980418733),(1163,69827176439895),(1164,140204713124056),(1165,563003285440167968),(1166,887266306096152584),(1167,116556755902488),(1169,65289853292827638014066824),(1170,544757697216952380030431273008),(1171,1108004270019068039),(1172,138001259675772),(1173,1139529467410686109),(1174,16711852185),(1175,1139536614504374429),(1177,3726530559656511979545),(1178,35738154770464),(1180,9298167914030587977789),(1181,1135009372222005309),(1182,1148557009979646172),(1183,4685909891719736336409),(1184,572016533216960585),(1185,8523595827),(1186,1053962173263708200),(1187,468414498119122961),(1188,9445872513889673560132),(1189,4464612024227000295492),(1190,4362215433),(1191,9372072020758840697010),(1192,69827377856572),(1193,486445940870610961),(1194,486445940870750225),(1195,544994935452770340),(1196,9372085537054878638278),(1197,990912329042010308),(1198,1139531116543770772),(1199,8449599696438547857613),(1200,68727664844860),(1201,1053968221517553861),(1202,56631627194409),(1203,4612172464368527048740),(1204,116012168552597),(1205,409607),(1206,6912622633),(1207,2056340),(1208,3837377657284981891077),(1209,628940037776913478527738871934),(1210,68725987041340),(1212,563005485268770880),(1213,16980418765),(1214,140204444491929),(1215,328785314934104084),(1216,35738087718957),(1218,454914145604149268),(1219,454911396825079828),(1222,436884899660742676),(1223,486444290798067748),(1224,3579096243393221804052),(1225,14832795845),(1226,1053965472738410592),(1227,328798509677707289),(1228,468427692459982856),(1229,15369609357),(1230,139648245415994),(1231,50583374045204),(1233,1062962223612510365),(1234,1004422576154566802),(1235,139105066459262),(1236,9445854497300731469977),(1237,544996034964398150),(1238,572013784303591497),(1239,1053962173935091798),(1241,1031384794787348549),(1242,193138595101796555179694358532),(1243,70730204182747225743622293),(1244,563003285440184340),(1246,972894630655230105),(1247,1728660),(1248,118761551593620),(1249,68725651284027),(1250,9933094970),(1252,139104999932013),(1253,1532052),(1254,12349317204),(1255,136904701575352),(1256,16711491732),(1258,8523849822),(1259,29017208250474767954673670),(1260,1040434329870999715),(1261,314463973613630281050847576070),(1263,837765198806908986),(1264,5838954521),(1265,69827377725500),(1266,486445940870815792),(1267,15033598048),(1268,67626139820100),(1269,463042169349179571497212215443),(1270,136904701575321),(1271,130300517498972),(1272,9372085528807870210174),(1273,756671264898981928),(1274,1013428127954256029),(1275,1148555909394112725),(1276,29319919527919614859747397),(1277,31435797966661147397750805),(1278,69827377856604),(1279,9445881518899032973502),(1280,1126004372998037667),(1281,4686036011752366809148),(1282,563017030879158357),(1283,1058471818326024355),(1284,119686534126683053747281926),(1285,15301812329),(1287,51682885672985),(1288,136903493476536),(1289,1067481769849692332),(1290,69825901404201),(1291,483350),(1292,1148547663124029610),(1295,1139548160047816861),(1296,1130524467246309524),(1298,140203505017030),(1299,16980418772),(1300,3959808041),(1301,3726571092053426774024),(1302,12349317184),(1303,1876180),(1305,35738087694377),(1306,8523825255),(1307,837755296960454701),(1308,837764099160416317),(1309,486445939729899565),(1310,140754468700286),(1311,7969961829220125499451),(1312,3837341646082565283910),(1313,1157564209166024768),(1314,68726255484988),(1315,139650325790778),(1316,436889300727308313),(1317,4464598510128509558820),(1318,128657491853468),(1319,11695587048793571459078),(1320,4362412064),(1321,53330676359193),(1323,1159778962943530988709957474658654256957014020),(1324,9445872493555486244908),(1325,7248609359),(1326,10847144907794660253733),(1327,4362567721),(1328,1507475),(1329,9187316311155169304637),(1330,619035912999743154159323676818),(1331,140754334720216),(1332,137455463973027),(1333,1148553160681996466),(1334,130299107868720),(1335,53330676416537),(1336,119686534126684703014723590),(1337,1107994371125469286),(1339,1053962173263740972),(1340,972895723387936791),(1341,66498963701488990584733843),(1342,4464566979983315640356),(1344,112161730060429),(1346,1144017120226426924),(1348,563003284097703961),(1349,139102986076269),(1350,45943645743866037147992084),(1351,436889300593090585),(1352,454910296507916324),(1353,1108012510449975355),(1354,1139541012483776576),(1355,51133398310982),(1356,6174711875),(1357,7046955049),(1358,6510313551),(1359,140202431144114),(1360,136347495768105),(1361,328789163828871193),(1362,2576128492272046993798200480104454),(1363,463926292795433001),(1364,9187505487634192973976),(1365,68727664771149),(1366,2576128492272047016320048250077190),(1367,29017097570010325697363977),(1368,123314344747336099095494722),(1369,454916893577682985),(1370,139100973129882),(1371,8523669563),(1372,69825498636347),(1373,35187123757065),(1374,1008892082800304153),(1375,9187451444438664528022),(1376,131407546204334),(1377,609131789255725619103550439576),(1379,1058448728716058778),(1380,139103993372868),(1381,139103993372892),(1382,11879645343),(1383,572016533216559145),(1385,8264897985497432129561),(1387,58830852235300),(1390,436884902009765913),(1391,14610312254268725903426),(1392,123156175167584),(1394,1212563),(1395,117110337716380),(1396,8523309103),(1397,170161621923120560733709241231338230718470),(1399,8523825231),(1400,69827175915551),(1401,35738154688537),(1402,69822948040727),(1403,307041169819187842248950251586),(1407,5704802324),(1408,55531042021440),(1409,105784551419031454325391380),(1412,17614238560734473457059873700251541510),(1413,17047117950),(1414,468430989316923400),(1417,3726571101399275610137),(1418,92368909320232),(1419,1466426),(1420,3578961117263801163801),(1423,47152018080079915230937104),(1424,8486466129993457279001),(1425,982950083301382103002163331078),(1426,89070979162191),(1427,486447590608248900),(1428,6979969092),(1429,499956736397221924),(1430,53332488216599),(1431,481942341511651369),(1432,1876037),(1433,138549337956476),(1434,9335038892430503157908),(1435,563003285440004155),(1436,1153058410315055257),(1437,563017030409396309),(1438,563003285440045115),(1440,1286291),(1441,68727664508973),(1443,3984965149814021595204),(1444,3984951634066867298345),(1446,1121523314097193122),(1447,563006585048506409),(1448,68726255263803),(1450,4612172464368527114300),(1451,563005485268770889),(1452,14295720089),(1453,1769950940862922756),(1455,1144017121300422782),(1456,53331616079897),(1457,128654404575399),(1458,1126004372997906579),(1460,16711639209),(1461,1121518367436087494),(1463,53330676514847),(1465,123150604443673),(1468,15302615237),(1469,1026939476592181396),(1470,140204577882170),(1471,1026939476726423700),(1472,1139548161390158037),(1473,123149664591879),(1475,50583642480660),(1476,69825968529478),(1477,1153058408234418329),(1478,68723839205421),(1479,1876053),(1480,495449290224181289),(1481,633902378359595186569741991968),(1482,1139531116745236628),(1483,98417834737708),(1484,9408979012003191308373),(1485,990910679707459780),(1486,75566940505900969258008739),(1488,1067461420562292834),(1489,16040902827),(1490,4362461216),(1491,68726725304412),(1494,3984965149814423920645),(1495,69825901404230),(1496,463918595744276488),(1498,2150185509078721673959301611405318),(1499,10256772556582583205911),(1500,3837359656632313913361),(1501,436884902009708561),(1502,9408960997608574730390),(1503,118780098020886115820675078),(1504,1148554810687758552),(1505,136904701427878),(1506,6912548886),(1510,140204444491989),(1512,463918595274227737),(1513,14462814860124271362078),(1515,68726657876013),(1516,1121517267924459668),(1517,140754200354985),(1520,486445941139071012),(1522,3984965149813551693844),(1523,68726658211900),(1524,563009333223923732),(1525,76472675639914607999221804),(1526,105015307264163),(1528,9408970009756571443397),(1530,16040943845),(1532,12550627475),(1533,12013813824),(1534,12013854784),(1535,69827377799260),(1536,1026904286313685016),(1538,1117008714118381652),(1539,8117540287063797284998),(1540,116559775957041),(1541,9482747944760381505580),(1542,117659287601201),(1547,101163458895933),(1548,8523849831),(1550,69827176489007),(1552,1212480),(1554,69827377872990),(1557,125902605230140),(1560,1153060609606901989),(1561,139650325954686),(1562,1144051205892448382),(1563,1144042962843959422),(1564,76473302856242410617045036),(1565,463918595274252313),(1566,9371702663457995939865),(1567,1153060609606901933),(1569,1144003376062832766),(1570,140754200232062),(1572,59380608049219),(1573,74357350594493037107789976),(1576,391853302507372569),(1577,1531925),(1579,563005485268705340),(1580,14295720093),(1581,986392784549593245),(1582,14295441466),(1583,120960574849172),(1584,563003285440069652),(1585,9335038892430503157900),(1586,3984965149813551734804),(1587,4464598510128509558804),(1589,572017082570080347),(1591,8117486221324723634324),(1593,1157562001888378944),(1594,140754468946125),(1595,140204713124045),(1596,136903761911961),(1597,1153060608197533883),(1598,15301681193),(1599,1144019320659271838),(1600,1153058408905744510),(1601,76473302901284455144849452),(1602,454916893577846829),(1604,8264871014483444801632),(1606,4362567727),(1607,1139548161390157981),(1608,1008898681950707761),(1609,1053962173263577112),(1611,13503584176538651508782),(1614,3837377677628564643910),(1615,483366),(1616,454910296977907782),(1617,9335183035107242082328),(1618,139105066909852),(1619,1148522371134759059),(1620,1507481),(1621,129207985799341),(1622,140204578537635),(1623,53803582312004808348926092),(1624,12349317273),(1625,563009333559468052),(1626,2550341651),(1627,8523620443),(1629,27490341003283),(1630,76473192162267170082062360),(1631,68723839180841),(1632,68726724976685),(1633,15302287460),(1634,75566940483363176556175494),(1635,3984965149813551734820),(1636,76473191901026502099288212),(1637,729669461565677652),(1638,71637488915331101794599060),(1639,123616244075262640916799494),(1640,140754468831419),(1643,619041656910199498721222557852),(1644,77380587521249745423573053),(1645,136351992578200),(1649,3837377681477190885412),(1650,15302434957),(1651,12349014074),(1655,3837386673830354034724),(1658,123157651595360),(1659,123156644962400),(1660,549484237871702051),(1661,85768819892295),(1662,76776124651994073097543806),(1664,123157651554400),(1665,292766964148076561),(1666,139650326012030),(1667,139647909871674),(1668,8523595835),(1669,563017029805154349),(1670,1139539363417522260),(1672,139649319379070),(1673,9335115469570643828884),(1676,97867676278827),(1677,139654688088190),(1678,116554742792273),(1679,7969822186296669536391),(1680,1144031413609152570),(1681,139104731414715),(1683,2023572),(1684,9932636218),(1688,1026915278745280556),(1690,727947130590235460932083179554),(1691,1139548159443837101),(1692,9335047891933377831061),(1693,172881056776391677436787119654297764478982),(1694,1053962173263659080),(1695,1139548158436941981),(1696,9335106465116410019864),(1699,1053962173733765266),(1702,828732156934807616),(1704,454910296507916329),(1705,53332018831392),(1708,140754468700347),(1709,1139539363417530432),(1712,5213205741666275139436277922758697),(1715,53330676391961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0411780df03b5 0x482035c361000a 0x1ac0a381530422 0x5ec0e3829101fa) (w 0x2ccc0b48271031e 0x9440d5826d014e 0x7a42d480d90506 0x99c38587eb103a)) (q (w 0x1ebc1138755009e 0x175c2ea893b002e 0xcc2ca85b90bb2 0x2c8a00bc23f03c2) (w 0x9cc4c6825504a6 0x1a143438651019a 0x1b6c3be87830556 0x8dc11782410f16))) (q (q (w 0xa142f082c103c2 0xce00280171732 0x263411780cd0ca1 0x1a7c01083610582) (w 0x272c05380b5164a 0x7a417482ab0d0e 0x2e6414285e10066 0x86002801703c2)) (q (w 0x96c21e80911329 0x138c07340338e02 0x287c565899480d7 0x1f744e4806b107e) (w 0x67c42040898dfe 0x20cc2d180328123 0xce044840b133e 0x131413b80910d5d)))) (q (q (q (w 0x2b840678a0f02ee 0x17e414f860b0c1e 0x41c62d8b351066 0x178401980470852) (w 0x51c44586ff04b6 0xaec1c88b9904b6 0x840a4814f02a6 0x1400b823f03c2)) (q (w 0x272c29d89b68043 0xb0411b87388067 0x17dc63a84210066 0xe3c06c86230bf2) (w 0x5c01080050722 0x11e010874d0067 0x38c06680cf0005 0x29440028b8316e6))) (q (q (w 0x11c001c241045e 0xcc4e580a71202 0x1aa019c2c1050a 0x96c2fb85131116) (w 0x31ec3a786d30e7e 0x54c15d8abd0c46 0x840198149029e 0x5c1c8823f03c2)) (q (w 0x172c12b4021800a 0xce2718183072a 0xb543c084ef0611 0xbec019878d0966) (w 0x2efc34c806f02d6 0x193431f80ab01ba 0xb041b0820b01be 0x1234455827304e2))))) (q (q (q (q (w 0x1df43c1877904a2 0x2944002878b0db6 0x5a400940479202 0xb041b0820b03b6) (w 0x1bfc1288b4104e2 0x17843d387dd101e 0x845cc890114a2 0x2260028017047e)) (q (w 0x2bfc06f89010005 0x14528826d014e 0x644160825906c2 0x24657f80de8007) (w 0x9641b08a51000a 0x17c206ec1910582 0xb141e7806f0c1a 0x9cc06289af05a2))) (q (q (w 0x1c1a073c271031e 0xb14193867f00de 0x9c40c780e705a2 0x1e6c06e80ab1156) (w 0x93c0c883611a7e 0x16441ad825d0b2e 0xc12f8391008e 0x5c0028b990112)) (q (w 0x293a06ec23f0042 0x39e1558273019a 0x237431a85c919f1 0x31243f040ff8c9a) (w 0x244055839301fe 0x116c23c847b0ae6 0x9c406486510d6e 0x354c24688ab04e6)))) (q (q (q (w 0x17ec28980e70322 0x3741f7892f0852 0x2240c88003049e 0x240452883910bc2) (w 0xb04117825906c2 0x140f08b99008e 0x11e11f80170042 0x76c0b48b410025)) (q (w 0x9643d387dd101e 0x1bc30985f08113 0xb4436a82c5079e 0x244062818f0156) (w 0x39c455827304e2 0x16442cb825d04be 0x2240018191049e 0xd8412c822f008e))) (q (q (w 0x8fc52889010582 0x7845cc80210bc2 0x20fa001c005002e 0x17ec24a851300d6) (w 0x2222023c6ff0fba 0xe7417288dd0336 0x13dc564883f09c6 0xe7c4ca837905aa)) (q (w 0x11c20584290732 0x9cc13880db0192 0xa84128878b1a7e 0x1e9c3ee880f0dfe) (w 0x5240a781530576 0x8fc0f08b990006 0x8400280170722 0x11e3118cd88007)))))) (q (q (q (q (q (w 0x26d40b580330941 0x9cc138864d0156 0x8bc06f8251091a 0x1d3452882c106c2) (w 0x1cec39f86d30e8a 0x2af40f08a39000a 0xc00b823f008e 0x2a12001c1e10042)) (q (w 0x78442d8017854e 0x211a010c003000a 0x30d4647877714a6 0xc42c80210722) (w 0x2d43614021800a 0xc00b81e08067 0x2a0463f4017800a 0x2b2c0088c5b18c6))) (q (q (w 0xcc035884f143e 0x96c3f7870f014e 0x96c13688230a26 0xb041b081470292) (w 0x842368435046e 0x1e5400b885b1252 0x211a00bc003000a 0x143ca80171ace)) (q (w 0x140018b5f0006 0x865298776802f 0xc00280170ead 0x30d40108816802f) (w 0xe44338875710b2 0x5c3d882a310b6 0x86002800303c2 0x19340ed816b0305)))) (q (q (q (w 0x208438782c1045e 0x14ec61b83ef0fde 0x12341b08d3f1046 0x125442784e304e2) (w 0xa843ca8757086a 0xa8c42d839108da 0x1ec4128802103c2 0xce0028003002e)) (q (w 0x1c3c15d80db00d5 0xd8441185130fde 0x12544278273091a 0xa843ca8757086a) (w 0xa8c42d839108da 0x1ec4128802103c2 0x11e0028003002e 0x18b40238a510065))) (q (q (w 0xa8c42d83910ce2 0xc0f080170f62 0xe01085a9000a 0x5e0018c591059) (w 0x20e460283d11209 0x8641680c5019e 0xc019c27d1399 0x1ae3128c80808f)) (q (w 0x944001802104e5 0x5e42180170f5a 0x7e40fd816d03a9 0x17b42f48aeb0676) (w 0x2f02010cbd70a52 0x11c3b4876d07ba 0x17fc001801710aa 0x1e445448856802f))))) (q (q (q (q (w 0xcc3b44047802e 0x246544878e8113 0xc04880330eb1 0x17e200bc047002e) (w 0x178419085cd0c46 0x1bc442140478006 0x31643d64047808e 0x20b43c880470542)) (q (w 0x222023c0170006 0x11c31085f90876 0x5e00180170b9a 0x1162023c2f51069) (w 0x1d4a044c3bd0b7e 0x96c2cc4091802e 0x1ac3a640db8bb2 0x37600185ff0e92))) (q (q (w 0x3743aa8a890e71 0x22c206ec0170122 0x37404880df8c42 0x2e4a00bc0170e6e) (w 0x107a048c3670916 0xdc18440dd8006 0x16c444e88ee81cf 0x9f460b800310aa)) (q (w 0x20bc3b480dd0bfe 0x2da406e40ff8006 0x5ae42a85b08293 0x298c5e6803310f5) (w 0x37407f80030292 0xc01987548293 0x1eb2019c0dd0292 0x22d453241498b82)))) (q (q (q (w 0x272c62c80b9198a 0x215400b817184b6 0x1b6406e80ff0bfe 0xbfa0b9c0330bb2) (w 0x2b4c312886b11aa 0xf4c3ba82a301b2 0x1eb401980ff01ba 0x5cc45340ff82e6)) (q (w 0xce01980ff0ed6 0x3fe69f881f0bed 0x37e06e80df0065 0x17e429d84251289) (w 0x18842e68c770bee 0x37401980df0ed2 0x217a00bc003002e 0x20bc3c380dd854e))) (q (q (w 0x8a45c640df8006 0x2262c0808882e7 0x5de1be83f10779 0x2242f585e90d4e) (w 0x60e32886430d6e 0x6362e082511141 0x96c0c8c8ad0e71 0x6f649d82a70337)) (q (w 0x60c1a883530781 0x6fe15382be8307 0x2af40c68c590f4d 0x24ea0dfc1bf02a6) (w 0x53c68140db81b6 0x20cc0678182829f 0x53c54487dd0dfe 0x1e2a0c1caf302e6))))))) (q (q (q (q (q (q (w 0x60e0c181c3913a 0x19e40c682370041 0x1d1439f86d30c9a 0x2bcc0b9814f0dc2) (w 0x37c0df83d10702 0xf4437087388043 0x37c01081c30702 0x37c2d1838101b6)) (q (w 0x149c0bb833c8043 0x1adc04485e90bd6 0xd5c64685170ca2 0x17fc0c18af308da) (w 0x1e2406787830db6 0x37c01080dd037a 0x2262d185988043 0x130206dc38113e9))) (q (q (w 0xce206fc2f509ba 0xa2c2f584fd07e6 0xa8c2e085e90512 0x1dec1528796829f) (w 0x259a0bbc93b0f92 0x13ac0c1c1850a5e 0x29ac5f88598831b 0x17342fd41bd8766)) (q (w 0x1dec0c2875c837f 0xb468f41c38f86 0x7262d084c8838f 0x1dec3cb852f1105) (w 0x1dea0e7c7c30f92 0x2e44e541db8002 0x78e52185f683c3 0xef41dd80d30051)))) (q (q (q (w 0x34e2ed810a8053 0xbf20f6c3d31735 0xf7453341f987a6 0x1eea0fdca431702) (w 0x82e2fe85f90ba2 0x1cd2108c3e111b5 0x87600088310006 0xe041e98d230a89)) (q (w 0x1f2c372859d0b52 0x8a621d85fc844f 0x1c6411fcc590e25 0x9662128cbc849b) (w 0x9c4144818f1a31 0x14393428984a2 0x936151824c8527 0xe042cc825d180d))) (q (q (w 0xba438b42958b4a 0x2460a980908557 0x146a15dc6930d59 0x9fc44c42c58b7a) (w 0x1f0c4d687b68593 0x16743e2897d0f96 0xf8c2da859f0f7e 0xddc4a442d184fe)) (q (w 0x188446d83db0f7e 0x1edc16d827f0b9a 0x18743df42f9802a 0x44c3e289ed07b6) (w 0x1f0417c87c9082a 0x1f0c16887b705b6 0x24b43de4113971e 0x176c23f41138226))))) (q (q (q (q (w 0xbe645a896285a3 0xc0628c843d0e79 0x1662181c8e517f5 0x1b9a184c8d50742) (w 0x14e438f43219682 0x89c31543398a82 0x1efa113c3d311aa 0x1f1417f88d908d2)) (q (w 0x1edc08987cb0f82 0x256411382fc8677 0x11b40fd42278676 0x29720fdc919044e) (w 0x1fb417841af835e 0x191219dc3b3044f 0xb4c1d6433d8b1e 0xcac008800f059e))) (q (q (w 0xd5e54a877a869b 0x26921adc5cd1279 0x1684535435d8806 0x66443680de86bf) (w 0xdc60d5828281bf 0xdc405d88e50dcd 0xdc62d48a2d1682 0x128c00f800700dd)) (q (w 0x1e268848f12ae 0xdf629084e50945 0xe4e15f8a710579 0xe761c281d105a5) (w 0x22b42e2825f0d99 0xe7e3e280031056 0x9b412f825d0d99 0xe7e1cf872f0176)))) (q (q (q (w 0x17ac04a83f30a59 0x9cc14581270bd2 0x2562e082a304a2 0x49e1c183a30739) (w 0x2d52145c003123d 0x35821cec2a70a5e 0x168c30b43c38bc2 0x38c095886287cf)) (q (w 0xa945a1412b819a 0x16fc20785e6854b 0xe7e1cf875087d3 0xfce1c083d5075d) (w 0x2fa2201c6210029 0x1704152441f8a42 0x116614586dc854b 0x1b6222dc00b0012))) (q (q (w 0x294437344698382 0x38a235c6d90012 0x264223fc0cd0296 0x1b92243ca0f019e) (w 0x15d2245c6dd0006 0x1f8c36544978a42 0x255c00f84a2893f 0x4c0a986e48943)) (q (w 0x12e600581750012 0xb0411281c10395 0xbc01580e9014e 0x2437381750b52) (w 0x10423441c18016 0x1bbc0e0802f0056 0x5d425c82c1044a 0x5d600580090dce)))))) (q (q (q (q (q (w 0xac016827b01e9 0x25b453941c182ea 0x1b64136824f0b22 0x706018802f0382) (w 0x7040a3800b08d5 0x24365817508de 0x1b2c0ba80bb0016 0x1c1a0bac0090016)) (q (w 0x2e3c3828aa70392 0x1b643778031005e 0x5d40b080f504f6 0x1b2c18a802b005a) (w 0x1b0c37380030da2 0x1b9c002800b0012 0x1c420e0c00b0012 0xf641e3846108b6))) (q (q (w 0x1bf437280030da2 0xc4016838f0382 0x2ad44ef41c182ea 0xae42dd85c70e1a) (w 0xf1c47084450c0a 0x2406d8031005a 0xe0449385a30e22 0x19c0e088f707a2)) (q (w 0x36e0ba805f00d2 0x1a403388ad11ed 0x2c00486cb00be 0x36c37e89e1162e) (w 0x58436540db8382 0x1b441ef80bf01ee 0x240e088f701b6 0x17c015800b005a)))) (q (q (q (w 0x36e0ba806900ce 0x2ef207bc411170d 0x36c3848031005a 0xc40178bc282eb) (w 0x1c320e0c0db0e12 0x7261bb83910d72 0x704127896d073d 0x442a81c90b32)) (q (w 0xf841c686fd0dba 0xf8c009831d07b6 0x2437380db0e12 0x28bc38241c98016) (w 0x36c38483e10392 0xc540b241c98dde 0x25f413f80fb038e 0xac01686d10392))) (q (q (w 0x1b0c384806700be 0x2406d86e70002 0x1ac38040fb8016 0xb446086fd0996) (w 0x442a86c30062 0xc47b86ef0082 0x2c00486e701f6 0x1c2402f806900ce)) (q (w 0x132c37e406b81b6 0x241ee83d30026 0x23dc06d87090016 0x17c03480670006) (w 0x1bbc07d804100d6 0x1ae00580090dce 0xc361897d0da1 0x1b7406d87090002))))) (q (q (q (q (w 0x1b0a07dc00b0012 0x2406d8001002e 0xa0406341658016 0x59436880db0e12) (w 0x1ac36c80c78dce 0x592035c00b0012 0x2c00486e711a2 0x2c004848a838f)) (q (w 0xc5625b85a68393 0xbfa1ecc8c7073d 0x130c1cf42ff896e 0x11a6264839e88b7) (w 0xe7a235c4c5073d 0x13341cf448b898e 0x130625b85668973 0xe7a261c59d073d))) (q (q (w 0x16841cf44c58b4a 0x13262b2839e898f 0xe7a0d1c1a3073d 0x23541cf41a5834a) (w 0x1336512839e8997 0xe7a272ca19073d 0x273c1cf44fd969a 0x143e5ed839e8a1b)) (q (w 0xe7a28bc9d9073d 0x19fc1cf451b8cd6 0x14b625b88788a4f 0xe7a2a2c8bf073d) (w 0x3ac1cf40f181e2 0x151e489839e81d7 0x2c822b2ca93073d 0x12dc5604567896e)))) (q (q (q (w 0xd7e1af839e8ae7 0xe7a184c309073d 0x12dc5d14295852a 0x7060e0839e896f) (w 0x1baa1cfc0db0e11 0x70461d85b304fe 0x1b541cf862510aa 0x1b9c00086c302ea)) (q (w 0x1aec005800901b6 0x5d600580090d82 0x1b0c42a86251351 0x59400080fb0dd6) (w 0x240ba81ab0dce 0x3ee1cf80db0016 0xf741f181c90dd5 0xe7c005800901f6))) (q (q (w 0x1b9c000816a81f7 0xe7c06d800b0012 0x724375839f04fe 0x1eb20b2c0090016) (w 0xdd4293886905c6 0xf6c1e483cb0656 0x1ac018802f005a 0x36c00088550d86)) (q (w 0x1bcc00186eb073e 0x2437380fb0026 0x9fc07c402f8016 0x1ae1cf802b005a) (w 0x4c20a80a70731 0x2c00486f301f6 0x3d40a388f281f3 0xddc07c806b0b5a)))))))) (q (q (q (q (q (q (q (w 0x1bcc20a802f0daa 0xc36186eb0c42 0x59435d86e70002 0x17c015802d11ee) (w 0xe7c06d806900ce 0x2436080fb0026 0x2c5c456402f8016 0x2c00482a30d96)) (q (w 0x1bac1f0892280bf 0xb40a381530d96 0x3ec009839f0056 0xb0c015c00b0012) (w 0x1b04017823d00be 0x2afa02fc00b0012 0xe7c018802d07a6 0xc602f86e6805b))) (q (q (w 0x1baa02fc00b0012 0x17c3798403038e 0x1b5407d8013073e 0x2c004802f005a) (w 0x2e4c2a78b90805b 0xac3618855111e 0x1b041cf80db0002 0x4c1b3802d005e)) (q (w 0x1b9c005800901f6 0x1bca009c00b0012 0x2c00480130062 0x4e00580090d76) (w 0x6ac0058009018d 0x5041e540098026 0x4e11985768017 0xc36e849f0ec1)))) (q (q (q (w 0xd32015c0090dce 0xb623683df11ea 0xc9c18d8325097d 0x102c4e1402f8012) (w 0x1b743b0802f0063 0xc24f80090006 0x17e1e9800a805f 0x1b7419382b30055)) (q (w 0x2401786f30006 0xc9c01684588057 0x17fc00a831b064a 0xb6004802b0dd6) (w 0x1b2c18c8ccb0ec1 0xbe004838f064e 0x122a033c4df19dd 0x12dc26340698346))) (q (q (w 0x1c6004807080d7 0x1c92063c009026d 0x2410b40db8012 0x3e600488ce81eb) (w 0xffa07dc0090635 0x2416941378012 0x59600483268283 0xb3a0bac0090649)) (q (w 0x243bf41a38012 0x5be004816e8383 0x33120e3c009180d 0x243b041c98012) (w 0x2de00480b6842f 0x28fa0b8c00902e1 0x240ad42c38012 0xa56004829482b7))))) (q (q (q (q (w 0x1662004c009024d 0x42a093c381098a 0xb3e00681dd05d2 0x12e2169c0bf07e5) (w 0x32429a42e3831e 0xc6e64f8a170342 0x122a0f9c1f30955 0x153c0c783258976)) (q (w 0x20d4199827705e6 0x17142c44327819e 0xc413874d115a 0xcae67b87c10e56) (w 0x1caa199cb130ff5 0xe7e413800310e2 0xc2c2a782f30971 0x4a455789d70af6))) (q (q (w 0x25b4139818f098e 0x9441608a2904e2 0x1fec27a86ff101e 0x5464880d90eda) (w 0xe7c4e540158656 0x1e9c5ac80150f4e 0xcac1074015802a 0x2af4074439f802a)) (q (w 0x209c1cf80a70182 0x5439580030082 0x1f04195876d0ff6 0x1cac13f8cf4802b) (w 0x30e421288270006 0x7a41ad8c770bee 0x205c422888f108e 0x5442187c10002)))) (q (q (q (w 0xe7c6a8878a873f 0x14b428743c98ff6 0x209c3fd83c90eda 0x210c3e08001102e) (w 0xe7c3c58525002a 0x6ac00b43c9907e 0x1e2c199883e8797 0x211c1e5876d073e)) (q (w 0x21541e4889b0e56 0x210c3e08001102e 0x8445134333802a 0x2114199827f108e) (w 0x5442187c10002 0x209c443874c8423 0x205c108872b0006 0x211400a80011086))) (q (q (w 0x5e417c40158f82 0x11a427e86090966 0x8462cd845b099a 0xbe654f835f12c5) (w 0xcce26188b5059d 0x1f021afc27d0a19 0xaf400a85e11272 0x1db43e0878b0462)) (q (w 0xe7c13d8d00873f 0x153c25c439f90e2 0xb9c15d836e8793 0xa9c4a842bb865e) (w 0x542f0802086df 0x861cf872b0f82 0x211c4888c2b107d 0x1e2c00a82a70042)))))) (q (q (q (q (q (w 0x31c08f40218f82 0x9140384097812e 0x1f7404a4245848e 0x563e08015101e) (w 0x1d341748c891395 0x1cac01080150f4e 0x5641387c10006 0x1fea010c3d516fd)) (q (w 0x1cac3e08abd12fe 0xcac3b680bf0182 0x564f380a7002a 0x12f20fcc1f90b5d) (w 0x15ea195c35106aa 0xe7e1aa834f047a 0xeec195c5850655 0x286050859887e7))) (q (q (w 0x20841ffc0010f71 0x116640c86250807 0x116400a84151539 0x13d4020830a88b3) (w 0x127e2778a5a8917 0x16e42e686011041 0x223225bc35306aa 0x189400a44bd868e)) (q (w 0x13d63138014897f 0x521eec3dd0029 0x188c00a43d787ae 0xf8e1f180148a4f) (w 0x52216c42d0029 0x120400a43df87be 0x10d621a80148903 0x520b1c1630029)))) (q (q (q (w 0x10bc00a416182c2 0x10c62188014885f 0x52219c4330029 0x118400a442b8856) (w 0x117e22f801488c3 0x52231c4630029 0xf4400a44838906 0x1086210801487a3)) (q (w 0x52211c4230029 0x57400a445d88ba 0x1226244801482bb 0x119a00ac4850029) (w 0x11b4317446788da 0x14b6236862c890b 0x10fa1f5c46d07d5 0x11b4220443f88da))) (q (q (w 0x110e23684428883 0xfb20b3c46d02cd 0x10b443943ed88da 0x14d6213890c88db) (w 0x73a2bcc2a71631 0x17040f541cf82ee 0x16262058a9c83d7 0xffa2cec42d0bf1)) (q (w 0x1fcc2578513093e 0xc3c18880590196 0x1686189805700b6 0x13141c087b50391) (w 0xeec16d86fb100e 0xd4c1a8834f060e 0xc3c02d805900ae 0xffc27483130622))))) (q (q (q (q (w 0x171c3cf85a10fe6 0x16861368aef0b02 0xd5412d806d0f3d 0x169425b85a08b4b) (w 0x1686289849e896f 0xd441a784e91939 0x16862d085f68b4b 0x127c28985890bf5)) (q (w 0x20842e687f30a4e 0x17343f985a1096e 0x1c8a24fc4b71042 0xd44496842d1492) (w 0xd441a78ca08b13 0x168451380ca8b43 0x143c3b28589100e 0x16402b835b0c42))) (q (q (w 0xc4c188830f00b6 0x15e25b88210fe6 0x1663dc80030e45 0x15e02b849f1031) (w 0x13741a9832b052d 0xfca02dc0571016 0x1fca065c35306a2 0x171c577405b80b6)) (q (w 0x19cc47d88210f3e 0x15c26d876504fa 0x202c065805b1032 0x13843f9405b80ae) (w 0x1d943dc839f00ae 0x1c8c23787448197 0x32e3dc80cb16c2 0x185411185730bed)))) (q (q (q (w 0x168c29384610c32 0x16c14e88210b9a 0x311202bc0570196 0xd3c24b405b89ea) (w 0x32e02b881d06aa 0x13bc3b2850f1031 0x23a214ec7f309e6 0x136c40c876507ba)) (q (w 0x204a14ec29d09ae 0x15d2065c29d0196 0xa741aa834f110a 0x26cc18340cb8196) (w 0xa761aa8351069e 0x1fca187c0cf0781 0x12fc201431189d2 0x125c40943139032))) (q (q (w 0xd3c3f984ef053a 0x15c40e831306aa 0xe0417c40cb8196 0x1fcc3ec8306853b) (w 0xbe61a8834f05aa 0xdd41c083bb1015 0x102c3a280c10766 0xd4c1a8834f08ee)) (q (w 0xbe425940cb8196 0x32c16a8b2885f3 0x32e17c88130622 0x1fcc1a8834f0615) (w 0xbe63f9804109e6 0x1c8c17c88b90ec9 0x206446280cb1032 0x231440c42f98196))))))) (q (q (q (q (q (q (w 0xd4418743118196 0xc44405872306a6 0xffc42a42f985f2 0x32e065881905f2) (w 0x32c403827f00b1 0x16c4612885480b3 0x15c40e835306aa 0x116440e405980b2)) (q (w 0x16a4065880700ae 0x32c517405780b2 0x32c2d2880680b3 0x16440980571032) (w 0xc3bd40578fe6 0x75c03840598e2e 0xbe669c81be8197 0x1ccc2578c0110fd))) (q (q (w 0xe3c149873505f2 0x2d437582e90e32 0x1c62187c0bb0006 0x2d437582e910fe) (w 0xc3c28980bb0006 0x1cb454687308623 0x173469c849506b6 0xc3c28983110e66)) (q (w 0xc14986eb0e6a 0x16405a80a7071e 0x319c3db430f8176 0x173424a87c30623) (w 0x6842548b028627 0x22ac195ca350a5a 0x1b46848c9f0426 0x123418987cb0b8e)))) (q (q (q (w 0x29c69c820b04a2 0x6ac174879702d2 0x2d437386310f8e 0x2ec187871b00b2) (w 0x19d469a86908627 0x84c58186b50d66 0x327c455806d1a12 0x9444fe8419091a)) (q (w 0xc443e3434f80ae 0x2cc448343118c62 0x1f2c01a8a9f0f7e 0x1f0c50280f7069e) (w 0xc4c3e485c10622 0x9740b487b3014e 0x1b9c0d582e90f2e 0xc3c38d8059016a))) (q (q (w 0x121c0f540358176 0x267c1cd849d0b16 0x1f0c02b825106ee 0x1e5c3d980a7095e) (w 0x16405a86e705d2 0x144c05d830f0e36 0x3de18787bf006a 0x123464f832b1a11)) (q (w 0x17ec3e585b915d2 0x1f2469c820b05f2 0xedc25787c30a42 0x18c401a851301ee) (w 0x5a438d80a70356 0x2d437382e90f2e 0xd618780bb00b2 0x23e566808f0195))))) (q (q (q (q (w 0xf0c28c84fb1346 0x82c2fd85cf0ba2 0x1b9c17480bb1a72 0x92a065c75d016a) (w 0x77c10a82070096 0x23c09040f78c6e 0x7ae008899b1346 0x7aa10aca0709f5)) (q (w 0x85456680f7021e 0xbba0f5c2e904ba 0x264c25a81eb063a 0x1f2429087c3096a) (w 0x144c05a86e70196 0x23c10340cb871e 0x1662047c1170412 0xe6a0f5c405080e))) (q (q (w 0xddc05387c31602 0x1c40eb8cae842b 0x45e08b815d02c6 0x21d43e388690985) (w 0x63c13c415d8f2e 0x7ac09081fd02f6 0x26e4211811702ba 0x85449784af0f92)) (q (w 0x1c6c053838f06ee 0xba43cb825d0176 0x75e3ae80b50dce 0x48400a804b06e5) (w 0x5743e381eb07ae 0xc7417480bb10ea 0x1b9c12e845d0846 0x2020fec7bf016a)))) (q (q (q (w 0x7f43ae40818bc2 0xba469c808083fb 0x1f242e08a048103 0xe3c0fe8081042b) (w 0x1b9c17487970176 0x7f60eb80cb016a 0x85617482150f2d 0x1194296859f0b31)) (q (w 0x85410585d10812 0x45c0888119070e 0x9740eb87bf03fa 0x44606580b50dce) (w 0x2d4373825d022d 0x1f244bc87c2822f 0x45c0478a950672 0x23e08880b50dce))) (q (q (w 0x45e1c7868d10e9 0x1f0c112818f1265 0x77c3b3820102f6 0x1d7408d84330e3e) (w 0x2b3408781208233 0x162a08dc1ff021f 0x520ebc251091e 0x694038837308c6)) (q (w 0xf5c100804b03ae 0x5ec2cc8b9d06ea 0x1e5c18f81df0a16 0x69619c87c305d2) (w 0xd7424485ad0029 0x441a5833f0242 0x56174811b034a 0x4427d804f021d)))))) (q (q (q (q (q (w 0x3dc101410f85d2 0x57400a810f03be 0x1e5c2e0825d0232 0x1f2408881170f8e) (w 0x32c047838f0102 0x2ec38d82e90eba 0x32cc05a86e7014e 0x32c04780810f92)) (q (w 0x1b9c05d80a7071e 0x97401a8267016a 0x2ec02c830f0dce 0x440164015816a) (w 0x12ca01ac71f001e 0x173c00780110346 0x2a8a040c97b0ba2 0x15c4da408f8466))) (q (q (w 0x3de02b863e8197 0x192a087c0570d41 0x15c02e411180ae 0x45e02b864c80bb) (w 0x1a4208cc0570c85 0x15c31e411b80ae 0x69602b863282bb 0x106a0ebc057062d)) (q (w 0x15c46e41fd80ae 0x80602b84fe83ff 0x14aa10ac0570595 0x15c558424b80ae) (w 0xbbe02b8bb48597 0x295a121c0570485 0x15c0ac42f980ae 0xc3e02b8cce82b3)))) (q (q (q (w 0x2c22166c0570599 0x15c03d431180ae 0xab602b82ac80f7 0xc8a189c0571411) (w 0x15c01f431780ae 0xc7602b88f8807f 0x214a037c05700dd 0x15c444432380ae)) (q (w 0xce602b84a68657 0x53a19fc05715ed 0x15c56f414f80ae 0x25602b8094869f) (w 0xe4a003c057000d 0x153c22d405780ae 0xd4e31c80f686a3 0xf0401b837f089a))) (q (q (w 0xbd41b38bb1077e 0x8dc00b879486ab 0x31121aec001047a 0xf8c59c437387ba) (w 0xba413186dc8727 0x1e8c3ea809484c7 0x1704685426384c6 0x22bc393439b905e)) (q (w 0x98c3c3439f84b6 0xe7e217839e84c7 0x108c205839b04c5 0x10bc21a882f0866) (w 0x98c1cf87a284c7 0xa1c3f14263885e 0x77c29d8202850f 0xe6e349810e83bf))))) (q (q (q (q (w 0xa0c3ae85a90001 0x2b2c50f800e873f 0xf8c2da43b78102 0x108421880348783) (w 0x177408380968787 0xfce23685f8812f 0xba408f81030db9 0x25c53d86dc87ff)) (q (w 0x100e174825b0fc6 0x1862202c3d705f9 0xfca203c5a308c2 0x239436e441b8a4e) (w 0x108c051826c8847 0x38c06788248847 0x235c0a98409070e 0xad42e6841b0c22))) (q (q (w 0x1f8c69c820b0e4e 0x20bc48480a70176 0xad637487a30546 0x318c090843d0f99) (w 0x11662d48880889b 0xd2c02980870106 0x33241e682670176 0x86c0f38b630076)) (q (w 0x20bc2e9825b053e 0x1e1c15087a3054e 0x1f8c136403b856a 0xa7c01d805383ca) (w 0xa9c41785d304b6 0xad43c382a10f46 0xec04280c68077 0x96c153882f0ba6)))) (q (q (q (w 0xad43c382a10f46 0x14e029829e8077 0x14c5b1845904cd 0x18c07a815b0116) (w 0xa1c0904053853e 0x20bc029811d089a 0xec15a8787054e 0x106c6048a6e80a7)) (q (w 0x100c3c382a7105e 0x17643938423022a 0x96c2ec8053115e 0x18603180610572) (w 0x318a031c3690f0d 0x177401d8053018e 0xd6201dc10718b6 0x14e29085e70afe))) (q (q (w 0x186a041c44513a9 0x176430c829900d6 0x174407f874880d7 0x21e43e87bc810b) (w 0x1ef2045c5c112c1 0x2143e640c791fa 0x31c41785430a76 0x17dc42e85fc810b)) (q (w 0x21a042c085018f 0x1e8c042882f0b82 0x11841e240859192 0x1f5404a87bc810f) (w 0x116a07ac8c90f46 0x144c06340ff85fa 0x21607a882f010a 0x1ef404288610f0d))))))))) (q (q (q (q (q (q (q (q (w 0x6418282ba818f 0x6e4255857d00f2 0x138c29281850466 0xb9c32b824a80f3) (w 0xd941b680190afe 0x6e444984ab06ce 0x149403c81b10afa 0x3d6119818509c6)) (q (w 0x158c17386950d89 0x12ac1b383650032 0x15dc0dc8b2b165e 0x138c29280790afa) (w 0x3d44b28233030a 0x1e1c08ac6f701eb 0x8541de415b810a 0x128c0c080cf065e))) (q (q (w 0x255c25085510e4e 0x131c41288e7091e 0x186c30b8407088a 0x2143c385250dee) (w 0x1d220d8c54f09c6 0x18606d82bd00c2 0x30242be85770362 0x2143c385250f7a)) (q (w 0x17640ad876909c6 0x4f41f3846682b7 0x1ac14d854f18b6 0x8dc03085770e92) (w 0x176412d80850f0e 0x1e1c292815b0f7a 0xfca030c4e3010a 0xb0441781530ba6)))) (q (q (q (w 0x1ef4604891f171a 0x31c3d180611062 0x18641480850f0e 0x1fda035c8e70e4d) (w 0x2ce41f180c7990a 0x442a80850f0e 0x4f64148061105a 0x1e1c0c289970fed)) (q (w 0xf2c3b48829010a 0x1c9c03080011062 0x19a030c7bd027a 0xa9c0c64067830a) (w 0x1865178060810b 0x80209ec0810b31 0x113c2248aa50a46 0x6361eb83c482b7))) (q (q (w 0x6c62908ba706f9 0x2dea0dcc8550781 0x14845f241e787be 0xc3e5420189c6) (w 0x1d5a10acd110e6a 0x22740a7421b910e 0x94439a87ef0546 0x53c10d885a829f)) (q (w 0x31643ab421b9062 0x92e3d882151062 0x85468887cb0436 0x20c445e8c328437) (w 0x24ac3ab4287842a 0x20c410d852d07a2 0x216c143827d042a 0x31644f087b08437))))) (q (q (q (q (w 0x20f468887350eae 0x86e10a88310436 0x854688814f0495 0x33f20a7c7cb0436) (w 0x97c00542158852 0xeac116421b8b2e 0x14fc2fd89f11956 0xe14361422d8102)) (q (w 0x2de1ee85c5016e 0x54c125cd1b0e69 0x215413f83c0850f 0x10bc05b42b5850e) (w 0xa1c15a821d0eae 0x27c42fc40b78b52 0x18d2143c88f187e 0x212413880c90326))) (q (q (w 0x97c45940c996b6 0x24b452987348327 0xaee68d821c856b 0xad60fb85a9056a) (w 0x205c15a814f0eed 0xa2c3a442b590b6 0xf7c1d743058e7a 0x164c1b08713017e)) (q (w 0x9042be85130bf6 0xcbe39e838f08da 0x23cc2058a6d0bf9 0x16a419781550a5a) (w 0x427785ff060a 0xc1639e824106d6 0x144c29084af0e9d 0x90418287550afa)))) (q (q (q (w 0x1cf400084ef06d6 0xcbe46f8ae6860b 0xc921a5c07d08ed 0x9c41dd818f05e6) (w 0x181c4a185810a9e 0x1b22192c44b122e 0x2fc38d43599206 0x1c4c2b6871886d3)) (q (w 0x23c438d43bb90a2 0xda61b4826c877b 0xa21a5c34b08f1 0xd2c1bb839713f2) (w 0x1a603481748697 0x1cf21e0c23f0e4d 0xf0438c437186e2 0x1c4c15580b2878b))) (q (q (w 0x6b439e40b38e32 0x1345ac891e8557 0x1d5406c82ab0e7a 0x36405f891e8557) (w 0x9b412f802c87cf 0x1cf415583e711ca 0xb41938712805b 0x3043ed88ac805b)) (q (w 0xc9e57282168557 0x29ea1f3c0c10b8a 0x57c4f54097812e 0x2d9406d82af0562) (w 0x15ca057c5d9015e 0x247c1c843f38446 0x502203c003071e 0x168c0434141870a)))))) (q (q (q (q (q (w 0x11aa043c3d10702 0xfe423344238a12 0x3ec221834c8897 0x16da226c16502ea) (w 0x2f4a22cc3e3097e 0x149c2fc44638236 0x11de0ed879488cf 0x1e5223cc28b0f0d)) (q (w 0x11da243c0010796 0x11da244c7910ce6 0x2d5c3c04477897e 0x76c60544978f0e) (w 0x2154462449d8f22 0x127e38b879103b6 0x256a0edc1db1889 0x76c3c844a7884a))) (q (q (w 0x28bc698839683b7 0x1e1c3c48377082a 0x27bc25644a9893e 0x1e4c25483e2895b) (w 0x1e4438b81db07b6 0xf6e24f849683b7 0x112a0edc48903b5 0x9fc0ed41438286)) (q (w 0x12720edc7170f22 0x28ba1edc1db07b6 0x11dc1ed878d093e 0x31120edc79103b6) (w 0x1e1c3ca83dd097e 0x1e443bd80590002 0x16ba1edc1db01b2 0xf74517444b87ba)))) (q (q (q (w 0x320a23bcc3b0996 0x28e456e44898a6e 0x1094244868119ae 0xf6c1ad8c770bee) (w 0x1d6444787910f2a 0x1643c38887090e 0x1dec00081db01b2 0x2792243c5e1093a)) (q (w 0x97435f44978a42 0x31640bb8adc893b 0x1dec1ae83db090e 0x36402c87870e72) (w 0xf445cd417783b6 0x3fe1e880fe83b7 0x1dea1aec0810bf1 0x121e3be83db812a))) (q (q (w 0xce224fc2551975 0xcde2c2837b066e 0x12a62de85bf021d 0x1c5a25bc25d172d) (w 0xf441ef8789008e 0x13ee1ef87ce89c3 0x164c2e78a130759 0xb8a27fc59d0bfa)) (q (w 0x128c53b886d0a12 0xb541a1858f0a26 0xed45ca83af0bf6 0xf7c4d680bf1442) (w 0xb4c17e8789064a 0x158a171c17709de 0x14ae2518b27091e 0x2ec42b185010fd1))))) (q (q (q (q (w 0xecc5ad804306ea 0x2fc29582d505be 0x45c02e86490d8a 0x15d4340822f01ee) (w 0x1dec432895513ca 0x17ec293851306ce 0x3643be86db0bf2 0x5dc27782d30f12)) (q (w 0x8be17187950b9a 0xb8e28983510ae9 0xd461ef80bf1729 0xc1c17a84c705c5) (w 0xd4419283670f2a 0xb541768beb0bf6 0x13bc16982fd0f12 0x8bc3c6808102ee))) (q (q (w 0x257424484b485c7 0x8bc3c682e3017e 0x105c0eb86c4845f 0x13bc0d8852b164e) (w 0x1f6c0c842e38a42 0x15d410682e305aa 0xc941b389e507d2 0x1e4c05f85210efa)) (q (w 0xb4c3c484ef045e 0x2fc3c684fb02ee 0xb8e05f87ce8323 0x1de21a8c0bf18bd) (w 0x131c0de81c107b6 0xb541d0830705ea 0xc941b3879506a2 0x2fc0c882e307be)))) (q (q (q (w 0x1e24277822f0f26 0x6460bb877d05a6 0xbfc14e80a30939 0x11942d184090a9a) (w 0x5dc0c885a907d6 0x6f20e0c5d70706 0x28c0de42e384ba 0x117c20482e30d7e)) (q (w 0x131a051c5d70706 0x242c0e080a309c2 0xdfc01b83528147 0x4ac1df80e5128e) (w 0xbd45e8819d033e 0x168c26e8789019e 0x5dc3be86db098e 0x166404e849c81cb))) (q (q (w 0x175c05180a701ca 0xe0c16a81910e2e 0xf3c17f8564813b 0x22ac06284450f12) (w 0x16ec1288a171a12 0x1662051c1910e2e 0x12dc051877905a2 0x28e1c1809d0f2a)) (q (w 0x12dc051813d0f25 0x28d426240a38706 0x9442e388ab0f12 0x3e2062c1910e2e) (w 0x117435280e5813e 0xe0c18a894107a2 0xbf40348cda81f3 0x144c4a780f9098a))))))) (q (q (q (q (q (q (w 0x3143bc85fb0212 0x1e540c881770b52 0x28c2c68591013a 0x28e243879280d3) (w 0x1de439c80830a69 0x1a43ca87930146 0x1662034c963013a 0x1a4259408384c2)) (q (w 0x30466681be80d3 0x12ec32a409d8e72 0x4d40b3830700e6 0x252c0928123155a) (w 0x3041d982d519ca 0x13a43be86db0e72 0x1b41098d09091a 0xe0416183d1193e))) (q (q (w 0x5dc3c689e10f12 0x1e54051c1910e2e 0x27843c48381013a 0x2760c8871700d2) (w 0x274062c19b0ef1 0x255406580e2813b 0x25406240f982a6 0x2743c9877b0efa)) (q (w 0x18e417780e68213 0x32d413882fb04a6 0x43c10985610d32 0xc9455284490c06) (w 0x8bc3c040e789d2 0xb040a987170247 0xe3c39c841b0876 0x10d4233412b8b9a)))) (q (q (q (w 0xe6404980d4826b 0x2edc23a84730696 0x15f464b857a827b 0x197c09e8167851e) (w 0x21a418780f70d8e 0x5340aa8a2904e6 0x1d6423c8795026a 0xc02c840708de)) (q (w 0x9440bb86db0f0e 0x42456580a2827b 0x4ac21d87950f02 0xaf41608a39027a) (w 0x28e0d48793050a 0xe6400e80930159 0x196432f8bb7072e 0xc03f8b2d01ee))) (q (q (w 0x11bc11e8758815b 0x1ce4051878700b2 0x3de21d81228147 0x274084c31f05e1) (w 0x10ec1c087810766 0x27843c4409d8182 0x27607b8717013a 0x27456580690f01)) (q (w 0x1a639c80a30876 0x1df403480950f25 0x7400c80e880d3 0x113c099401d85ce) (w 0x31204ec0cd025a 0xb72051c78700d2 0x2cb413940c58c76 0x219c0cf886c819b))))) (q (q (q (q (w 0xa6223802881ef 0x1ce2091c14d0581 0x16412d826d0176 0x16603487790146) (w 0x1a61c083d1075d 0x181a04ec14b0139 0x160c5c4827314f2 0x28e26b8557146a)) (q (w 0x11aa095cbb90485 0x1643bd412d831e 0x4ce241812480b3 0x85a09ec5c70ac9) (w 0x3042e2843b04be 0xedc6a3414b915a 0x10ec565895d0766 0x22b412e821682ef))) (q (q (w 0x5dc6378963020a 0x10ec5658a1f0182 0x173c61841778102 0x8cc292857c8323) (w 0x6a611c89528337 0xa220b2c25f02c9 0x10d424a41bd8b8e 0xf4416141bf8102)) (q (w 0xdec1bc832a8383 0x10341cb422f872e 0x5340aa81168473 0x1c4c21d82aa829b) (w 0x79a121c7330e4e 0x1ca20f3c381017e 0x128a129c72707a2 0xa26274848f0a4a)))) (q (q (q (w 0xa3e163839b05d5 0x16ca0e0c3810381 0x14a400942ab87ba 0x3342009c55709b6) (w 0x14ac2bb42c78a26 0x5b60b6818a85bb 0x33c0ce819f06a9 0x67e17a8bb917a2)) (q (w 0xb8e05484190599 0xe5c1d4837d0156 0x2ae16d8377130e 0x162173c54f0a35) (w 0xe0456142eb830a 0x16ba177c59f07a6 0xa3a17ac59f07ae 0x6403a84971236))) (q (q (w 0xbec4a3830b00ee 0xd9c08d81ff0d2e 0x1d620b8aaa8033 0x1de2078c6b07d1) (w 0x14cc28f89750621 0x10fa147c2a70fe2 0x1d2a07dc0fb02ea 0x44c38d430b93c2)) (q (w 0xc2e1858732862b 0xc7e39e85c50641 0x7240ee8137059d 0xd2e12d89cb0bb2) (w 0x1ff200bc0170e29 0x68c4e04351951e 0x17145a089cd0b5a 0x1d521a9c38f0182)))))) (q (q (q (q (q (w 0xd2c0e283530062 0x16a418f800110aa 0xd1c1a482068063 0x11340ee81370886) (w 0x4de4e581e1074e 0x8f427384970e41 0x69c2058890838b 0x71439641a78e66)) (q (w 0x1c520d3c733034e 0x442a81a7112e 0x61404741a78b52 0x7160018060811f) (w 0x167c42a80010f7d 0xc41243498b52 0xc396434b8e52 0xd56018805886a7))) (q (q (w 0xdde00184f30e41 0x7e4030837b98f2 0x63c2348a9b0996 0x1fda1bfc199098e) (w 0x28441bd83a189e6 0x12f42a5437b8b5a 0xe8414a8031095e 0x11a4264862105fa)) (q (w 0x131c0c7846b0c12 0x16d413f83770332 0x31f4234837f06f6 0x2a6c0cc84c7031e) (w 0x43e140319542 0x43db4295909e 0x13c401884f3100a 0xdde26284228063)))) (q (q (q (w 0x8362be820d0ae9 0xd721bdc42d0bf5 0x64412c437f8a5a 0x14b4149825986ba) (w 0xe8600085a90bfe 0xd425182d5094d 0xdec69b85130a76 0x125402c43b7885a)) (q (w 0xa4c29a871287b7 0xdac2288604881f 0x1204207436386c6 0xdac17884a686d7) (w 0xd42ce82930936 0xdec29d842d1a6e 0x2e52178c29300b2 0x10b469b8035021a))) (q (q (w 0x436149837b0a76 0xb6418383b9142d 0xd8c2be824113b6 0x434129872108aa) (w 0x2ba430286030aa6 0xfbc17887190b8e 0x34dc289853b006a 0xe3c367871d06f6)) (q (w 0x42718293085a 0x8fc149410d80b2 0x4344308719047f 0x9061bd8292821b) (w 0x90429f81770e25 0x436149810d0e5a 0x30402781331a25 0x1564389842d0bfa))))) (q (q (q (q (w 0x162099c10d0526 0x174c38c813310c2 0x28d407f4133821a 0x4cc2a185ef09fe) (w 0x2042ac86030a9e 0x10b4086858d0b72 0x5cc03d40ff8526 0x16ec36782a70c0a)) (q (w 0x1cca03dc0ff0e66 0x85a086c0ff035a 0xba4217825b012e 0xa8c38c80b30e26) (w 0x16407f87330526 0x280c03dc10d00f6 0x25e149824d0b76 0x14b41148ca30bf1))) (q (q (w 0x17fc02c87130876 0x1ec00085a90526 0xf12059c0970e66 0xa4c1c780b30542) (w 0x1ccc1d0807a8167 0x13b409240ff812e 0xafc39481470702 0x1c4c21d80c11572)) (q (w 0x2cc11f871901fe 0xa4c03d80970e66 0x2ce0568272812f 0x3fe17089e9106d) (w 0x43665382b113d5 0x4ce21084311925 0x1c520b9c35d0322 0x1494269850f1aa2)))) (q (q (q (w 0xe3c51784f50e5a 0xdcc39341ad8e42 0x13d438d8097035a 0xd6c29d8132835b) (w 0x25c39a84f51196 0x4ce0d680590e36 0x149c39a807b0e35 0x150c17583bc835b)) (q (w 0x17f42ca855904ce 0x6b40b9872d0bf2 0x8fe21a87128453 0x1c82114c07b0452) (w 0x8fc2fe8513131e 0x6b40b9872d0452 0x16742ca836882e7 0x6b403d81730e4e))) (q (q (w 0x1cd409a871280f7 0x1ee0d6807b111e 0x1cd409ac0970e35 0x63c1e441738c42) (w 0x21a114cc9f0c06 0x245402c423f85fe 0x93667d874a8483 0x162129c80908f5)) (q (w 0x108454a41d183a2 0xc82149c8cb0bf2 0xafe39e80bb11ca 0x33e38980cf0e95) (w 0x162175c5c30d45 0x80c02c41d983b2 0x88c26042038a26 0xbc616d83388447)))))))) (q (q (q (q (q (q (q (w 0xc861cc85851125 0xce620a89fb18c1 0x7560f78cc103a9 0x1620f7c24700b1) (w 0x82402c42478a7e 0xd762a180588413 0x1621b1c54100b1 0x81c02c404f809e)) (q (w 0x7760ee8058840f 0x1621b4c1e90a91 0x14ec02c436b8a72 0xe860f4854a86f7) (w 0x16202ac1e900a9 0x81402c404b8096 0xef63e88058840b 0x30321e2c1e90d01))) (q (q (w 0x7a412443c983d2 0xfbe25880588493 0x162207ca0100b1 0xba402c441792e6) (w 0x108e2aa805885d3 0x162221cac700b1 0x10e402c417182e2 0x70e0f481c28873)) (q (w 0x1620e7c1e9039d 0x18dc02c420b8416 0x111e0f48c6e888b 0x162224c51700b1) (w 0x91402c40098012 0x11360f48c08848b 0x162167c2cf00b1 0x8b402c43338666)))) (q (q (q (w 0xa1e1438058845b 0x1620efc1df00b1 0x198402c43ff87fe 0x2be0578058889f) (w 0x162201c40300b1 0x7a40bb44678dd2 0x6fe0df805882ef 0x16209bc13700b1)) (q (w 0x43402c41e9876e 0x1661498058821b 0x27fc1ec83f30c29 0x31dc2fb844107f2) (w 0x135414a429386b6 0xede2ab85a9095e 0xd1e1a183470759 0x1edc5b58c3b0f7d))) (q (q (w 0xd1c38f840105fe 0x21dc3ae83b70a16 0x16a400083150b26 0x15943d6434787ba) (w 0x16a42dc84b305a2 0xd140ee8206876f 0x71c1a685df0686 0x424103c593075a)) (q (w 0x22a42c983ad16f2 0xd1c1db82950a42 0x16a400087bd07ba 0xd0e3ab81098b72) (w 0x10bc06083dd075d 0xd1e10e87bc868b 0x42a1a2c6690689 0xa8c39e410b83ba))))) (q (q (q (q (w 0x42c3d6808b069b 0x7241d181d1052a 0xe0c2cb83450b52 0x24d2045c9bf070a) (w 0x216c0a787770546 0x16a427a8001016e 0x1f2c2dd856483a3 0x13d40e887c90986)) (q (w 0x27440e8875d10d2 0xe1600a873c83a3 0xd34373825d0379 0xe141a383450172) (w 0x1f2c08981d10b52 0x16620dec4f50f92 0xe8e1a183478116 0x40e880150ead))) (q (q (w 0x29a21d6c5a9037a 0x2e41a186c30116 0x21541d68831068a 0x7440de800110b6) (w 0xe8a045c5a909ea 0x216c12d8831068a 0x1eb4000885509ea 0xaea0dec5a90116)) (q (w 0x16a400081bd071e 0x1eb41c289ca837b 0x7460de85a90116 0x99c2d58109068d) (w 0x1f2c3e481d10f7a 0x22c3d6825b037a 0x112c045c5a909ea 0x173c1bd81e28213)))) (q (q (q (w 0x16ba0dec6b10786 0x2ac14a41d18116 0xf5c3df87b708ee 0x16a408487bd03a2) (w 0x9f43ae86e3062a 0x22c3e581bd0f92 0x130c3ef83488213 0x9f418a875d0212)) (q (w 0x41b9821c8213 0x22c2d4827f0212 0x16cc1f1821c8213 0x16a400088550556) (w 0x21a4046875c83a3 0xa541ec88fb0f5a 0x22c08481d10b52 0xf5c05587be811b))) (q (q (w 0x130c15585b300c2 0x1edc3718315142a 0x2343e581bd0f92 0x236045810903a2) (w 0x2da42ab806d0f59 0x16a4046875d07b2 0x22c08481d10f96 0x2361a987c28117)) (q (w 0x42604584bf113d 0x1eb438980151395 0x28bc046852110fe 0x9fc2d4871b0e66) (w 0x1efa0dec38f0212 0x1edc04680ab05ea 0x9fc04584bf145e 0xc08486e3071e)))))) (q (q (q (q (q (w 0x2ae0de80030f92 0x1820dec5d90665 0x17fc25f80ab06e6 0x7244e540ab8116) (w 0x4cc0e280588393 0x9fc055888f0b3a 0x22c25f85ff0212 0x144c29082d680b3)) (q (w 0x2df40b887ac8117 0x2ae2d4800110aa 0xd6c084c37b1a19 0xe3c31088cb101a) (w 0x102c47988028267 0x24b4399805902a6 0x22ac03241718266 0x1d5412880c102e2))) (q (q (w 0x24b405581330e66 0x2e45724065871e 0x194a099c02b0157 0x4ce0998327017e) (w 0xd420b8c25d0379 0x7b416a829d16a2 0x5c43d689e10e96 0x171416487130066)) (q (w 0x17842d4813304ba 0x1baa099c05900ca 0x2443a141bd8056 0x17640b8816f0872) (w 0x31f45a887ad04b6 0x226c0d38033047a 0xd542d4800110aa 0x1942f080590266)))) (q (q (q (w 0xcc47987fc8067 0x226c0d381530816 0xd542d4800110aa 0x1942f080590266) (w 0x12cc1d284ca8067 0x178409983550066 0x1c0c3d6403380ca 0x1c4a032c7ad0616)) (q (w 0x5c048c7430ace 0x10941bd86448267 0x1884465835b18ee 0x3c0de416f8b9a) (w 0x19417f805e801f 0x5c06085d90066 0x215444d81bd0c62 0x9b42d480b90002))) (q (q (w 0x442a859902de 0x16a4099405f8b52 0x16a400087f480cb 0x164c16781408267) (w 0x4cc456806482e3 0xcc44d805f0702 0x17e2d4800110aa 0x262032c0650065)) (q (w 0xe045ec83d305fe 0x17c1aa803300ca 0x16a4000885502de 0xcc1e587128067) (w 0xce16485a9115a 0x97412f892d0379 0xad414340338066 0xcc2d480010bc2))))) (q (q (q (q (w 0x5c4453883c80bf 0x1cd42cb83830702 0xcc2d48001125a 0x1cd444e805880cb) (w 0x17c42d82a3125a 0x4ce2d480010066 0x1b0c16785db040d 0x1eb462c81e1026e)) (q (w 0x402f80590266 0x2c2a02fc0330b52 0xff42cc41338002 0x194099805f038e) (w 0x16a400088550066 0x17c2e2875680bf 0x17e01985a90002 0x1ddc40280b718a1))) (q (q (w 0x20f44968735029e 0x4019805f07a6 0xf4c16140338b52 0x1f2c55c87bf0702) (w 0xcc02c85a90f5a 0x17c62c873c80bf 0xf9c39e405f8066 0xdec40840658066)) (q (w 0x17c01986211196 0x9b40198302816f 0x2dc1aa8c448067 0x17fc0328033074e) (w 0x415d803380be 0x3504389405f8b52 0x5cc1ad85f706f6 0xc4668733080e)))) (q (q (q (w 0x2cf44e2406580be 0x308402c80650b52 0x20545a889c480cb 0x16a4000803300c2) (w 0x28ba032cc2100ca 0xc3a440b78066 0x23940de41338e26 0x308401981331682)) (q (w 0x23604688288267 0x9fc05b88e506b1 0x1f8a032c0650266 0xcc06188df002a) (w 0x2de53080d900ca 0x30e03280bb0ea9 0x164061834d166d 0x2dc18a805f0c42))) (q (q (w 0x2ec3a480650176 0x1c4a02fc03300ca 0x4de3938133802a 0x2dc032803300be) (w 0xe1202fc5a919ce 0x1da205bc0650006 0x16405b87bd14a6 0x4dc019805f04fa)) (q (w 0x194019805f04fe 0x23ec0a485ea80bf 0xc389827f182e 0x18402c84150b52) (w 0x19400a803300be 0x2de019805f00c2 0x184001813300c9 0x1102099c03300be))))))) (q (q (q (w 0x237c63b835b02ea 0x2c413f803300b2 0x30c13f8d0500ca 0x19400a80b70266) (w 0x4019805f00c2 0xe1403240158b52 0x54019805f00c2 0x294423a857c802b)) (q (w 0x1d542fd8513047a 0x13ac17840338816 0x3e008800e80b3 0x17e39080030fed) (w 0x1963998003105d 0x9b205bc5790029 0x1cf2061c595134e 0x14a42f641339ab6))) (q (w 0x105400a8137854e 0x19cc3a487550293 0x1c4c14081b91186 0x43ab88550796) (w 0xb7c5a90e7a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(1,5704785945),(2,8523522113),(3,164714612257015585693514729156932398088198),(4,1031441426817392684),(5,74356907868128918665101458),(7,1053962173263577153),(8,128657491853475),(9,572025879065370665),(10,2039852),(11,9408596165900206874664),(12,11419163622717615435166034382800526871012034461702),(14,97926090784102505085403161),(16,1026938926835900564),(17,92367097438215),(18,7),(19,9335178522160624599084),(20,144296673199033324092681575876366193262598),(21,89070240276505),(22,10470023255),(23,959355791340617852),(24,7046766631),(25,619017172324916065961146589225),(26,1139539363216588927),(29,42041277739344264703221985108732420157),(31,22065331362853739311546377),(33,9740061028098951421956),(34,9740205143287027277828),(35,56630687899673),(36,136900540416152),(37,86321394720812),(38,837755300987019325),(39,112710479093804),(40,4685941425715100000301),(41,563005484932866084),(42,112160656171053),(43,1783461190593355782),(44,170161290082639321332046295835908593729540),(45,1139547609418940512),(46,1823983139865886726),(47,116558433681473),(48,17181605972),(49,7822261746704629530668),(50,1135023664531472449),(51,4464575992129030299689),(52,990910129816895584),(53,116559574630424),(54,8523726907),(55,3800326544249042632708),(56,11678236816),(58,68727664812109),(59,69827377766491),(60,4464566982182271557673),(61,139098422247448),(63,53332488495121),(64,16980599013),(65,1126035160867233955),(66,4612231009511999381545),(67,1148536116775272544),(68,1148555358363074738),(69,8389500992),(70,125358553890916),(71,454903697559068697),(72,963856092365643817),(74,68723906453563),(75,83571407069208),(76,74356907868128918665101461),(78,69825498177561),(79,10403119255),(80,1126035160866939027),(81,972895725535830119),(82,4464566976134219407380),(85,1745043),(86,29319845709406025585713158),(87,9408681737044121247788),(89,29319845709406025854337030),(91,9187041551991454375961),(97,16980598910),(98,5354855748288275911270897297850384),(99,7821874404147165929517),(100,14499438102052780163076),(101,19948973277232295430979588),(102,53332488372255),(103,117658214400023),(105,71032435525046599641432210),(106,10256777031044749778962),(107,86871620378770),(109,140200551866512),(110,8389140525),(111,544992185599729705),(112,138546988621889),(114,8191327264458147061912),(115,11602029756485432190695307541321939796803278995462),(117,1121505170209136742),(120,609122116151856519825827897412),(122,4464566975582584512518),(123,6980165679),(124,17946687553875461353596814398207459332),(125,9298154425226368270433),(127,563005484933226573),(132,9335119975915224465452),(133,619035912999743148661295693868),(134,631405943737798524025370206252),(135,1783483732595408962),(136,1751925545827958790),(137,16711360576),(138,7821964478338736431145),(139,1765436344710070278),(140,1841997538375368710),(141,1769972933713297474),(145,53330676416543),(147,1126018118638256230),(149,1159770792012583116164430163819903608632320006),(150,135255902961703),(151,88860733674070117867438120),(153,139103926198336),(154,10201587736),(155,68725651284013),(156,1139545959749345458),(158,135248453877819),(160,14295916706),(161,1004424227301351521),(162,2190757757738542530249385280995334),(164,1121465033202245697),(165,16980287645),(166,14462684238689358585862),(167,17047036030),(168,136350717378624),(171,486445941139021859),(172,29015916919841163460083718),(173,172881056776401581562375951217659796914182),(174,1806001730732261442),(176,88521223381088),(177,88521223315552),(178,15772049570),(179,906222888290446673861677547566),(181,140754199969918),(182,10773096721072167100420),(183,16711491740),(186,14698168466),(187,1139536614101590061),(190,7449493551),(193,4612154448317998538793),(198,75264709069012260095574112),(200,140754468823269),(201,137455464013971),(202,1157564200911634496),(205,468429891952812073),(207,257522661590274377484104572934),(208,10847144907794660253730),(209,13221773458),(210,1751958535203815490),(212,486445940870586385),(214,1157564202656464920),(215,10847144907794593128457),(216,563005484933128260),(217,563005484463366180),(222,89070643593281),(223,1139536610342993964),(224,968391026396627003),(225,1026913078312542245),(228,9224480039473648124066),(229,136350717378708),(230,14905536726140376105006),(231,1135032462905704493),(234,737850046256866534952769200162),(235,1824016129241743426),(236,102816082649132),(237,990910129817288800),(238,102815814148140),(239,1139539910153494572),(240,14295720083),(243,1026938926835900512),(244,42041906503953354355309067469549469740),(245,135254628515995),(247,97318121644076),(249,31435797858561560926330916),(250,11342676121),(251,1157564209166270528),(252,1153058410315030727),(253,9335174023512827011136),(254,32040076413534074370097218),(255,262470491963644309505084358662),(256,4612231009513341747220),(257,96768432644140),(258,995408229403279404),(260,129754184384556),(261,1153060607593046060),(262,59380607877167),(263,92369178493049),(264,636378258401195884041339207782),(266,9372085528807869751422),(267,990909026882715794),(268,11476992167),(269,9076770979995400429720),(270,1144030863786180673),(271,9224480042772183007402),(273,131407344558183),(275,8744783628765450772628),(276,9076689866818495234107),(278,9372085526058553557036),(279,2150163224646783453100124716187652),(282,8412688192240398573716),(284,436899197338927172),(285,16644251768),(287,1148536116774494304),(288,16980418604),(289,882789098170515480),(290,97318121750572),(291,139104127590444),(292,11879645229),(293,139654687866904),(294,117658213998663),(297,105785658232683075817701406),(299,549494685379813411),(300,9445872502353391976472),(305,8154167998503314792472),(316,47832715542553),(324,4464575992129567359021),(325,116556756066369),(326,12483289155),(327,37782510914149717935235078),(329,42540468506039466038594816676696653921),(331,463922444504809545),(338,8389091373),(342,4686026990258655608852),(345,139103926198485),(346,1157564758922084476),(347,235228555994759613458237407236),(351,1253440),(354,68726658211932),(355,140754468429933),(357,15053020599040051159106),(358,30529029805961730265759748),(359,9224353924389826486316),(360,1130529414847176891),(361,120960709206169),(366,906210193905181371857572855854),(369,20771236202649517957442891528949252100),(371,140201021005926),(372,102815277228076),(373,1040491),(375,9187446939738518880408),(379,179226167279687),(380,141574580437442747645184675799298725691396),(381,179227241136199),(382,1753287),(383,1630311),(384,139105067049024),(386,85770430390289),(388,633900867165427166398670848102),(391,15089873537195483340806),(392,2150175605558333572413412910407686),(393,14610114065644726198278),(394,16710631448),(395,14462540113055049785350),(396,128657693253756),(397,2068969205491009173372146391498756),(398,17946687566265440769844575521225424936),(399,1744960),(400,267426484283608800524065120276),(401,314474552452529779288702418989),(402,8523620439),(405,262470491963644302907209203716),(407,14295695516),(410,468429892825489444),(411,20771297054827670959625499527681720324),(412,37782769240641387679481892),(413,8744783632613942902932),(414,9224425999028509573298),(415,37480611550193828399513666),(420,16712130646),(421,963886878691082305),(422,85770296074299),(423,1783485382601162818),(427,1139541012482883628),(430,139104127393836),(431,136903694557286),(432,4362280977),(433,130307497500716),(436,1067481769849749549),(437,130307900350508),(439,572025879401078829),(440,8120696873),(441,1153058408099725408),(443,1067482318732836966),(445,139104127639596),(446,563005485335781444),(447,9372085536504988532833),(450,81919321047084),(453,137455464046739),(454,981902380739747986),(456,139105066270805),(457,1153058410314539104),(458,3837377677628765667349),(461,1463728159052103746),(462,4612154448318535573549),(463,833258300241862696),(464,1135037413930401837),(468,68725584339012),(477,101166411628568),(478,65894279507321682668453932),(480,102814538432536),(481,1139539363417284704),(482,3288703017),(483,999917878962077846),(484,117653515935789),(486,139104060407995),(488,119311441764448),(491,136903762042976),(492,140754199969894),(493,1139548160047939628),(494,136903762026592),(495,119311307055200),(498,8523227183),(500,68726725288027),(501,1117012018962038881),(502,1117012018827821153),(503,125908377247788),(507,468400752277372933),(511,544757697253809842131221250092),(513,8117522258368079233068),(514,136903761911904),(515,139105065934913),(519,1126004372997955628),(523,628940037776854930082711453740),(525,1148557009978392660),(526,67074169061402),(527,563005484933226516),(528,139103053766752),(529,139103590449196),(533,121510330736736),(534,139103053717600),(535,121510330343520),(536,139103053652064),(537,121509793472608),(538,139103053258848),(539,9261296970277639069883),(543,9298154428528259072097),(544,8154442781860312612961),(545,1058448728715903020),(546,1058443780108345388),(547,8117486213078185050157),(548,842266049990410284),(550,116553870090285),(551,842259451980972076),(552,2576128491667288936085706539925510),(553,138549807513624),(555,12913153249393756520478),(556,1148554806526419040),(557,135255903748198),(558,122610245099616),(559,140202699612256),(560,140202699579488),(561,311992929976338370547667189790),(563,102814873976876),(564,135253219131494),(565,135255903486054),(566,139103052759124),(575,53328394526740),(577,141301808111712),(578,141304157634657),(581,4464472393944773500953),(582,3959676953),(588,9335178522157537624112),(591,2550308883),(592,36573991008493446672171013),(596,1783494180170465346),(598,1031432075196973148),(604,1108016363505762406),(607,141304358969440),(609,16712130662),(610,16577650790),(611,17114783846),(612,140203773485158),(613,140754200232038),(614,140203504746598),(617,486445391383535689),(626,1148547663123529830),(634,141304224751712),(638,1121505170142019686),(642,1384601),(646,136903694680166),(647,140754199847014),(652,139105066909760),(659,141304359002208),(662,141304291852385),(674,1144051209919316070),(675,891782552053538841),(687,495453140393926701),(692,139654017663150),(700,4612122903328390979609),(718,1153060609606721632),(761,141304224587997),(782,50583374045252),(792,16711491747),(802,9224480051020600803506),(804,3252489),(807,136347495235608),(809,959355791273533464),(810,3763523139640452431888),(813,6198668994458052558888),(823,3252517),(825,140204713124024),(826,3252519),(836,486445941138989091),(844,3252551),(846,10469974121),(850,1139532766214004890),(852,16912646268),(856,1153060607592235052),(864,92369849565224),(869,10872914066),(878,116559105376340),(883,10872832064),(889,138549337931900),(892,7859015606219693621292),(897,68723839295529),(911,128657491853376),(952,1108014715043799218),(962,6493974569610130817105),(973,102265454215226),(982,12483231802),(998,1053962173800874068),(999,120960776315028),(1001,136900540301351),(1003,1026913082406707240),(1005,990909029164671124),(1009,89070979162196),(1012,549497985189953586),(1016,563009333559468092),(1018,140754199847038),(1023,1134975283939319909),(1051,563017030409297997),(1066,16712130686),(1071,4362567725),(1072,4362559533),(1075,57181517660207),(1076,6912696361),(1078,811046),(1079,116558500888616),(1087,68726725025851),(1091,1153060607123234942),(1094,129757741818061),(1095,140754468954238),(1098,486445391383207977),(1099,140754200477865),(1102,53330676514841),(1105,11342651456),(1106,14295572633),(1109,5838880793),(1110,14295646365),(1116,136903627808937),(1120,9076770979996407218326),(1122,136905708183705),(1129,125908645748947),(1132,572013784035156041),(1135,1507491),(1137,1139545961427255474),(1138,1335444),(1139,116559575195732),(1142,101715094208552),(1144,101715093749800),(1145,53332488560672),(1149,1532088),(1151,1026939476591968404),(1157,990912329042010260),(1159,68725651243067),(1166,887266306096152584),(1167,116556755902488),(1170,544757697216952380030431273008),(1174,16711852185),(1183,4685909891719736336409),(1184,572016533216960585),(1186,1053962173263708200),(1189,4464612024227000295492),(1190,4362215433),(1194,486445940870750225),(1195,544994935452770340),(1198,1139531116543770772),(1199,8449599696438547857613),(1200,68727664844860),(1201,1053968221517553861),(1202,56631627194409),(1204,116012168552597),(1205,409607),(1206,6912622633),(1207,2056340),(1208,3837377657284981891077),(1210,68725987041340),(1216,35738087718957),(1218,454914145604149268),(1223,486444290798067748),(1228,468427692459982856),(1230,139648245415994),(1235,139105066459262),(1237,544996034964398150),(1238,572013784303591497),(1246,972894630655230105),(1247,1728660),(1250,9933094970),(1252,139104999932013),(1253,1532052),(1256,16711491732),(1258,8523849822),(1259,29017208250474767954673670),(1264,5838954521),(1265,69827377725500),(1266,486445940870815792),(1268,67626139820100),(1273,756671264898981928),(1275,1148555909394112725),(1278,69827377856604),(1282,563017030879158357),(1285,15301812329),(1288,136903493476536),(1291,483350),(1295,1139548160047816861),(1296,1130524467246309524),(1300,3959808041),(1301,3726571092053426774024),(1303,1876180),(1305,35738087694377),(1306,8523825255),(1307,837755296960454701),(1309,486445939729899565),(1310,140754468700286),(1312,3837341646082565283910),(1314,68726255484988),(1315,139650325790778),(1317,4464598510128509558820),(1318,128657491853468),(1320,4362412064),(1321,53330676359193),(1324,9445872493555486244908),(1327,4362567721),(1332,137455463973027),(1335,53330676416537),(1342,4464566979983315640356),(1349,139102986076269),(1352,454910296507916324),(1355,51133398310982),(1356,6174711875),(1357,7046955049),(1361,328789163828871193),(1362,2576128492272046993798200480104454),(1363,463926292795433001),(1364,9187505487634192973976),(1369,454916893577682985),(1370,139100973129882),(1371,8523669563),(1372,69825498636347),(1373,35187123757065),(1381,139103993372892),(1383,572016533216559145),(1387,58830852235300),(1396,8523309103),(1400,69827175915551),(1402,69822948040727),(1414,468430989316923400),(1417,3726571101399275610137),(1418,92368909320232),(1419,1466426),(1423,47152018080079915230937104),(1427,486447590608248900),(1429,499956736397221924),(1437,563017030409396309),(1438,563003285440045115),(1443,3984965149814021595204),(1444,3984951634066867298345),(1447,563006585048506409),(1448,68726255263803),(1451,563005485268770889),(1452,14295720089),(1453,1769950940862922756),(1463,53330676514847),(1477,1153058408234418329),(1479,1876053),(1480,495449290224181289),(1488,1067461420562292834),(1490,4362461216),(1494,3984965149814423920645),(1495,69825901404230),(1501,436884902009708561),(1506,6912548886),(1512,463918595274227737),(1515,68726657876013),(1520,486445941139071012),(1523,68726658211900),(1524,563009333223923732),(1526,105015307264163),(1530,16040943845),(1532,12550627475),(1534,12013854784),(1535,69827377799260),(1548,8523849831),(1550,69827176489007),(1552,1212480),(1565,463918595274252313),(1566,9371702663457995939865),(1569,1144003376062832766),(1572,59380608049219),(1573,74357350594493037107789976),(1577,1531925),(1579,563005485268705340),(1581,986392784549593245),(1582,14295441466),(1583,120960574849172),(1586,3984965149813551734804),(1587,4464598510128509558804),(1593,1157562001888378944),(1594,140754468946125),(1602,454916893577846829),(1609,1053962173263577112),(1615,483366),(1618,139105066909852),(1620,1507481),(1622,140204578537635),(1624,12349317273),(1627,8523620443),(1631,68723839180841),(1633,15302287460),(1635,3984965149813551734820),(1640,140754468831419),(1649,3837377681477190885412),(1650,15302434957),(1661,85768819892295),(1667,139647909871674),(1668,8523595835),(1670,1139539363417522260),(1678,116554742792273),(1680,1144031413609152570),(1681,139104731414715),(1683,2023572),(1684,9932636218),(1693,172881056776391677436787119654297764478982),(1694,1053962173263659080),(1702,828732156934807616),(1704,454910296507916329),(1708,140754468700347)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4a0b8c32f0e91 0xb440504173897e 0xe0417788c10016 0x1cf2005c59f07a6) (w 0x16a4050c7570002 0xe0410d8598834f 0x173404882ff07a6 0x6e62cd816f0e6e)) (q (w 0x1cdc04882ff0015 0x1c0c3a7873b02de 0x1d240dc8755169e 0x1cdc00a873d0006) (w 0x2e0d3871302de 0x188439e80b70ea9 0x1c4c0b78737097e 0x5e41844091834e))) (q (q (w 0x133423484b313ee 0x28bc2cd81f909fa 0x2c0d3816f0122 0x24615381828017) (w 0x1d0c05bc08f0029 0x1cdc005874f0e26 0x1cf2005c27f02de 0x1cdc27380150122)) (q (w 0x105409b417982de 0x231439e8749026f 0x1d5a0d3c0150b36 0x1cdc11981a7159e) (w 0x69e00a852902de 0x5bc39b8233159d 0x1d0a0dcc0150a52 0x15e439e41c593ca)))) (q (q (q (w 0x1cdc00a81a70e26 0x12fc05041a782de 0x5aa0d3c5a9034e 0x5ae00581a70372) (w 0x69e25f84050a89 0x1d220dcca110a89 0x1d5c2dd81b9140a 0xf640d380150a52)) (q (w 0x1d3c0b5800b0a1a 0x14a43f841b982f2 0x1cf4153850d034e 0x5e43a7816b07b2) (w 0x8420d3c0150016 0x6e40d387491422 0x5e43a7816b07b2 0x19ca0b5c00b02de))) (q (q (w 0x2840b587550016 0x1cfc04a400b8b52 0x4c609884628143 0xc389827b0775) (w 0x37c06a416b8e7a 0xb044a68129008a 0x191c12a8bc50006 0x6dc4b68b5b0cba)) (q (w 0x8f40cc84df07ee 0x1cf439b873f0da6 0x1c4c0fa800b0ea6 0x2b2022c73d0006) (w 0xb0409489d70066 0x1b4c289823d0afa 0x7d439b84070bc2 0x1d5a019c0030e26))))) (q (q (q (q (w 0x102c0568527000a 0x28a401985f70bf6 0x9cc0fa87370062 0x1cec369825104e2) (w 0x1cf40018713080e 0xce2e487e88063 0xc4142816b0e6d 0x31d41fd8a4c81ab)) (q (w 0x37e2e98d590322 0x3bc06d87850af9 0x2ad44e488fb01da 0x1540f583fb04da) (w 0x96c69185d3149a 0x14f444683cc80ab 0x110456540ed8062 0x149c07680550652))) (q (q (w 0x924001871301be 0x348c27882330e7a 0x2c3a98031071e 0x11426380d50356) (w 0x348c1a0896880ab 0x73206fc9cb0846 0x37c01340ed80ba 0xc42e984c700aa)) (q (w 0x1cf2013c74f008a 0x9c002c757000a 0x162938004804f 0x1cf45c882e70a59) (w 0xb6c1b3830705e6 0x9c27580450e86 0x1406a800b0ea6 0x102c5a48742800b)))) (q (q (q (w 0xc40028d59058e 0x1d2a002c02701aa 0x13143ab8027805a 0x38439e4031898e) (w 0x1d5406e873c80ab 0x2843aa40d5800a 0x42a050c73d000a 0x2c436581dd043e)) (q (w 0x1cec2ec825b1396 0x1cf400187130142 0x3540228757098e 0x1d4a002c00500aa) (w 0xc42022c00b0d3a 0x140b8405598ae 0x2e401586528143 0x864235402b817e))) (q (q (w 0x343426484e50163 0x1d5c26385cd0bf6 0xd343aa81ab000a 0x35639e873b14be) (w 0x11440ac86550915 0x15ac3a1830502b6 0x171c301860515e2 0x13c439f86d301aa)) (q (w 0x2c3a982c10e76 0x148c289873d047a 0x28a439d40d58a2a 0x1d240e286f881bf) (w 0x2c3a984f1000a 0x1cec52f834d047a 0x25c406440e18e7a 0x2bc4239811702b2)))))) (q (q (q (q (q (w 0x1f407085c70c0a 0xb0406f80d50afa 0x1d4c278873f0da6 0x1cec39e823d0016) (w 0xeac47286ca80fb 0x204055842307b6 0x1d3a064c0050e92 0xd343aa80c900fa)) (q (w 0x1f639e873b14be 0x1f44e580bf0505 0x28400287490356 0x1124015407d8016) (w 0x11b403440c99396 0xc1c16a8c5e81ab 0x2e9447986550816 0x35606a836702a6))) (q (q (w 0x17344d3852d0381 0x238c18c85990416 0x1d0c06a82650056 0x1d541b0874b0702) (w 0x1cec04a89e1091a 0x11438980310192 0x1cfc03e873704f6 0x2c05080050e92)) (q (w 0x28dc42f40318e7a 0x13141c08139008b 0x1f612e80050e92 0x1420d802d0ead) (w 0x38a016c5d30e96 0x29c0168153019e 0x1d2405f871300fa 0xc4430873b000a)))) (q (q (q (w 0x97413687550e7a 0xb639e803101ba 0xb412d802b04d9 0x1cf401888610e76) (w 0x3e2016c0050e92 0x3562018c153174a 0x1f60028cd10212 0x28604080050835)) (q (w 0x2843ab85570931 0x20423684d7046e 0xb4002800b0ea6 0xa5c3a140a18e7a) (w 0xcc452040d58e96 0xefa06fca9703fa 0x16fc29980d50262 0x37c2f585ed0b02))) (q (q (w 0x1d2c3a18cfb09ba 0x1d4c5eb80050e7e 0x1d243ab823f0016 0xfc44ea40d5800a) (w 0x1cfc06a89e30646 0x1d54153802d000a 0x32a050c73d0142 0x137401b803d01ee)) (q (w 0x54c07480e30e86 0x2fc015871302d2 0x143a4873f014e 0x1d4c39e80a1005a) (w 0x96c02240a18016 0x116050873d04da 0x1d2447280ab0d95 0x32b404440a1800a))))) (q (q (q (q (w 0x33c004825d07de 0x143a480bf0056 0x4ec0c782b904ee 0x103c14f817b17da) (w 0x21fc39d85dd03ba 0x28439e802b04ba 0xd8c1b58a4d0a26 0x91c3aa80050e92)) (q (w 0x932004c045095e 0x14b40f48baf07a2 0xb424784d10eae 0x2c3a980090e9e) (w 0x174c20d80050e92 0x1cf2022c00500fa 0x25439d407d913a 0x1d2439e873f16b2))) (q (q (w 0x32e3898089800a 0x28d43ab407d80fa 0xb408585b90bb2 0x1d2401580b904b6) (w 0x1cf403e804d000a 0x9141018006819f 0x103c14f813b129a 0xa0c0d580cf0bba)) (q (w 0x1d3c016873f0da6 0xcbc06c825b0012 0x1d4c0a980a701d2 0xac0ee81690016) (w 0x1f402680050e92 0x13412d826d0e7a 0x136065873d00fa 0x1f60ef81bb0889)))) (q (q (q (w 0x1cfc28984a10061 0x1d3c016848f09a2 0xac0b480a70012 0x28405f87130e7a) (w 0x2c3a980050e92 0x15744a68b1e8063 0x3074196806d196e 0x1cec2dc8ca5134e)) (q (w 0xacc01883cd0bf6 0x3a4141847f00fa 0xac132871302a6 0xcbc05080a7017e) (w 0x1d24016804d0eaa 0xc6005873d000a 0x1be40228ab70e75 0xb400287490bc2))) (q (q (w 0x76c01340458062 0xc42dd85e70816 0x123c26884a305aa 0x1d54004874f005a) (w 0x1d240058753008a 0x1cc0034027800a 0x103c14180db0356 0x5a401387570bb2)) (q (w 0x2244e587130056 0x1cfc369887f0e76 0x1d54004874f005a 0x2c3a9873d008a) (w 0x14840028749065e 0x1143aa80090e9e 0x24292874e800f 0x9ec4de4027800e))))))) (q (q (q (q (q (q (w 0x1cdc023871307be 0xa2416a8027112a 0x1d2c0058753000e 0x143a482ff010e) (w 0x1d0c004874f005a 0x146428742800b 0x1c004874f0e7a 0xb42688050800b)) (q (w 0x1d5c003800b0ea6 0x1cf4004874f000a 0x20ec4f087ae800b 0xd9401440078e66) (w 0x15f41ca883d06da 0x63c0cb832106ee 0x10d44188a7d036a 0x1c3c4b28005110e))) (q (q (w 0x17e420584f70fde 0x8cc0c284e70a26 0x17dc1bd814f0eee 0x260c8884f111e) (w 0x15e442d82b5110d 0x1ddc3e5821d000a 0x36442c8015029e 0x9e1ee805a8017)) (q (w 0x874013809110b5 0x139c00a800b01b2 0x1f2c42c814f0eee 0xbf461e8544804f) (w 0x3042178069107a 0x1f2c10e8005029e 0x3640058027109e 0x2e42c824b10b2)))) (q (q (q (w 0x9e3f780951a41 0x10841678c431395 0x14b4004402984b6 0x2c2d48435042a) (w 0xe5c0c383368013 0x6c2016c4150672 0x213c42d880505b6 0x2ec0b084168063)) (q (w 0xb4018840b000a 0x201400182db0e6a 0x1c3c04a87b10122 0x213c275885b0f96) (w 0x1fbc005814f0eee 0xae46f802a805b 0x9c018c26d0506 0x1ec412d802d1062))) (q (q (w 0x1f2c2d487ef012a 0x9e005814f10b6 0x9c418814b0009 0x14b42898144805b) (w 0x1400485f90bf6 0x1c3c11e8a510252 0xe4406c84eb0b52 0x9441398a29004e)) (q (w 0x2c4278777005a 0xb1a022c7b1029e 0x3192026c9e50a5a 0xa42fd405b98a6) (w 0x3544026805b0a26 0xb41c88045047a 0x201442784eb0b52 0x53c3bb800b004e))))) (q (q (q (q (w 0xa60608004804f 0xc418802d8396 0x53c2d480270e6a 0x12013c7cb0016) (w 0xc418822d02ee 0x11639a80270f96 0x13651981bf0009 0x267202dc0bb0009)) (q (w 0x1f2c3bb8027009a 0x12022c045029e 0x9c2d4837f0012 0x1f3a004c0450016) (w 0x9e05f83df085a 0x1f2c1418703148d 0x216c0a787770b52 0x341a005c00b0012))) (q (q (w 0x2442d87ef012a 0x1f2c002800b0176 0x2e21780048013 0xd22022c0bd0009) (w 0x16a400087b711b2 0x16a40008112809b 0x58400240698012 0x14641ab85f680e7)) (q (w 0x1f635884310842 0x1dca043c1d70cf9 0x5cc38a40898292 0x4001800910aa) (w 0x116403440a18ee6 0x2f653481a280d3 0x5c00440c18762 0x24000875c8197)))) (q (q (q (w 0x5c3ae40cf8b52 0x5e49685a9019e 0x16a41cf80cb0eb9 0x188465882928197) (w 0x215400480a1080e 0xc38a85a90002 0x33e00b87690eba 0x28406780890ee9)) (q (w 0x5c3b485a90eba 0x5c13f80ca802f 0x22647286c0802f 0x1d72050c8ad0009) (w 0x2d5c3b140cf86e2 0x3563ba876f0ed2 0x1efa067c0cf0f8d 0x17c3db40df8696))) (q (q (w 0x1d74001876881c3 0x124428e84a481c7 0x3be27589f281d3 0x1f2207cc4d30ec5) (w 0x10d4217810980ca 0x4a6215895e8217 0x39622e80e50811 0x4c62c785c70451)) (q (w 0x1209cc4270009 0x864288413b8852 0xaf411581fe828b 0x49609280048293) (w 0x1e8a0a5c4610011 0x42c492414f87fe 0x184002823d0a5a 0x6ac06c85ff0b52)))))) (q (q (q (q (q (w 0x15c33a812e8217 0x1bdc0858a3515d2 0x15e00082850b8e 0x297c030886f0359) (w 0x17fc296882f00ae 0x15e00085a900c2 0x4be2ff852d037d 0x115c0d083f504ad)) (q (w 0x46402e86bd0cee 0x327c3028ae906c2 0x14b451a848d13c2 0x1bdc085812f1052) (w 0x1842e3882f0bfe 0xa8400282850b52 0x15e48f800100ae 0x1f8c0818435088d))) (q (q (w 0x342e98467143e 0x16a42ff852d000a 0x15c3d180610002 0x79436e400d905e) (w 0xf0c210843501a6 0xec52f40d384b6 0x2b2c29e87cd000a 0x14b400680d3079a)) (q (w 0x16a42ff806104b6 0x20bc00080570f46 0x8f4537891e801b 0x9b4227800481a7) (w 0x34c03c810384b6 0x1e8c000800d1052 0x17cc030400d80ae 0x15c08187a281a7)))) (q (q (q (w 0x401d82bc8217 0xee02b87a3105e 0x9c44368bad16b5 0x4bc0ab81a0825f) (w 0x156c18b83130cea 0x1494160857700a2 0x43ea86f709c6 0x239c04b810b089a)) (q (w 0x12006c00d0ed2 0x96c085844d0076 0x2b2c1e6853d006a 0x1e8c006882901a6) (w 0x182006c82f00ae 0x42d485ff0c52 0x1b72006c00d0bc2 0x113c1748163021a))) (q (q (w 0x2406d82af000a 0x10cc2014035801a 0xa640028c5b077a 0x2412d85d9006a) (w 0x17840308485001a 0x2d443d140358b52 0x68201ac829006a 0xbdc25189ab0926)) (q (w 0x15bc1b28367003a 0x1a6c35e867704a6 0x44408c805d0d1e 0x2e9424682c104e2) (w 0x255452989e104a2 0x149c0a987a30dee 0x138c006800900c2 0x11f42b882c08077))))) (q (q (q (q (w 0x54c2e685fb0816 0x3400480610a4e 0x40c417803b0a26 0x20b201ac829006a) (w 0xd601a803b802a 0x2bc031405180d6 0x1b1468e816680af 0xb040aa8a2900ba)) (q (w 0x18429388690246 0x3400486f70f46 0x2402b8769047a 0x53a02bc727001a) (w 0x12140b0826316a2 0x15c41780610176 0xec2d48051000a 0xd641480350e4e))) (q (q (w 0xee01a81151051 0x1a3c362801d05b9 0x1465d2811100ba 0xd9c1b683650246) (w 0x18429381531476 0x138c00680090dee 0xd44148525046e 0xee01d876900d6)) (q (w 0xd401d80dd105d 0x25d42de80548077 0x31c25f40558bd2 0xd401d882d00c2) (w 0x28bc00680091052 0x15ec27c857c801b 0x2ca01ac4750596 0xd4056403b84a2)))) (q (q (q (w 0x2cac3014035861e 0x25d40a440578b8e 0x149c004405d98ae 0x18e22f800880c3) (w 0x1765f38b6f00b9 0x1ae2c888f104d5 0x1dd43af80950eb5 0x2ce00687bc815f)) (q (w 0x8ea05dc28b0019 0x9f406540c7802a 0x34e13082ce8197 0x8e206dc5910435) (w 0x139c0cd40dd86f2 0x13602688548207 0x3fa085c4ef1331 0x123c25040ff8832))) (q (q (w 0x4460ea81d2821b 0x8ba018c0150061 0x13c406241159532 0x4662c282f8818b) (w 0x22097c5d90011 0x175400441498b46 0x5562eb8008829f 0x220abc4c70011)) (q (w 0x119400441598c42 0x586158800882b7 0x220b3c2af0011 0x12fc00441698992) (w 0x5be30b800882d7 0x220b8c6190011 0x17fc2b440098c2a 0x5de2ff852c82e7)))))))) (q (q (q (q (q (q (q (w 0x12082c1050009 0x41c00241018202 0x5e621e8004820f 0x12027c04f0009) (w 0x10ec00240b5816a 0x57e0af800482f7 0x12025c04b0009 0x58c0024197886a)) (q (w 0x47e08f800482c7 0x12090c1210009 0x312418e4005823a 0x8845fa8172823b) (w 0x5ce261846908b6 0x63642a814b0319 0x666004822302e1 0x1eda0cdc0b50dcd))) (q (q (w 0x70c0d0c525131e 0x69e00a8b8f0f86 0x30840d386310335 0x6b65fc8442834f) (w 0x1fd20d8cbf90dcd 0x29a427e41b583ee 0x1efc17e8c3b11a6 0x2cc0fd83d30f6e)) (q (w 0x1d740618855034e 0xc520dbc315036a 0x70c3ae83c51546 0x1edc0db8015036a) (w 0x2de05b8314836b 0x1d720dbc50f0eba 0xf4c625408f811e 0x2aa44d687be8373)))) (q (q (q (w 0x69c05981b705fe 0x1edc3e18113036a 0xf4c1af808e836f 0x1f0c00a81a70166) (w 0x1f0a047c3150f6e 0x353205bc7b7016e 0x23c3df80b70196 0x6dc27a8113036a)) (q (w 0x1340dc87be811f 0x1edc04782ff11b2 0x69c05981b709ea 0x1e5a026c113036a) (w 0x11a4691818f04f2 0xbf446c84c311a6 0xf4c1ee87b70f7e 0x2cc18a804d03f6))) (q (q (w 0x1d72026c1b5034e 0x1c6c61d8bd10fa6 0xf4c3df87b707c2 0x1f22047c1a70166) (w 0x9aa045c04d0116 0x1b9c05c80cb17fa 0x2a6c3ae80eb08d2 0x2cc1f083d305fa)) (q (w 0x2de04784c3034e 0x1edc1b3808b0ae9 0x116c2a780b707ba 0xf4c17e808f0986) (w 0x10da045c1a70166 0x1dc4093871f07fa 0x2cc1c0808b04b6 0x4f43cb408f834e))))) (q (q (q (q (w 0xbf41c08129011e 0x1f0c2658c7302e6 0x22c0d380b31456 0x2aec3db8015078a) (w 0x27943db408f862a 0xf1402687c90a52 0x23e54d808f002a 0x136c00a83c51619)) (q (w 0xc5404787b70082 0x215400984c28083 0x5402687c90082 0x1edc0c78bd08027) (w 0xc54045835f0092 0x2cc08988b90f7e 0x4e009875d034e 0x7740698107053d))) (q (q (w 0x11400583b48083 0x13609c890a8093 0x482031c0630331 0x24c139408b8096) (w 0x128c00d8587059a 0x80407f83a90956 0x1f1c29084e90dc6 0x23e3e182db0026)) (q (w 0x171c14882b70c09 0x2e6271855e816f 0x2d1a065c00f0e3d 0x272c3ce40eb85b6) (w 0x36001800c8227 0x48600087ff1099 0x272a093c029137d 0xac13741298052)))) (q (q (q (w 0xb7c01b810a8057 0x160c051806f07a2 0x44d68a351076 0xb6469d40378fd6) (w 0x12340e0865501ce 0x1c2e38d0913c2 0xbac01b80c90f5e 0x1fac385823706c2)) (q (w 0x9ec39983e51006 0x492003c02b0002 0x49c1d9803799ca 0x1a037c00b0052) (w 0x1e05d884d0242 0x9ec399815300dd 0x1c160802b028e 0x8441d40078176))) (q (q (w 0x8605d80bf064a 0xae01081e70175 0xee41d8803f1239 0x327c098845501a2) (w 0x272c3d78d09142e 0xac41d82fd154e 0x2ec05f802107be 0x1c3ba884d0fd6)) (q (w 0xa410740218242 0x2ec00380210057 0x2c3e740078002 0x1c40140218052) (w 0xb4c19287a4800f 0x28e0f881f2807f 0xb54051817714b1 0x24fc3d283810766)))))) (q (q (q (q (q (w 0x25c44e81530582 0x16a43d484e9007e 0x2ec014817b0002 0x33941138208807f) (w 0xa841128c5f137e 0xa40bd889d0582 0xcea051c1530176 0x5dc2fc40c98052)) (q (w 0x16a4064859301a3 0x32605d817b0002 0x9a41d980f3006d 0x17ec2ca85931442) (w 0xfc05181350192 0xfe05d802902f6 0xebc67284830249 0x25bc2ce89bf0766))) (q (q (w 0x4d2064c02902f6 0x2ae405187f905a6 0x5ec064803f0f3a 0x2ec01489cb0176) (w 0xdc0244007800e 0xfe0ec8298806f 0x5a40a781450971 0x9740de404982ae)) (q (w 0x5c2051c0d904be 0x40414d40c98296 0x406051826c81cf 0x23602d80290119) (w 0xfe0978167007d 0x39e097816101cd 0x236661808d04d9 0xfa090c0bf0469)))) (q (q (q (w 0xf7c47f403f84b6 0x65c2fc4127817e 0x10613080408263 0x2c1ef8045006d) (w 0x8140ee80fa806f 0x140838bf9087e 0x1a2022c04b024a 0x139c0c1406984fe)) (q (w 0x1f1c3b9813d854e 0x1a604680c700d2 0x2cc0a2c08f0f6d 0x1be039806f02c3) (w 0xfe01f80e700e1 0x12c58b81b30f3a 0x14c205812510fe 0x63c13a40538a42))) (q (q (w 0x55c049854f08d6 0x134c02c85770b0e 0x3fc011837d1892 0x8f427582db0402) (w 0x21fc08940598a42 0x16c029818700b2 0x102029c08d0a42 0x1cc0294059825e)) (q (w 0x62a029c06900de 0x6c24981a50cda 0xdf4100801b964e 0x13a43af87d7131e) (w 0x1c604682db0752 0x319c255801b0945 0x1c200dc2db09d2 0x1a4046876301fe))))) (q (q (q (q (w 0xf7c010405380a6 0x14e02980b300e3 0x1d8c049c2db0739 0x1a402980ef197e) (w 0x2ca029c08d00de 0xde0398053006e 0x4c2029c0130f8d 0x452034c0c300c2)) (q (w 0x16c354406f8a46 0x1cc201bc03700d2 0x14c073c003002a 0xa400a81ca81df) (w 0x282077c0ef0166 0xdc07741138146 0x16a41c281ca81df 0x45401680b2822b))) (q (q (w 0x45601b80ef0b52 0x102c27580eb0e41 0xe3c03d81090a42 0x26c0de40eb8006) (w 0x4bc020808b024a 0xfc025816301d6 0x148443f871904b6 0xe3c001807b0212)) (q (w 0x22c01580b28117 0x23401b80ef022a 0x22e03d87328057 0x26e0298cbf0055) (w 0x215c075c16b06e5 0x14c034809b00ca 0x2a8c3db4065806e 0xac38d8185078a)))) (q (q (q (w 0x1f2204dc037011a 0x1842ce406980d2 0x2c4c40180ef8186 0x21404580030166) (w 0xdc046802b00ca 0x284071402b8136 0xac3ae87150146 0x5c3b9402b806e)) (q (w 0x24412d8030806f 0x5540a7800e80cb 0x21604a8718801f 0xdec4a240918e3a) (w 0x2fc4e580ae812b 0x66c4e5409b8bc2 0x106400d40af8082 0xb6c2748b470752))) (q (q (w 0xfe12d803e822b 0x1c6c3df824f1155 0xa41ef83d104da 0x1f20a7c1610042) (w 0x1f60a787c900c2 0xb34078818f093d 0x134c251841900d6 0x2d1c02d8c670752)) (q (w 0xb6c525818904f6 0x6ac02986e309d2 0x1f43db808d0a5e 0x1ae05980690056) (w 0x1aa078c27b0055 0xb8a035c0f1024e 0x319c5a384a30312 0x13a429783a91496))))))) (q (q (q (q (q (q (w 0x14c371806905b6 0x1ac38d80b30f6e 0x73a034c08d00fa 0x1f403480291396) (w 0x1a40058a3d00d7 0x1a4030806a80d3 0x148408a805e80c3 0xc045871d0356)) (q (w 0x18428280b301ce 0xaa034c08d0056 0x13a4049406b8a0a 0x143c269805e80fb) (w 0x22c297873102d6 0x1f402f40938006 0x1a4035808b0126 0x2cc001802b011a))) (q (q (w 0xf7c090402b80c2 0xf045a8871880d3 0x1ccc046802b071e 0xaa035c06100d6) (w 0x3bc030806b0226 0x31c398402b8056 0x5240644061802a 0x31d4284836880d7)) (q (w 0x2eec02e407d8bee 0x24e00980ce80bb 0x54559813d1005 0x53452840c7802e) (w 0x46c32480c50426 0xfa403f85770952 0x8c54c82c5140a 0x2d5c290806101fe)))) (q (q (q (w 0x8f42738415027a 0x4945fc80fa818b 0xfc020804b000a 0x16097810900b6) (w 0x944514803504e5 0x8f452880050f5e 0x1605987eb0e16 0x3a44aa8b2b01d9)) (q (w 0x149405c818500ce 0x1c2c42b8123000a 0x2cc273823d018a 0xac06a8093018e) (w 0x51c5284005811a 0x1060af803e806b 0xd600280350125 0xa3c59e80410eb5))) (q (q (w 0x1dd436b875f0166 0xd438a875d0056 0x14bc02a4005800a 0xa8c62e4035854e) (w 0x1b7c3cc805c8083 0x4940798ca88097 0x26fc3e783b319ca 0x243c0254055817e)) (q (w 0xac02080550816 0x24c0028b59011a 0x1c7401a80608083 0x19404840358d9e) (w 0x14020803509d6 0xd6049802b011a 0x327c0ab81690259 0xc645ac87af10d2))))) (q (q (q (q (w 0x1401a873300aa 0x106153865a806b 0x23402a840b1489 0x26c38a40418082) (w 0x1404980350eea 0x761cd801c800b 0xc01ac1130165 0x1600280930097)) (q (w 0x3d202ec2bf0e35 0xe2c0ba40658342 0xd741bd89e51a7a 0x8f427580c30a26) (w 0x1ba033c05b11ca 0x42c4a5803902fe 0xb6c6718b491722 0x2c4288403989d6))) (q (q (w 0x349c033406f82d2 0x594136406780b6 0x4ec0bc80391a7a 0x239403385fb0816) (w 0xac01180c300b6 0x184002805d011a 0xe605a81bc8047 0x8c14188df0396)) (q (w 0x72a011c01500ba 0x540bd802900aa 0x1401180b300cf 0x245c581428047) (w 0x200442a827f02de 0x1f402f80c30bf2 0x2002004c0c30056 0x2acc004807d82b2)))) (q (q (q (w 0xac0028023011a 0x3214400400980ba 0x5ec2fc8159011a 0x174061802b0012) (w 0x3b2004c0050046 0x25ac091817d15ae 0x255c2af823117c2 0x13ac2928955030a)) (q (w 0x17401580090123 0xc2004c08d0046 0xc05980a301b2 0x17e2011c00900a6) (w 0x2cc061817b00fa 0x8f40c28aa30006 0x14046802300a6 0x3640a840238012))) (q (q (w 0x4ec1ab405d8b52 0x8a03ec5f90bee 0x2ca049c00900ba 0x24c00180a30062) (w 0x192001c00901b2 0xc0c280910dc6 0xe015808d0046 0xda004c35d0129)) (q (w 0xe2c36040238006 0x144c00480f902ae 0x2602d88e50186 0x1ba01bc1471749) (w 0xec3ad406582ae 0x219c044825f035a 0x5e44a28065091e 0x242fd840b0276)))))) (q (q (q (q (q (w 0x1c5436b80c300b6 0x23427180b3000a 0x8c001875d0056 0x2c52002c00500ce) (w 0x1d7411b805b1302 0x160018715000a 0x5c07180d90059 0x582001c003000a)) (q (w 0x722002c7c9063e 0xdc08b400984b6 0xfc06681ef008a 0x1fc38c85830236) (w 0x2cf450283e9058a 0x105420f80a701fe 0x1b3c38e85210166 0xf0404240178a0a))) (q (q (w 0x5c011c38f0e3a 0xac001808d0a0a 0x12c0018453000a 0xb845a34005800a) (w 0xc451871a802f 0x1a641a7820c805b 0xc1c01e82fb0caa 0xb6c1b380dd0216)) (q (w 0x14c3d987b709c6 0x148c01e81fe806f 0x134c06e810b0a2a 0x123c43387b705b6) (w 0x12343d986e3006e 0x138c06180af0f2e 0x1e5c12888ab00a6 0x1401680c3015e)))) (q (q (q (w 0x4aa01bc08d0056 0xbcc246857d041a 0xd9c06c809f079e 0x1a9408387b70f2e) (w 0x17ec289835702b6 0x1b8c06181ab02f6 0x2201dc38102ae 0x138c01d40098892)) (q (w 0x234002800300a6 0xac01680370166 0x244f087968077 0xec3df81570186) (w 0xdc05980050006 0xa44ae4009805a 0x144c1ab84a305aa 0x138c061817b0bf6))) (q (q (w 0x123c00280370166 0x2604680530012 0x17e41bd813b0195 0xb60ac8c750bee) (w 0xde02c80391395 0x3745a384130035 0x187417d401b85b6 0xd3c2fd86990816)) (q (w 0x374183801b0a26 0x1c8427182db06ce 0x2cc03085050e3a 0xc0d5802b011a) (w 0x68a01dc0050186 0x284121825f04ba 0xc01d838f0a0a 0xa01dc0050bc2))))) (q (q (q (q (w 0x30c016403d8a0a 0x19b401981a4805b 0x6c086818b0232 0x104c2fd851312ae) (w 0x674056840b081a 0x1c641288c9f04e6 0x30c0d580b3006e 0x133c07b86cf0e3a)) (q (w 0x90a00dc02d0e62 0xe3c0bd85fb1742 0x123c267803d0036 0xc015808d0076) (w 0x1400480c30bc2 0xeca002c0090096 0x264ae87db067a 0x6e0d588ed1951))) (q (q (w 0x193c4e886310071 0x14c00d804b0356 0xd9c02f40038006 0x14200dc5251476) (w 0xd9439086ed02a6 0x48c64289550afa 0x6c1c782370a4a 0xc002802b1416)) (q (w 0xcaa00dc03d011a 0x2d1c59380a90826 0x1edc16d80a501ba 0x1b8c0d081810312) (w 0x23427185250f66 0x1c6c00180050056 0x2ca001c01b007a 0xe00d8003063e)))) (q (q (q (w 0x5a002c3f90331 0x1eda00bc4130a62 0xc1c780bb09a6 0x4029401b811a) (w 0x3422015c0030003 0x2a4021402d954a 0x43c195830d0c92 0xb6c63381810312)) (q (w 0x6a46638cb7002e 0x14942ba85530206 0xac5058367011a 0x1c3db40178006) (w 0xb43cb40338006 0x13141838d2305b2 0x2741e486550702 0x1ecc00b80b3064a))) (q (q (w 0x8342be81a90dc6 0x282c1b385750aa6 0x23429280331282 0x4d400387c90056) (w 0xc00388a30006 0x1e5c574831a802f 0x624053826d04b6 0x331c00d8c670302)) (q (w 0x228c04586e30f66 0x1c3ae80170a4a 0xac0468a0b0066 0x7043df401b8006) (w 0xa4694402d93c2 0x6c059802d006f 0x1d7400b88a30116 0x1e200bc003000e))))))))) (q (q (q (q (q (q (w 0x5c0c28a911566 0x5e015808d0066 0x234292836f0f6d 0x23a00dc003002e) (w 0x5c00180b30176 0xdbc15280368057 0x234292801b0056 0x14a00bc003002e)) (q (w 0xb43cb401b8176 0x1edc02387be8057 0x11240f086e6805b 0xce00b80030056) (w 0xb2010c3d10041 0xb600181350226 0x8401681130065 0x860348003026a))) (q (q (w 0x1c543ae80a30061 0x860388021002e 0x25a016c1b1023d 0x176c06940318226) (w 0x23ec01540118022 0x6ac09a85a90506 0x2c02a80030042 0x8401880028043)) (q (w 0xc000800b00aa 0xc5ff808c8017 0x141c00f816c8043 0x124456b8b270aa6) (w 0x1a14343866f02ba 0x23462480170006 0x19d40d7830c803f 0xb8419a83310f6e)))) (q (q (q (w 0xfc422b833f0d6a 0x123455b8ae905d6 0x1ecc64f8d0913c2 0x234271800b0176) (w 0x174c057402b8006 0x2d1c0538a8a8063 0xac3db82db130a 0x1f240cb80310f2e)) (q (w 0x234271800b0176 0xc00b8505026a 0x2c05d875d028a 0x2bd405b402b8006) (w 0x2ec02e4031942e 0xc09a800b0356 0x66c01640338056 0x17ec0278518805b))) (q (q (w 0x1b9a01bc05b024a 0x239408f8357020a 0x1f240cb805b006e 0xc00580bb002e) (w 0x23201bc03300e6 0xf601b803b8a42 0x107428180870221 0x16ec3d98a2900da)) (q (w 0x74c018403f8006 0xb9424881d70cfa 0x15c25584a517c2 0x1b8c3d98017007e) (w 0x104434485bb106e 0x23400184eb13fa 0xb408380108063 0x4401887968023))))) (q (q (q (q (w 0x49408f804f01fa 0xf44fe840b00b6 0xac00580bb002e 0xc01b803300e6) (w 0x6a008c00b0166 0x2e00880030016 0x16ec0058b3b0119 0xe3c00d40118006)) (q (w 0xc0403e401b8006 0x5c3e481770d62 0x16a4008838f0176 0x46001801b0016) (w 0x47423880190039 0x342460c82eb004a 0x1d400f82a915d2 0x14844b0802100ee))) (q (q (w 0x16ec008801709c6 0x2c046809d064a 0x4a414640198006 0x6e00180110faa) (w 0x7600180070f91 0x4405980410eb9 0x7e09a801d0a0a 0x62010c03b0039)) (q (w 0x7400880b30226 0xd200cc003003e 0x15409a401f8022 0x844fe840b003e) (w 0x44059801906e2 0x1ac200cc003003a 0x17840bd800702ee 0x2c00b80030032)))) (q (q (q (w 0x6c2d480110166 0x1e6a001c0030002 0xa44e580ab11ca 0x68c20584ac800f) (w 0x2ac00385c1042e 0x1e001802911ca 0x3082005c4af0005 0x2f2008c0290202)) (q (w 0x1bca00bc3830716 0x30200cc0ab11ca 0x2fc00c401b8326 0x1244b140198e66) (w 0x6200ec003096a 0xa008c011000e 0x14f4001401985da 0x862598002803f))) (q (q (w 0xa012c5370005 0x258c001402b9596 0xc61208002805b 0xa019ca2f0005) (w 0x64400140358102 0xe12c8002806f 0xbf41c081930179 0xe84284800f08b6)) (q (w 0x4010800b0032 0x231400a80130b52 0x56c204400f8986 0x1340ba83eb020a) (w 0x560a081550272 0xb4212803501a1 0x44010800b004a 0xe0c1e880e48033)))))) (q (q (q (q (q (w 0xec015802c8077 0xee216803503b6 0xbf408985470f7d 0x4400c803b00f6) (w 0x9400b802c8077 0x5e01a800b0042 0xee01d801102ae 0xf600f80250c89)) (q (w 0x130c00b800f0075 0x64013400f8076 0x6a00bc011001e 0x3c1ea8381017e) (w 0x5c0ab8011006a 0xac00f86448033 0x12200dc0350bf6 0x29a40ba4025804a))) (q (q (w 0x9e01a83830716 0xd4004801f0039 0x55c013802d017e 0x5ec00788a5004a) (w 0x5c008801905fa 0x4601a803c8013 0x3c00484c31189 0xdc09940098066)) (q (w 0x10544f48a04801f 0x8400582d50a26 0x5e01a81308017 0x3e01a800f0bf1) (w 0x2200ccab70011 0x7c649401d9832 0x7e01a85fb0056 0x1200dc40b0035)))) (q (q (q (w 0xca002c0090652 0xca403140218252 0xab451a40258012 0x1e5c12d826d014e) (w 0x42400781770032 0x1ecc18f80b3003a 0x12c00480010b52 0x2c3e44001826a)) (q (w 0x2e018831f0166 0xa945f48c530f2d 0xe62007c529082a 0x2641ba83870036) (w 0x52406d826d014e 0xbfc1f6819f01be 0x2c00787c901c2 0x135c37187b30002))) (q (q (w 0x1f1c18f80b30e36 0x5a005c0090026 0xe14610400f832a 0x3c3e480070166) (w 0x843cb40138002 0x3c3e48013054a 0x404005c00b0002 0x8c005400f8052)) (q (w 0x5200bc00f0027 0x1ccc0bd801f11ca 0x4014800f002e 0x4c04540158b52) (w 0x4e019800f002a 0x4c030804b0015 0x8dc29489e4802b 0x1c8426c800b002a))))) (q (q (q (q (w 0xa00bc009001e 0x4c398800102b2 0xc00b87328007 0x4dc0594003801e) (w 0x5e00580150006 0x33446ac80050021 0x1c5443487ad04b6 0x215401a8159112e)) (q (w 0xc00680010e62 0x16004800b0026 0xc00280170211 0x4c07587308007) (w 0x1600780010006 0xe2406b813f00d5 0x52c0c683c70b26 0x40b582ff07ae))) (q (q (w 0x2c002800d0e62 0x2600480030026 0x1c5404587031389 0x40b58855112e) (w 0x4c005800d0e62 0xe32007c0050006 0x21540978083004a 0x14006873102d6)) (q (w 0x2400080030026 0x3c05a800b0072 0x415287188003 0xc002800d0116) (w 0xba000c00b002a 0x1c050825d04be 0x330002 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h27 h28 h31 h44 h56 h58 h59 h64 h66 h82 h90 h94 h96 h100 h113 h116 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4111 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1123 u82 82) u94 94),(R u101 Z2316 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z360 u136 136),Z1440,Z2467,Z3598⟩,⟨Z628,Z1819,(R u37 Z2714 37),Z3926⟩,⟨Z871,(R u121 Z2093 121),(R u57 Z2924 57),(R Z4005 u100 100)⟩⟩,⟨⟨⟨Z88,Z4130,Z88,Z88⟩,(R u71 Z1174 71),Z2358,Z3291⟩,⟨(R u65 Z427 65),Z1502,Z2560,Z3665⟩,⟨(R Z702 u94 94),(R u101 Z1895 101),(R u56 Z2764 56),(R Z3948 u100 100)⟩,⟨Z940,Z2145,(R u121 Z3036 121),Z4055⟩⟩,⟨⟨⟨Z161,Z4148,Z161,Z161⟩,(R u56 Z1202 56),Z2377,Z3327⟩,⟨(R u90 Z485 90),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3811⟩,⟨(R u71 Z749 71),(R u101 Z1936 101),Z2798,(R Z3967 u14 14)⟩,⟨(R (R Z1019 u82 82) u116 116),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3112 57),(R Z4072 u96 96)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1279 121),Z2414,Z3427⟩,⟨Z557,Z1729,Z2657,Z3908⟩,⟨Z797,Z2022,Z2824,Z3986⟩,⟨Z1058,Z2265,Z3158,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1128 u82 82) u94 94),Z2325,Z3239⟩,⟨(R u71 Z364 71),(R (R Z1469 u31 31) u157 157),Z2485,Z3603⟩,⟨Z644,(R (R Z1842 u44 44) u164 164),(R u101 Z2729 101),Z3934⟩,⟨Z883,(R u121 Z2106 121),(R u57 Z2928 57),Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4134,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1184,Z2365,(R (R Z3312 u96 96) u120 120)⟩,⟨Z444,(R (R Z1521 u14 14) u26 26),(R (R Z2566 u58 58) u178 178),Z3689⟩,⟨(R u7 Z710 7),(R u101 Z1901 101),(R u56 Z2768 56),Z3952⟩,⟨(R Z968 u91 91),Z2158,Z3052,Z4059⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4153,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R (R Z1230 u96 96) u120 120),Z2385,Z3353⟩,⟨(R u27 Z496 27),(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u113 113) u116 116),Z3854⟩,⟨Z764,(R u101 Z1940 101),(R Z2802 u120 120),(R Z3971 u14 14)⟩,⟨Z1028,Z2219,(R u57 Z3123 57),(R Z4077 u96 96)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R u90 Z1337 90) u94 94) u122 122),Z2432,Z3449⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1735,Z2661,Z3913⟩,⟨Z811,Z2029,(R Z2856 u120 120),Z3990⟩,⟨Z1076,(R Z2273 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4119,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1145 7),Z2335,Z3247⟩,⟨Z386,(R (R Z1473 u31 31) u157 157),(R u57 Z2493 57),Z3633⟩,⟨Z679,(R u37 Z1879 37),(R Z2748 u113 113),Z3938⟩,⟨Z918,Z2122,(R u121 Z2938 121),Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4139,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1193,Z2369,Z3317⟩,⟨(R u90 Z469 90),Z1595,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3746⟩,⟨(R u7 Z723 7),(R u37 Z1907 37),Z2772,Z3957⟩,⟨Z976,(R Z2167 u122 122),(R (R Z3100 u116 116) u122 122),Z4064⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4159,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u57 (R u27 Z1248 27) 57),Z2394,Z3386⟩,⟨(R u27 Z509 27),(R u101 (R u65 Z1698 65) 101),Z2649,Z3896⟩,⟨Z776,(R u37 (R u7 Z1971 7) 37),(R u56 Z2807 56),(R Z3975 u14 14)⟩,⟨(R Z1044 u5 5),Z2250,(R u121 Z3137 121),Z4083⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2439,Z3495⟩,⟨Z588,(R (R Z1761 u66 66) u100 100),(R u56 Z2665 56),Z3918⟩,⟨(R u1 Z823 1),Z2052,(R u56 Z2875 56),Z3994⟩,⟨Z1087,(R u37 Z2278 37),Z3187,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),Z2346,Z3260⟩,⟨(R u65 Z415 65),(R Z1495 u94 94),Z2511,Z3645⟩,⟨Z691,(R u101 Z1889 101),(R u56 Z2757 56),Z3944⟩,⟨(R u27 Z926 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z4051⟩⟩,⟨⟨⟨Z157,Z4144,Z157,Z157⟩,(R u56 Z1198 56),Z2373,Z3322⟩,⟨(R u90 Z476 90),(R (R Z1604 u91 91) u96 96),Z2607,Z3755⟩,⟨(R u71 Z742 71),(R u37 Z1913 37),Z2786,(R Z3961 u14 14)⟩,⟨(R (R Z996 u28 28) u148 148),Z2188,Z3105,(R Z4068 u96 96)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4166,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1254 57),Z2406,Z3415⟩,⟨Z546,Z1724,(R u56 Z2653 56),Z3900⟩,⟨(R Z780 u14 14),(R u101 (R u71 Z1997 71) 101),(R u56 Z2813 56),Z3980⟩,⟨Z1051,Z2256,(R u121 Z3144 121),Z4087⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R u27 Z1367 27) u31 31) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3519⟩,⟨Z596,Z1788,(R u37 Z2703 37),Z3922⟩,⟨(R u65 Z851 65),(R u57 Z2070 57),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4001⟩,⟨(R Z1100 u150 150),(R u101 Z2304 101),(R (R Z3207 u94 94) u122 122),(R Z4106 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4112 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1124 u82 82) u94 94),(R u101 Z2317 101),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z361 71),(R (R Z1445 u91 91) u96 96),Z2480,Z3599⟩,⟨Z631,Z1822,(R u37 Z2716 37),Z3927⟩,⟨Z876,(R u121 Z2096 121),(R u57 Z2925 57),Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4131,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1175 71),Z2359,Z3293⟩,⟨(R u65 Z430 65),Z1504,(R (R Z2562 u58 58) u178 178),Z3666⟩,⟨(R Z703 u94 94),(R u101 Z1896 101),(R u56 Z2765 56),Z3949⟩,⟨Z947,Z2152,(R u121 Z3037 121),Z4056⟩⟩,⟨⟨⟨Z162,Z4150,Z162,Z162⟩,Z1203,Z2379,Z3328⟩,⟨(R Z488 u66 66),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2641 u113 113) u116 116),Z3823⟩,⟨(R u71 Z751 71),(R u101 Z1937 101),Z2799,(R (R Z3968 u14 14) u100 100)⟩,⟨(R (R Z1020 u82 82) u116 116),Z2198,(R u57 Z3116 57),(R Z4073 u96 96)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1280 121),Z2415,Z3443⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1730,(R u56 Z2658 56),(R Z3909 u96 96)⟩,⟨Z799,(R u56 Z2023 56),Z2832,(R Z3987 u100 100)⟩,⟨Z1060,Z2268,Z3168,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1135 7),Z2329,Z3244⟩,⟨(R u71 Z365 71),(R (R Z1470 u31 31) u157 157),Z2486,Z3604⟩,⟨(R Z647 u69 69),(R (R Z1843 u44 44) u164 164),(R u101 Z2734 101),Z3935⟩,⟨(R Z885 u26 26),(R u121 Z2109 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4135,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1187,Z2366,(R (R Z3314 u96 96) u120 120)⟩,⟨Z455,(R (R Z1525 u14 14) u26 26),(R (R Z2567 u58 58) u178 178),Z3690⟩,⟨(R u7 Z714 7),(R u101 (R Z1904 u69 69) 101),(R u56 Z2769 56),Z3953⟩,⟨Z970,Z2161,Z3085,Z4060⟩⟩,⟨⟨⟨Z287,Z4155,Z287,Z287⟩,(R (R Z1233 u96 96) u120 120),Z2388,Z3382⟩,⟨Z497,(R u37 (R u1 Z1677 1) 37),(R Z2645 u116 116),Z3866⟩,⟨Z765,(R u101 Z1941 101),(R Z2803 u120 120),(R Z3972 u14 14)⟩,⟨Z1032,Z2220,(R u57 Z3124 57),(R Z4078 u96 96)⟩⟩,⟨⟨(R u71 Z330 71),(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2434,Z3469⟩,⟨Z582,Z1737,Z2662,Z3914⟩,⟨(R u1 Z814 1),(R u56 Z2030 56),(R u56 Z2862 56),Z3991⟩,⟨Z1077,(R Z2274 u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4120,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u7 Z1148 7),Z2340,Z3257⟩,⟨(R u1 Z389 1),Z1487,(R u57 Z2497 57),Z3635⟩,⟨Z683,(R u37 Z1880 37),Z2753,(R Z3939 u14 14)⟩,⟨(R u27 Z919 27),Z2124,(R u121 Z2940 121),Z4015⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,(R u56 Z1195 56),Z2370,Z3318⟩,⟨Z470,(R (R Z1600 u91 91) u96 96),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3752⟩,⟨(R (R Z728 u31 31) u143 143),(R u37 Z1908 37),Z2773,Z3958⟩,⟨Z982,(R Z2168 u122 122),(R Z3101 u122 122),(R Z4065 u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4160,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u57 (R u27 Z1250 27) 57),Z2398,Z3388⟩,⟨(R u27 Z512 27),(R u101 (R u65 Z1703 65) 101),Z2650,(R Z3897 u14 14)⟩,⟨Z777,(R u37 (R u7 Z1973 7) 37),(R u56 Z2808 56),(R Z3977 u14 14)⟩,⟨(R Z1046 u5 5),Z2252,(R u121 Z3138 121),Z4084⟩⟩,⟨⟨Z334,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2444,Z3500⟩,⟨Z591,Z1765,(R u56 Z2666 56),Z3919⟩,⟨(R u1 Z827 1),(R (R Z2060 u100 100) u120 120),(R u56 Z2878 56),Z3996⟩,⟨Z1091,(R u37 Z2285 37),Z3198,(R Z4103 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4127,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1169 71),(R Z2351 u14 14),Z3261⟩,⟨(R u65 Z418 65),(R Z1496 u94 94),Z2541,Z3651⟩,⟨Z696,(R u101 Z1890 101),Z2758,(R Z3945 u96 96)⟩,⟨(R u27 Z928 27),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3026 121),Z4052⟩⟩,⟨⟨⟨Z158,Z4145,Z158,Z158⟩,Z1199,Z2374,Z3323⟩,⟨(R u90 Z478 90),Z1620,Z2613,Z3756⟩,⟨(R u71 Z745 71),(R u37 Z1914 37),Z2788,(R Z3964 u14 14)⟩,⟨Z1001,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3106 57),(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4167,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 (R u90 Z1268 90) 121),Z2408,Z3417⟩,⟨Z547,Z1726,(R u56 Z2654 56),Z3901⟩,⟨Z785,(R u101 (R u71 Z1999 71) 101),(R u56 Z2815 56),Z3983⟩,⟨Z1053,Z2259,(R u121 Z3149 121),Z4088⟩⟩,⟨⟨(R u7 Z342 7),(R u90 Z1434 90),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3522⟩,⟨Z597,Z1791,(R u37 Z2706 37),Z3923⟩,⟨(R (R Z859 u82 82) u113 113),(R u57 Z2074 57),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4002 u96 96)⟩,⟨(R Z1102 u150 150),(R u101 Z2307 101),(R (R Z3209 u94 94) u122 122),(R Z4107 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4113 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1126 u94 94),(R u101 Z2320 101),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z362 71),Z1447,Z2483,Z3601⟩,⟨Z632,Z1831,(R u37 Z2719 37),Z3928⟩,⟨Z877,(R u121 Z2100 121),(R u57 Z2926 57),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4132,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1182,Z2361,Z3296⟩,⟨(R u65 Z431 65),Z1509,(R (R Z2563 u58 58) u178 178),Z3668⟩,⟨(R Z704 u94 94),(R u101 Z1898 101),(R u56 Z2766 56),Z3950⟩,⟨Z956,Z2154,(R u121 Z3039 121),Z4057⟩⟩,⟨⟨⟨Z163,Z4151,Z163,Z163⟩,Z1209,Z2382,Z3351⟩,⟨Z493,Z1659,(R (R Z2642 u113 113) u116 116),Z3824⟩,⟨Z754,(R u101 Z1938 101),(R Z2800 u120 120),(R Z3969 u14 14)⟩,⟨(R (R Z1022 u82 82) u116 116),Z2217,(R u57 Z3117 57),(R Z4074 u96 96)⟩⟩,⟨⟨(R u71 Z322 71),(R u90 Z1317 90),Z2420,Z3445⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1732,(R u56 Z2659 56),(R Z3910 u96 96)⟩,⟨(R Z808 u96 96),(R u56 Z2025 56),Z2843,Z3988⟩,⟨Z1067,(R Z2270 u100 100),Z3178,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1139 7),Z2330,Z3245⟩,⟨(R u71 Z366 71),(R (R Z1471 u31 31) u157 157),Z2487,Z3613⟩,⟨(R Z650 u69 69),(R (R Z1844 u44 44) u164 164),(R u101 Z2736 101),Z3936⟩,⟨(R Z889 u26 26),Z2112,(R u121 Z2935 121),Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4137,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u56 Z1189 56),Z2367,(R (R Z3315 u96 96) u120 120)⟩,⟨(R (R Z461 u14 14) u26 26),(R (R Z1526 u14 14) u26 26),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3691⟩,⟨(R u7 Z716 7),Z1905,Z2770,Z3954⟩,⟨Z971,(R Z2164 u122 122),Z3097,Z4062⟩⟩,⟨⟨⟨Z288,Z4156,Z288,Z288⟩,(R (R Z1234 u96 96) u120 120),Z2389,Z3384⟩,⟨(R u27 Z499 27),(R u37 (R u1 Z1678 1) 37),(R Z2646 u113 113),Z3868⟩,⟨Z768,Z1958,(R Z2805 u120 120),(R Z3973 u14 14)⟩,⟨Z1034,Z2221,(R u121 Z3132 121),(R Z4080 u100 100)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2435,Z3488⟩,⟨Z584,Z1755,Z2663,(R Z3915 u100 100)⟩,⟨(R u1 Z817 1),(R u56 Z2031 56),(R u56 Z2863 56),Z3992⟩,⟨Z1080,(R Z2275 u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4121,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1161 71),Z2341,Z3258⟩,⟨(R u1 Z398 1),Z1493,(R u57 Z2499 57),Z3639⟩,⟨Z685,(R u37 Z1885 37),(R u56 Z2754 56),Z3940⟩,⟨Z921,Z2126,(R u121 Z2941 121),Z4016⟩⟩,⟨⟨⟨Z155,Z4141,Z155,Z155⟩,Z1196,Z2371,Z3319⟩,⟨(R u90 Z472 90),(R (R Z1601 u91 91) u96 96),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3753⟩,⟨(R u71 Z733 71),(R u37 Z1910 37),Z2778,Z3959⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2169 u122 122),(R (R Z3102 u116 116) u122 122),(R Z4066 u96 96)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4161,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u57 (R u27 Z1251 27) 57),Z2401,Z3390⟩,⟨Z515,Z1712,Z2651,(R Z3898 u14 14)⟩,⟨Z778,(R u37 (R u7 Z1974 7) 37),(R u56 Z2810 56),(R Z3978 u14 14)⟩,⟨(R Z1049 u5 5),Z2253,(R u121 Z3142 121),Z4085⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2450,Z3501⟩,⟨Z593,Z1773,Z2667,Z3920⟩,⟨(R Z833 u145 145),Z2064,(R (R (R u56 Z2880 56) u64 64) u184 184),Z3997⟩,⟨Z1094,(R u37 Z2287 37),(R Z3205 u122 122),(R Z4104 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4128,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1171 71),(R Z2353 u14 14),Z3262⟩,⟨(R u65 Z421 65),(R Z1497 u94 94),Z2547,Z3661⟩,⟨(R Z699 u94 94),(R u101 Z1891 101),Z2760,Z3946⟩,⟨(R u27 Z932 27),(R (R Z2142 u58 58) u170 170),(R u121 Z3027 121),(R Z4053 u100 100)⟩⟩,⟨⟨⟨Z159,Z4146,Z159,Z159⟩,(R u56 Z1200 56),Z2375,Z3324⟩,⟨Z479,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3757⟩,⟨(R u71 Z746 71),(R u101 Z1933 101),Z2796,(R (R Z3965 u14 14) u96 96)⟩,⟨Z1004,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3110 57),(R Z4070 u96 96)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 (R u90 Z1270 90) 121),Z2409,Z3424⟩,⟨Z548,Z1727,Z2655,Z3902⟩,⟨Z788,(R u101 (R u71 Z2000 71) 101),Z2817,(R Z3984 u96 96)⟩,⟨Z1054,Z2261,(R u121 Z3150 121),Z4089⟩⟩,⟨⟨(R u7 Z343 7),(R u90 Z1435 90),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3524⟩,⟨Z599,(R Z1813 u100 100),(R u37 Z2710 37),Z3924⟩,⟨Z865,(R u57 Z2076 57),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4003⟩,⟨Z1112,(R u101 Z2310 101),(R (R Z3210 u94 94) u122 122),(R Z4108 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4114,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1127 u82 82) u94 94),(R u101 Z2322 101),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z363 71),(R (R Z1468 u31 31) u157 157),Z2484,Z3602⟩,⟨Z635,(R (R Z1839 u44 44) u164 164),(R Z2722 u181 181),Z3930⟩,⟨Z880,(R u121 Z2102 121),(R u57 Z2927 57),Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4133,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1183,Z2362,Z3302⟩,⟨Z440,Z1515,(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨(R u7 Z707 7),(R u101 Z1899 101),(R u56 Z2767 56),Z3951⟩,⟨(R Z964 u91 91),Z2156,(R Z3050 u91 91),Z4058⟩⟩,⟨⟨⟨Z164,Z4152,Z164,Z164⟩,Z1220,Z2383,Z3352⟩,⟨Z494,(R u37 (R u1 Z1666 1) 37),(R (R Z2643 u113 113) u116 116),Z3825⟩,⟨Z758,(R u101 Z1939 101),(R Z2801 u120 120),(R Z3970 u14 14)⟩,⟨Z1023,Z2218,(R u57 Z3118 57),(R Z4076 u96 96)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2430,Z3446⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1734,(R u56 Z2660 56),Z3912⟩,⟨(R Z809 u96 96),(R u56 Z2028 56),(R Z2855 u120 120),Z3989⟩,⟨(R Z1072 u69 69),(R Z2271 u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1141 7),Z2332,Z3246⟩,⟨(R u71 Z368 71),(R Z1472 u157 157),(R u57 Z2490 57),Z3632⟩,⟨(R Z651 u69 69),(R u37 Z1873 37),(R u101 Z2742 101),Z3937⟩,⟨Z917,Z2117,(R u121 Z2937 121),Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4138,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u56 Z1191 56),Z2368,(R (R Z3316 u96 96) u120 120)⟩,⟨Z467,Z1594,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3742⟩,⟨(R u7 Z720 7),(R u37 Z1906 37),Z2771,Z3955⟩,⟨Z973,(R Z2166 u122 122),(R (R Z3099 u116 116) u122 122),Z4063⟩⟩,⟨⟨⟨Z293,Z4157,Z293,Z293⟩,Z1235,Z2392,Z3385⟩,⟨(R u27 Z503 27),(R u101 (R u65 Z1692 65) 101),(R u56 Z2648 56),Z3895⟩,⟨Z775,(R u37 (R u7 Z1962 7) 37),Z2806,(R Z3974 u14 14)⟩,⟨Z1041,Z2222,(R u121 Z3136 121),Z4082⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2437,Z3491⟩,⟨Z586,(R (R Z1760 u66 66) u100 100),(R u56 Z2664 56),(R Z3916 u100 100)⟩,⟨(R u1 Z821 1),Z2033,(R u56 Z2869 56),Z3993⟩,⟨Z1083,Z2276,Z3186,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4123,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1163 71),Z2343,Z3259⟩,⟨(R Z410 u137 137),(R Z1494 u94 94),(R u57 Z2506 57),Z3644⟩,⟨Z689,(R u37 (R Z1888 u5 5) 37),(R u56 Z2755 56),Z3941⟩,⟨(R u27 Z922 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121),(R Z4050 u96 96)⟩⟩,⟨⟨⟨Z156,Z4142,Z156,Z156⟩,(R u56 Z1197 56),Z2372,Z3321⟩,⟨Z473,(R (R Z1602 u91 91) u96 96),Z2594,Z3754⟩,⟨(R u71 Z739 71),(R u37 Z1911 37),Z2784,(R Z3960 u14 14)⟩,⟨(R (R Z995 u28 28) u148 148),Z2170,(R (R Z3104 u116 116) u122 122),(R (R Z4067 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4165,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1253 57),Z2404,Z3413⟩,⟨(R Z540 u91 91),Z1723,(R u56 Z2652 56),Z3899⟩,⟨(R Z779 u14 14),(R u101 (R u71 Z1988 71) 101),(R u56 Z2811 56),(R Z3979 u14 14)⟩,⟨Z1050,Z2255,(R u121 Z3143 121),Z4086⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3505⟩,⟨Z594,Z1787,Z2700,Z3921⟩,⟨(R u65 Z849 65),(R u57 Z2067 57),(R (R (R u56 Z2881 56) u64 64) u184 184),Z3998⟩,⟨Z1095,(R u37 Z2291 37),(R (R Z3206 u94 94) u122 122),(R Z4105 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4129,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1172 71),Z2356,Z3263⟩,⟨(R u65 Z424 65),(R Z1498 u94 94),Z2551,Z3663⟩,⟨(R Z701 u94 94),(R u101 Z1892 101),Z2762,Z3947⟩,⟨(R u27 Z935 27),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3028 121),Z4054⟩⟩,⟨⟨⟨Z160,Z4147,Z160,Z160⟩,(R u56 Z1201 56),Z2376,Z3325⟩,⟨(R u90 Z482 90),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3769⟩,⟨(R u71 Z748 71),(R u101 Z1934 101),Z2797,(R Z3966 u14 14)⟩,⟨(R (R Z1018 u82 82) u116 116),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3111 57),(R Z4071 u96 96)⟩⟩,⟨⟨(R u71 Z319 71),(R u121 (R u90 Z1271 90) 121),Z2411,Z3425⟩,⟨Z551,Z1728,Z2656,Z3907⟩,⟨Z795,Z2011,Z2821,Z3985⟩,⟨Z1056,Z2262,Z3155,Z4090⟩⟩,⟨⟨(R u7 Z344 7),(R u90 Z1436 90),Z2464,Z3545⟩,⟨(R (R Z621 u5 5) u14 14),(R Z1814 u100 100),(R u37 Z2712 37),Z3925⟩,⟨Z868,(R u57 Z2080 57),(R u57 Z2923 57),Z4004⟩,⟨Z1118,(R u101 Z2311 101),Z3211,(R Z4109 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
