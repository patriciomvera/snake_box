import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2461467 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 2064591) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3691372583) (lf 51132995625029) (lf 3309867)) (node (lf 1187857) (lf 91880723694654925561987088) (lf 9298167940976811278492) (lf 3506533)) (node (lf 7896026205551422750854) (lf 4362559517) (lf 15638241449) (lf 92369177608216)) (node (lf 88521223381137) (lf 55531042021381) (lf 17249050845) (lf 13087703092))) (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 92919941079177) (lf 122060287959238) (lf 3391803)) (node (lf 10403111059) (lf 3691405331) (lf 53332690051105) (lf 3539313)) (node (lf 102815008792731) (lf 69823350956063) (lf 139104127393965) (lf 92369446043676)) (node (lf 2885984291) (lf 1044953874766020804) (lf 141304224555201) (lf 123157516910646))) (node (node (lf 1122313) (lf 130304007577765) (lf 15101272277) (lf 3227975)) (node (lf 117108525670547) (lf 93694038668630720082395158) (lf 7181475939) (lf 3539327)) (node (lf 4228128799) (lf 140200686117039) (lf 1657385143260479536) (lf 94569274638376)) (node (lf 55528894308389) (lf 1794243) (lf 3178761) (lf 13087801408))) (node (node (lf 112711552966797) (lf 12819243183) (lf 53332555767885) (lf 3490135)) (node (lf 30238247673875) (lf 35737953558553) (lf 129757943210180) (lf 1105987)) (node (lf 1318945) (lf 141300197744817) (lf 7986667575) (lf 100067101294636)) (node (lf 99517413499013) (lf 778319) (lf 3473689) (lf 15033983072)))) (node (node (node (node (lf 1597573) (lf 123159530176596) (lf 1597573) (lf 1597573)) (lf 100617059360931) (lf 12544200349672429731860) (lf 3375413)) (node (lf 3288604689) (lf 106114751766697) (lf 69825498701915) (lf 3424615)) (node (lf 31338296188951) (lf 4362510381) (lf 1958123) (lf 102264782405656)) (node (lf 123705863938193) (lf 15369674949) (lf 69826438225983) (lf 117659824472116))) (node (node (lf 11074117765) (lf 1044931881915957384) (lf 122060220711062) (lf 3211583)) (node (lf 15944596496389) (lf 31339638579221) (lf 12986944728738600517712) (lf 3539315)) (node (lf 981886983952621714) (lf 69823216705583) (lf 1040495) (lf 102265050841116)) (node (lf 11208532131) (lf 1044953874766020744) (lf 3227907) (lf 105565599039546))) (node (node (lf 9740061023700435124228) (lf 1062946280693907596) (lf 14564368537) (lf 3260747)) (node (lf 117108525703317) (lf 93696104730989123407757334) (lf 1876069) (lf 10470088732)) (node (lf 6375858207) (lf 140200551866551) (lf 974947) (lf 105564391079976)) (node (lf 88253503491431971867082756) (lf 6241787981) (lf 3244303) (lf 117660629778496))) (node (node (lf 647215) (lf 1450033) (lf 139103053766869) (lf 3318163)) (node (lf 47832447000599) (lf 31339638497305) (lf 1062977070777794724) (lf 14228185172)) (node (lf 35736342732825) (lf 140750441922720) (lf 2097368) (lf 11543371820)) (node (lf 6641602578041397330052) (lf 1827023) (lf 3277083) (lf 2064579)))) (node (node (node (node (lf 1597587) (lf 123159664394326) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 121510599237781) (lf 3522869)) (node (lf 14026940553) (lf 797232803100295312) (lf 69825364451415) (lf 3391851)) (node (lf 84628054252200188107194376) (lf 1423172670513840156) (lf 7315693613) (lf 10201194520)) (node (lf 123708011454617) (lf 125908377182341) (lf 1720444884026638398) (lf 139650057355316))) (node (node (lf 73735) (lf 102816082665643) (lf 53332287348761) (lf 3408193)) (node (lf 46730922074117) (lf 11363446580124630417428) (lf 12986944727638820388896) (lf 3219847)) (node (lf 121506840682645) (lf 96111964126363120197550110) (lf 69826438324271) (lf 10469629980)) (node (lf 1351717) (lf 876623) (lf 3293443) (lf 13893058618))) (node (node (lf 92919001391241) (lf 3288719399) (lf 1777817) (lf 3391829)) (node (lf 117108525670533) (lf 12752183446) (lf 55531981545509) (lf 12080021511)) (node (lf 12819112095) (lf 9371810785588751483038) (lf 811059) (lf 13892911144)) (node (lf 125905692565667) (lf 15906480325) (lf 3358995) (lf 139650862661696))) (node (node (lf 1433745) (lf 4362477615) (lf 123709890928797) (lf 3473761)) (node (lf 118207768879251) (lf 4228341803) (lf 13208400242012188098598) (lf 15033491552)) (node (lf 53330676293657) (lf 565315) (lf 2089213) (lf 123156845821996)) (node (lf 8412526040113757855876) (lf 5436448785) (lf 3309861) (lf 14228774996)))) (node (node (node (node (lf 1409359877) (lf 125359358771296) (lf 1409359877) (lf 1409359877)) (lf 89464347826474012186542088) (lf 990910679573102740) (lf 3473719)) (node (lf 1204243) (lf 3557187619) (lf 8265145767599913156766) (lf 3441009)) (node (lf 972865490711117960) (lf 35738356244535) (lf 139104127639725) (lf 123155503644696)) (node (lf 8265006124671624741008) (lf 963883583311200390) (lf 17249067201) (lf 12214460470))) (node (node (lf 1122439) (lf 1417261) (lf 15101272279) (lf 3522881)) (node (lf 46732801122309) (lf 12148048020) (lf 9445746397716005191840) (lf 3408255)) (node (lf 990878240020267148) (lf 106115691405471) (lf 7449747505) (lf 123155772080156)) (node (lf 55528894275619) (lf 1794253) (lf 3449251) (lf 125356808634426))) (node (node (lf 6198790635083801870468) (lf 4228243495) (lf 14832853147) (lf 3539285)) (node (lf 7822122132367603810436) (lf 35737953558581) (lf 13134568226422340206628) (lf 12482723847)) (node (lf 14966579355) (lf 35738356228145) (lf 8523800663) (lf 125355600674856)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 3277079) (lf 14228676692))) (node (node (lf 1433759) (lf 35737416572945) (lf 139103053717661) (lf 3375461)) (node (lf 118209782145171) (lf 12819325099) (lf 860201) (lf 2064519)) (node (lf 123705863954589) (lf 1614019) (lf 2089179) (lf 100067638165556)) (node (lf 30239724216359) (lf 5839167571) (lf 3424553) (lf 15034081376))))) (node (node (node (node (node (lf 1106053) (lf 17046683727) (lf 1106053) (lf 1106053)) (lf 88858040197222780681601030) (lf 51132995624981) (lf 3178801)) (node (lf 2214731785) (lf 97318524526761) (lf 9298167940976408625308) (lf 3539301)) (node (lf 1253401) (lf 3959857197) (lf 1908905) (lf 94568200896536)) (node (lf 106113677893785) (lf 11953940561512599404548) (lf 16980484317) (lf 12080242740))) (node (node (node (lf 10000343173) (lf 17047715966) (lf 10000343173) (lf 10000343173)) (lf 97318121824393) (lf 122060287959190) (lf 3506491)) (node (lf 1220629) (lf 3959840803) (lf 53332690018385) (lf 3359091)) (node (lf 120407194837147) (lf 34638576148527) (lf 1067481769849749676) (lf 94568469331996)) (node (lf 3422871587) (lf 972891882010476680) (lf 17248821441) (lf 125356540198966))) (node (node (lf 22541666164741) (lf 130304007577741) (lf 15101272277) (lf 3342663)) (node (lf 117110136283283) (lf 93696104730989123407855654) (lf 6778806307) (lf 10200743943)) (node (lf 6375612447) (lf 140200686117023) (lf 1657385143260282928) (lf 98967321215016)) (node (lf 55528088969221) (lf 1925315) (lf 3227913) (lf 12885549120))) (node (node (lf 918828891648401540) (lf 11745452199) (lf 53332555767837) (lf 3539287)) (node (lf 47830433718291) (lf 31339772715033) (lf 129757943210148) (lf 1597575)) (node (lf 35736342749209) (lf 141300197744801) (lf 17248887001) (lf 102266124582956)) (node (lf 125906229502117) (lf 909391) (lf 3490073) (lf 15301640259)))) (node (node (node (node (lf 1204359) (lf 125358553464916) (lf 1204359) (lf 1204359)) (lf 783718705347707014) (lf 12544182333624451366932) (lf 3391797)) (node (lf 5436219409) (lf 97318390276241) (lf 69825498701911) (lf 3457383)) (node (lf 84628054252200188107210772) (lf 4362510365) (lf 1941613) (lf 105563317338136)) (node (lf 123708011454621) (lf 14295801989) (lf 1720444884563640414) (lf 123157382692916))) (node (node (lf 11074183301) (lf 1044931881915941000) (lf 1777753) (lf 3277119)) (node (lf 29139004497941) (lf 3557187621) (lf 12986944728738600517664) (lf 3252619)) (node (lf 1286173) (lf 69823216705567) (lf 909359) (lf 105563585773596)) (node (lf 11476967587) (lf 1044953874766004360) (lf 3252619) (lf 12482797626))) (node (node (lf 92919001325701) (lf 1062944631225090188) (lf 1843417) (lf 3342667)) (node (lf 99516071190661) (lf 93696104730988573316399126) (lf 57731139264549) (lf 11274616839)) (node (lf 86441664369572614550798358) (lf 140200551833775) (lf 974931) (lf 11274838056)) (node (lf 95119098552483) (lf 6241755205) (lf 3260687) (lf 123158187999296))) (node (node (lf 9961593105864873607174) (lf 3288719405) (lf 121510733455517) (lf 3375457)) (node (lf 84022336846697872777953286) (lf 35737953443865) (lf 13208400242012188328006) (lf 14362001415)) (node (lf 53328528777241) (lf 1153027620231053472) (lf 1900760) (lf 13892943916)) (node (lf 8412526040113757855906) (lf 1958095) (lf 3490079) (lf 17046683715)))) (node (node (node (node (lf 1597603) (lf 125358687682646) (lf 1597603) (lf 1597603)) (lf 31339370061863) (lf 120960776315076) (lf 3359031)) (node (lf 11879587985) (lf 864788446912512144) (lf 69825364418591) (lf 3285391)) (node (lf 972865490711134356) (lf 1423169371576303644) (lf 7315497005) (lf 13892780056)) (node (lf 8264866511433774596240) (lf 8412670172895966150788) (lf 1153061708313116862) (lf 102266795671606))) (node (node (lf 188423) (lf 102815948431523) (lf 53332287332377) (lf 3440961)) (node (lf 46732801155093) (lf 1482916) (lf 123709890961569) (lf 3416479)) (node (lf 720662262378037388) (lf 96114251527134608856825886) (lf 131407344681134) (lf 13892812828)) (node (lf 29139809902627) (lf 12175328519692063703106) (lf 3326211) (lf 116560715481146))) (node (node (lf 10268844169) (lf 4228259887) (lf 6376104027) (lf 3424597)) (node (lf 117110136348821) (lf 12282282134) (lf 57731139018789) (lf 12080701492)) (node (lf 14966595743) (lf 9371806279240076607646) (lf 679987) (lf 116559507521576)) (node (lf 125906229436579) (lf 15906611405) (lf 3162391) (lf 1695811))) (node (node (lf 1695889) (lf 35737416605737) (lf 123709890863261) (lf 3490145)) (node (lf 100615985504407) (lf 4228341787) (lf 1908841) (lf 15301640199)) (node (lf 53330676293649) (lf 581699) (lf 2072811) (lf 125355869110316)) (node (lf 1368103) (lf 6510223377) (lf 3326247) (lf 14362001487)))) (node (node (node (node (lf 2483101701) (lf 16913268832) (lf 2483101701) (lf 2483101701)) (lf 89464347826477860678582280) (lf 1761367) (lf 3506487)) (node (lf 82814444134824463330082835) (lf 3557187603) (lf 9371954918371161129118) (lf 3457393)) (node (lf 32437673631771) (lf 69823350956091) (lf 139104127590605) (lf 125354526933016)) (node (lf 8265006124671490523280) (lf 15637995657) (lf 141304358772929) (lf 13893025846))) (node (node (lf 1237127) (lf 3288703013) (lf 1777879) (lf 3547567)) (node (lf 86321931657363) (lf 1499191) (lf 9445746397716005126304) (lf 3441023)) (node (lf 990879889489035404) (lf 106115691372719) (lf 7315529777) (lf 125354795368476)) (node (lf 29140078370853) (lf 1925325) (lf 3482023) (lf 16912957498))) (node (node (lf 95118293082253) (lf 7449600047) (lf 1810525) (lf 3359063)) (node (lf 7822230218758660702340) (lf 31339772813353) (lf 13134550210374361710628) (lf 12483354682)) (node (lf 12819095703) (lf 4362543153) (lf 8523800631) (lf 16912810024)) (node (lf 99517145063557) (lf 1695823) (lf 3375385) (lf 14362001475))) (node (node (lf 1695903) (lf 4362477609) (lf 139103053652125) (lf 3391845)) (node (lf 118209782210711) (lf 104466155389082) (lf 7047258153) (lf 17046683655)) (node (lf 106113677910169) (lf 1630403) (lf 2089147) (lf 102266661453876)) (node (lf 3154452519) (lf 6107603027) (lf 3457321) (lf 15301640271))))) (node (node (node (node (node (lf 1204357) (lf 17047347326) (lf 1204357) (lf 1204357)) (lf 100616656707747) (lf 48933972254741) (lf 3244337)) (node (lf 3288473609) (lf 106114751783085) (lf 1826911) (lf 3359079)) (node (lf 13745439023113) (lf 3959857181) (lf 7449960547) (lf 98966247473176)) (node (lf 123705863938201) (lf 14295867589) (lf 140754468831452) (lf 13893009460))) (node (node (lf 11074084997) (lf 792726454291169416) (lf 118761685827734) (lf 3195197)) (node (lf 46730922074131) (lf 3959840787) (lf 53332689952801) (lf 3391859)) (node (lf 102814874558611) (lf 34638576148511) (lf 909419) (lf 98966515908636)) (node (lf 6644097059) (lf 1044949476048404616) (lf 1157564759124213952) (lf 16912924726))) (node (node (lf 22541666230281) (lf 792728653582860428) (lf 1777877) (lf 3195211)) (node (lf 86321931657349) (lf 93696104730989123407855638) (lf 876643) (lf 10201653272)) (node (lf 4228112407) (lf 105015911309487) (lf 1657385142991847472) (lf 100066832859176)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 3162383) (lf 13893107776))) (node (node (lf 647185) (lf 12819226795) (lf 53332555702301) (lf 3359067)) (node (lf 30238650343447) (lf 35737953542185) (lf 127558718357668) (lf 1695751)) (node (lf 53328528793625) (lf 106115624206496) (lf 17181769944) (lf 105564659515436)) (node (lf 125905692565637) (lf 1712335) (lf 3522841) (lf 15302418532)))) (node (node (node (node (lf 1335431) (lf 16913170516) (lf 1335431) (lf 1335431)) (lf 819750800901554310) (lf 12544200348022960848916) (lf 3473717)) (node (lf 10805715085) (lf 106114751766673) (lf 53332690001951) (lf 3506535)) (node (lf 84628054252196339615170568) (lf 4362444829) (lf 7315742821) (lf 10201096216)) (node (lf 106113677861009) (lf 15369543813) (lf 1720444884563640382) (lf 125356405981236))) (node (node (lf 13221666949) (lf 58827831894059) (lf 53332287348821) (lf 3350935)) (node (lf 46731190542357) (lf 3825639445) (lf 12986944728738600452128) (lf 3449251)) (node (lf 6241394717) (lf 69823216672815) (lf 8523735087) (lf 10469531676)) (node (lf 11476983971) (lf 647245) (lf 3260675) (lf 13087752250))) (node (node (lf 10268778629) (lf 1062946280693858444) (lf 15101272217) (lf 3244369)) (node (lf 117110136316053) (lf 104465886920854) (lf 59930162520133) (lf 11275395112)) (node (lf 10805829787) (lf 140200551833759) (lf 974899) (lf 13087604776)) (node (lf 99517145063587) (lf 14027432133) (lf 3293455) (lf 125357211287616))) (node (node (lf 1187975) (lf 35737416622121) (lf 139103053766813) (lf 3408225)) (node (lf 84023517546408279781031942) (lf 11511056563710617518104) (lf 13208400242012188327974) (lf 14362402902)) (node (lf 53330676293661) (lf 140750441808032) (lf 17181769944) (lf 116559775957036)) (node (lf 8412490009117514285188) (lf 1712209) (lf 3178785) (lf 17047249022)))) (node (node (node (node (lf 873787397950718084) (lf 16913186902) (lf 873787397950718084) (lf 873787397950718084)) (lf 89464347826477860678582308) (lf 120960776315028) (lf 3408183)) (node (lf 14027071633) (lf 3691421747) (lf 105785658228184424664121374) (lf 3375473)) (node (lf 972861642219094152) (lf 1423172670111186972) (lf 139104127639781) (lf 116558433779736)) (node (lf 8265006124671624773784) (lf 1630279) (lf 17249067261) (lf 105565330604086))) (node (node (lf 319495) (lf 1053937981860438178) (lf 14564384981) (lf 3473729)) (node (lf 46731190509573) (lf 1482900) (lf 141302345375905) (lf 3359103)) (node (lf 990879889489084564) (lf 106115691405495) (lf 7449976913) (lf 116558702215196)) (node (lf 55528088969251) (lf 1695949) (lf 3350935) (lf 117660227125306))) (node (node (lf 11342585993) (lf 7449485359) (lf 12765570287955625000986) (lf 3473749)) (node (lf 117110136283269) (lf 104465886920854) (lf 59930162274341) (lf 12214255623)) (node (lf 10671579287) (lf 1581121) (lf 1666396739890462770) (lf 117659019165736)) (node (lf 99517413531813) (lf 14832738445) (lf 3211543) (lf 1695939))) (node (node (lf 1302663) (lf 3288703017) (lf 139103053717709) (lf 3514795)) (node (lf 118209782161559) (lf 11584834533905444192282) (lf 860261) (lf 15301927012)) (node (lf 87046201075363972919820304) (lf 680003) (lf 2072795) (lf 16912842796)) (node (lf 30239321546787) (lf 12396644407632502292496) (lf 3375401) (lf 14362992726)))) (node (node (node (node (lf 4630585349) (lf 139653010145376) (lf 4630585349) (lf 4630585349)) (lf 89464347826477860678565896) (lf 103367511432038939215151174) (lf 3522871)) (node (lf 10134659219) (lf 3959873587) (lf 9371950412022486253726) (lf 3482023)) (node (lf 32437539397651) (lf 69823350956087) (lf 139104127590573) (lf 16912678936)) (node (lf 1335331) (lf 14564237449) (lf 17249050849) (lf 116560447045686))) (node (node (lf 1368199) (lf 97318390292621) (lf 14564384921) (lf 3178821)) (node (lf 99516071190675) (lf 31339772698647) (lf 9445746397715736690848) (lf 3473791)) (node (lf 1302559) (lf 106115691372703) (lf 7047094321) (lf 16912711708)) (node (lf 55528357437477) (lf 1794255) (lf 3514795) (lf 139650460008506))) (node (node (lf 112711552868493) (lf 11879702699) (lf 53332555817045) (lf 3408215)) (node (lf 7822230220957683957892) (lf 31339772813337) (lf 13134568226422339960868) (lf 12885426183)) (node (lf 14966579351) (lf 35737953509409) (lf 974935) (lf 139649252048936)) (node (lf 125906229469349) (lf 663631) (lf 3408153) (lf 14362894422))) (node (node (lf 1695919) (lf 3288670225) (lf 9298167940976811344076) (lf 3424613)) (node (lf 6715326495144419672198) (lf 4362559541) (lf 1908965) (lf 17046757502)) (node (lf 123705863954585) (lf 1613893) (lf 1925307) (lf 105565196386356)) (node (lf 3691323431) (lf 5704933395) (lf 3506473) (lf 15302516836))))) (node (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 12544200349672429731908) (lf 3260721)) (node (lf 5435957257) (lf 106114751783081) (lf 53332690034775) (lf 3408231)) (node (lf 31337759301653) (lf 3959791645) (lf 13355938164705535475754) (lf 100065759117336)) (node (lf 106113677893777) (lf 15369609413) (lf 2089087) (lf 116560312827956))) (node (node (lf 10000375941) (lf 1044931881915957412) (lf 999917878962077846) (lf 3277117)) (node (lf 46732801122323) (lf 1482805) (lf 53332287299617) (lf 3424627)) (node (lf 981871590655615122) (lf 69823216705591) (lf 8523735147) (lf 100066027552796)) (node (lf 87650737709102135901454371) (lf 1044953874094915720) (lf 3195139) (lf 139650191573046))) (node (node (lf 9739988966106397196292) (lf 1062946280693907620) (lf 14564368537) (lf 3244363)) (node (lf 99516339658901) (lf 93696104703966975552176150) (lf 811043) (lf 10469212167)) (node (lf 6375596055) (lf 105015911309471) (lf 1657384043480219696) (lf 102265856147496)) (node (lf 55528894275589) (lf 5436448837) (lf 3211535) (lf 116561118134336))) (node (node (lf 647199) (lf 12819226791) (lf 123709890977949) (lf 3162463)) (node (lf 47830836387863) (lf 35737953542169) (lf 129757741613220) (lf 1695879)) (node (lf 18143888220177) (lf 140750441922736) (lf 2097384) (lf 13087637548)) (node (lf 125906229436549) (lf 1695943) (lf 3195163) (lf 2064451)))) (node (node (node (node (lf 1335443) (lf 139652204838996) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 12544200349672429617172) (lf 3506485)) (node (lf 11879456909) (lf 106114751733905) (lf 69825498701855) (lf 3539303)) (node (lf 84628054252200188107210760) (lf 3557138461) (lf 7315693645) (lf 13087473688)) (node (lf 123705863905425) (lf 125908377247941) (lf 1720444884563509310) (lf 16912908340))) (node (node (lf 13221798021) (lf 10994736874783114616866) (lf 48934106603545) (lf 3375425)) (node (lf 29138736029701) (lf 3557072917) (lf 12986944728738332016672) (lf 3187075)) (node (lf 88521223397517) (lf 69823216672799) (lf 8523735147) (lf 13087506460)) (node (lf 93469629776035) (lf 745551) (lf 3285391) (lf 12482895930))) (node (node (lf 11342520453) (lf 1433647) (lf 15101272217) (lf 3375445)) (node (lf 99516339626117) (lf 12752183462) (lf 59930162520101) (lf 11543830572)) (node (lf 10805829783) (lf 7084410014100092207262) (lf 811091) (lf 11274936360)) (node (lf 99517413499043) (lf 15906513101) (lf 3326223) (lf 16913006656))) (node (node (lf 1302673) (lf 3288719401) (lf 139103322218709) (lf 3440993)) (node (lf 100615582834835) (lf 1531963) (lf 13208400238713250562086) (lf 15033171975)) (node (lf 53328528744465) (lf 1597507) (lf 17181769944) (lf 117659287601196)) (node (lf 8412526037914533249156) (lf 6510223437) (lf 3522851) (lf 14227767375)))) (node (node (node (node (lf 1089541) (lf 139652339056726) (lf 1089541) (lf 1089541)) (lf 89464347790445215167578120) (lf 118761551593620) (lf 3424567)) (node (lf 14027202705) (lf 3959857203) (lf 140202833862871) (lf 3408241)) (node (lf 972865490711134344) (lf 1564735) (lf 130307900350637) (lf 117657945423896)) (node (lf 8265006124671624773776) (lf 12027664488512300269574) (lf 17249067233) (lf 13087719478))) (node (node (lf 581639) (lf 1053944579064422562) (lf 14564384981) (lf 3506497)) (node (lf 46732801187861) (lf 12148048020) (lf 9445746397716005191888) (lf 3383707)) (node (lf 990879889489084556) (lf 106115691405487) (lf 7449976881) (lf 117658213859356)) (node (lf 55528357404707) (lf 1679555) (lf 3416479) (lf 123157785346106))) (node (node (lf 11342651529) (lf 4228243499) (lf 1810651) (lf 3490133)) (node (lf 6641530511650192507012) (lf 104465886920854) (lf 13134568226422340206660) (lf 12214919222)) (node (lf 12819095707) (lf 4362592305) (lf 1040503) (lf 123156577386536)) (node (lf 95119098552453) (lf 15906480269) (lf 3227927) (lf 14227767363))) (node (node (lf 1433735) (lf 4362477613) (lf 121510330736797) (lf 3539297)) (node (lf 100615985488019) (lf 105015911211163) (lf 7047258153) (lf 2064391)) (node (lf 106113677910173) (lf 811075) (lf 2072763) (lf 139649520484396)) (node (lf 2751782947) (lf 1008921229322190992) (lf 3408169) (lf 15033172047)))) (node (node (node (node (lf 2483200005) (lf 16913301604) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 103367511432038939215151126) (lf 3277113)) (node (lf 10403094675) (lf 3691405347) (lf 1843297) (lf 3506545)) (node (lf 10404368998033204142098) (lf 69823350956079) (lf 130307497500845) (lf 139648178307096)) (node (lf 2617548835) (lf 15638077577) (lf 17249050817) (lf 117659958689846))) (node (node (lf 1630343) (lf 97318390243469) (lf 14564384921) (lf 3211591)) (node (lf 99516339626131) (lf 34638307680279) (lf 827491) (lf 3506559)) (node (lf 2214846487) (lf 140200686117047) (lf 1657385143260479568) (lf 139648446742556)) (node (lf 29139809902597) (lf 1925327) (lf 3547567) (lf 12885450816))) (node (node (lf 95118293049477) (lf 11879702695) (lf 53332555816989) (lf 3424599)) (node (lf 1237015) (lf 35737953558569) (lf 130307766132901) (lf 12886007872)) (node (lf 14966841503) (lf 11806208975238511067168) (lf 974903) (lf 98967589650476)) (node (lf 125905424130181) (lf 647239) (lf 3424537) (lf 15033172035))) (node (node (lf 927837191354318982) (lf 4362477585) (lf 9298167940976811344028) (lf 3457381)) (node (lf 7895918115861830975622) (lf 4362559533) (lf 15638241449) (lf 85772107743256)) (node (lf 123708011454623) (lf 55531042086981) (lf 1794235) (lf 12080144436)) (node (lf 3691307043) (lf 1744981) (lf 3522857) (lf 2064463))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209616c82e10e09 0x117e22f84870955 0x11961f784650961 0x209e100852b09d9) (w 0x20a6236847b0789 0xb7c27685510585 0xf0c00a482b83fa 0x6240bc807e8787)) (q (w 0x6260ea82b282f3 0x180e2e286af0c05 0x191a305c6b30c15 0x41d985a90d56) (w 0x20be3598650905b 0x20c623484750789 0x19fa419c5bf0c71 0x20d6306867f8d3a))) (q (q (w 0x16a600085ab0b51 0x1ac2d386b10b8d 0x1ab431945ab8002 0x1400781ec906f) (w 0x82c04e82d29073 0x1adc309483b802a 0x20fe35b8684907b 0x136427688418cf2)) (q (w 0x157c25f81bd03fa 0x211622485689087 0x93412481ab046d 0x16f62de8656908f) (w 0x83232bc0a30569 0x16d42e74849835a 0x173e32185b580d6 0x157c2768551058d)))) (q (q (q (w 0x171435785c09097 0x1552426c06b0092 0x63c03f46a38d46 0x21462de860e909f) (w 0x18ba308c5bf0c21 0x1ab432f48538d6e 0x107c42bc6bb10ab 0x185e356861690b3)) (q (w 0x16fc360485b8d76 0x217e24584aa90bb 0x1aea430c5290a81 0xd7a431c6890d5a) (w 0x1adc35a486585d6 0x118c0b684aa90cf 0x21ae27f84e290d3 0x1a2230ec5bf0c39))) (q (q (w 0x218c27646898d5a 0x18e442e858e90db 0x1ad642986b48c73 0x1a52429c0c30569) (w 0x15042c5885d90ce 0x21c6359866c90df 0x18dc339c6750ce5 0x21d6238841490e7)) (q (w 0xb3c169815b01fd 0x171c358864490ef 0x176a43cc06b0766 0x42c309c6130d6e) (w 0x21f6193858e90f7 0x17d243fc6b70d29 0x21ec1634881907a 0x219c335488381be))))) (q (q (q (q (w 0x18f435785d2910b 0x18f6228856e8ba7 0x1e3a443c0cd0229 0x222e3be88898b3e) (w 0x45a443c451110d 0x15ba0c8c44d0322 0x1b6c00a488d89fa 0x1ab433e47ad8f5a)) (q (w 0x1ba43f8807e8cfb 0x22462cf856e911f 0x112c2b7c59d0add 0x1f663ec80149127) (w 0xad244ac4fd0ad5 0x21c43284897817a 0x179e35885e690e3 0x102a44cc4511129))) (q (q (w 0x16e4337489b87f2 0xe9c1e683928b73 0x140c2b5489d8752 0xaca450c451113f) (w 0x1acc33d48a3839a 0x1fa453c697114b 0x114444848a9850e 0xf941f383a89157)) (q (w 0x22be2dd860c915b 0x984458c15100fd 0x81c19d82d49167 0x22de19c807e916b) (w 0x20d6158883509b5 0x22e61bc837b074d 0xea41d3838507ed 0x22f630882b09177)))) (q (q (q (w 0x159a45fc38909c9 0x230e38e88c18b3e 0x140c462c4450ad5 0x12d625a8196918f) (w 0xfda45dc8bb1139 0x22b41d383a9070e 0x232e227856e9193 0xaca466c34d05a1)) (q (w 0x167c2b448cf839e 0x234e184877491a3 0x10ec20583f90e2d 0x16542b248d58856) (w 0x2366428840a91af 0x1a1246dc33505a1 0x6a4115468590fe 0xd0c03f487f8452))) (q (q (w 0x140c46148dd8682 0xc2417e87629187 0x15cc2ba83c491bf 0x238e225856a91c3) (w 0x140c31e48e58a06 0x239e1a482d08c7b 0x22da474c28300fd 0x14a42a24337866e)) (q (w 0x15dc2bd8822916f 0x23b623c841491d7 0xc9c3e848ef8192 0x1e4c181876091e3) (w 0x23d62bb870891e7 0x23de38282fd0e3a 0x2302322c6450765 0x14a429f48f98a06)))))) (q (q (q (q (q (w 0x23f61c484e091f7 0xb1247fc2670451 0x12d2480c55b064e 0x1ab432944b5829e) (w 0x240e2a6858e8ca7 0x241625f855709d9 0x66a483c3f9083d 0x20aa0cac19500de)) (q (w 0x156c18e852909f2 0x9fc1f985468337 0x242635885a69057 0x1642485c4bf09b1) (w 0x104a486c5290916 0x2446418890f870a 0x54c489c09300fd 0x172c349862a82a7))) (q (q (w 0x7ac00381f08c57 0x7c635b865a83d7 0xbec2bf8155024d 0x13dc0fe82148cb7) (w 0x157c0fe82c2922b 0x246607a82d2922f 0x177a0bec17d109d 0x19d42f1484f906e)) (q (w 0x246e0aa81288bc7 0xe1448ec4350825 0x2486030824c923f 0x16be1d985af0c91) (w 0x2442324c205059d 0x1fb440288e10ae6 0x14842c249118ae2 0xc0c39f87771052)))) (q (q (q (w 0x248e40287ed060a 0xb42492c0b30815 0x167c2c2492781ea 0x24ae22785689253) (w 0x2232496c4fd09c5 0xfe440b492f8896 0x24ce21f85689263 0x159a49ac317059d)) (q (w 0x1674495493789fe 0x248c2cf87d09273 0x20a42c2492385fa 0x24ee22885689053) (w 0x102249ec43b0ad1 0x153c20549319262 0x144426c493f89b6 0x13cc4a1c4bf1283))) (q (q (w 0x246e050891a928b 0x251e21981710215 0x1e424a4c0410439 0x1fb440288e11246) (w 0x15c42b985770f7a 0x252e250810a9247 0x17824a6c8a50bed 0x253e08885fb0d3a)) (q (w 0xb4a323c6470765 0x20dc2fc495181f2 0x254e2ce881c906f 0xb42439c8730961) (w 0x7741594955862e 0x17e635685f892af 0x2566169809d0569 0x256e0f981fd0f4e))))) (q (q (q (q (w 0xe1c4aec4fd09c1 0x23844b0c51b12bf 0x258e2b887ed100a 0x10ac21d80a31261) (w 0x24a42b482b508b6 0x238429089230b3e 0x19442b887ed100a 0x159a328c5f70b6e)) (q (w 0x19443bb859f128a 0x15c42fb85b70cf6 0x245443b87a68b6f 0x15a421d845112b6) (w 0x7cc49186fd0b3e 0x258c41085b7042a 0x23022dbc1b10ae2 0x1c4423465189e6))) (q (q (w 0x24a441483d50326 0x54413a87770a42 0xd9c1b6844b08a2 0x15dc2b9859f0ad2) (w 0x15c43f6880511c2 0x153c26c467b84d2 0x118c25884090a76 0x194433d85b69053)) (q (w 0x5ac05688288b6f 0x248c2db82b28ca3 0xb4c13382d08b6f 0x19ee007809d1076) (w 0x54414c1a910ed 0x1c7c17187a70cf6 0x167c2b4843b08a2 0x16dc15982b50056)))) (q (q (q (w 0x15c437e87ed041e 0x23e43ae45b79246 0x1cfa2dbc5710b6e 0x16742b4483b8602) (w 0x16ee2dd85fa9263 0x1f442bb883b0f79 0x15a241dc5710b6e 0xbfc3bb49458896)) (q (w 0x2fc0678015039e 0x15dc3de86fd056a 0x15c42db87d10fda 0x92a2dbc9231076) (w 0x16dc159483b80c2 0x27c09445b79246 0x256e06982b49247 0x16dc40784471221))) (q (q (w 0x33415a44478ae2 0x244625f84ea819b 0x20c44b1c4450825 0x20142db880f0ae6) (w 0x23841c285710fda 0x16dc40787ed100a 0x171c03548318ae2 0x238617387d08b8f)) (q (w 0x17924b2c4430ad1 0x1ab42ef45bf8b7e 0x110c2d185688bbf 0xa04301806a8bcb) (w 0xa34142807e8c07 0x25a609082fa92cf 0x25ae07485610589 0x86a4b6c20510ed))))))) (q (q (q (q (q (q (w 0x10e42b4496f83e6 0x17ee45785fa92e3 0xac4457c5530811 0x25d60f982d292e7) (w 0x7044bbc2950561 0x39407085aa92f3 0x1314263882c92f7 0x25f6292882c898f)) (q (w 0x11442818057074d 0xb4413388b092ff 0xa5416348b185a6 0x24544a684d89303) (w 0x8724c1c4bf09ee 0x15a24c2c1c109f6 0x111406c49878b4a 0xece32583b29313))) (q (q (w 0xd9a325c83f0be9 0x15843d3498b8512 0x157c3d3498d902e 0x12ac2dc865e931f) (w 0x16e6074816b083e 0x8a22e1c6ab0b85 0x8cc122465f80ae 0x121421149918396)) (q (w 0x1fa4cac0df1327 0xee423f49978db6 0x152c204447f8906 0x266607a81168907) (w 0xd2e1a5834d00fd 0x14ca1a6c0f305a1 0x14262c983eb0a12 0x1d624cdc28f1151)))) (q (q (q (w 0xe824cec1c50376 0xcec03f499f86fa 0xe544cf49a1867a 0x268e1fc8408933f) (w 0x17ee15885fb0429 0x4ca1c9c3790725 0x122c3da49a580b6 0x245a4d3c7b70f7a)) (q (w 0x7043b949a9852a 0x172e34985ca9357 0xd4a315c62b00d5 0x13a24d6c07100de) (w 0x1a4c30349af83b2 0x265e3d889968c0f 0xb3601d803d0599 0x28c15789490231))) (q (q (w 0xf4c1ea8248855f 0x26c607d82d09293 0xb42351c6b70d45 0x24c45949b381f2) (w 0x169e2d380009167 0x9f4198c62b0661 0x9bc2c585410292 0x1752315c58d0a82)) (q (w 0x1aa2eac0011212 0x3a420f45cb8b96 0x125c25c490987f2 0x10a43fa44978b36) (w 0x26d625f84ec8b37 0xdec1cc49b78a52 0x12661f484988733 0x126a24ec3e90939))))) (q (q (q (q (w 0xf4106449b87d2 0x14ce1f58532841b 0x2122105c03d0415 0xec07e484984c6) (w 0x40601d810081fb 0xfda07fc03b01fd 0xe402c43f787ca 0x54e1f4815280b3)) (q (w 0xfd2076c03301d9 0xdc1cb43f587ba 0x11e0188046872f 0x1252024c0310091) (w 0xdc41c1449587c2 0x3ae01980ea8707 0x2402101c0350405 0x25425a4901853a))) (q (q (w 0x209e2af8826896b 0x2132484c42f1211 0x13dc421484d8062 0x227645c889c9087) (w 0x2352263c377098d 0xcc4bd48d588a2 0x19ee008867a92f7 0xaba45cc8b91175)) (q (w 0x10cc32842ad855a 0x16ce2d98000855f 0x22d6c5ad0001 0x172403540018b62) (w 0x17162e2806a8b63 0x26a035c5cd00d5 0x17ac0a5409b8ba2 0x69e2f781a68297)))) (q (q (q (w 0x141a22ac66508a9 0x1a942aa45078d22 0x173635385548b93 0x26a2aac6a90aa9) (w 0x1adc22a409b8d6e 0x174634e868a88ab 0x19822f5c69d0d35 0x19d40a545ef8cea)) (q (w 0x188635986208297 0x1722283c6b30a0d 0x1ab42e645c98d66 0x17fe31d85fe8b9b) (w 0x199a0d3c63b034d 0x1abc2e2463b8d5e 0x189635886248b8b 0x19122d3c6b10b4d))) (q (q (w 0x1aac32046458d62 0x175e35585d68c83 0x22d6c6930b59 0x19a403540018cd2) (w 0x17ce31685f280d7 0x522d9c62d0b65 0xedc00a437986f2 0xdbe1b78014876f)) (q (w 0x521bdc37b0029 0x1f5400a43c18782 0x19463b380148c5b 0x52330c74d0029) (w 0x1f9400a46658fda 0x19a639780148ccf 0x5233ac7dd0029 0x1f0400a468b8f02)))))) (q (q (q (q (q (w 0x1a4e3cb80148d23 0x5234dc70f0029 0x1f8400a469d8fd2 0x4600883c4802b) (w 0xf12004c0090789 0x1b8c1e240138026 0xf7c1b98396878b 0x18b6373862c872f)) (q (w 0x21221ccc3e70731 0x1b841b746a5807a 0xdee01f837a86df 0x19421e2c6e70789) (w 0x1b3433046518d9e 0x199637e86648cc3 0x19a2333c6f50ccd 0x1bb433a46698d92))) (q (q (w 0x1a9e37487d88ceb 0x1a42345c6d30d15 0x1b5c34946918dbe 0x1a6e362869a8d27) (w 0x5234ec6f90d39 0x158448440158de2 0x19ee005867a8d53 0x1a42355c8c91171)) (q (w 0x4435346ad8022 0x1ac614a82c48d5f 0x1ace19b896900fd 0x16a235bc285051a) (w 0x1852364c2990536 0x15f400946cf8c16 0x1b8e14483648dc3 0xcd41b2834d12cd)))) (q (q (q (w 0x1b9e2ad82c2869b 0xa42374c43b100d 0xd4e130835300de 0x1bc61b4836d0ae2) (w 0xc343b1470f8b3e 0xbfc394472f8602 0x1c02397c72f0e46 0x250a3a6c2df05c2)) (q (w 0x142c2c24767837a 0x1e5e0de89828f03 0x245a3e0c5111085 0x4442ed87d5907a) (w 0x25ea3ecc327053a 0x16743e547dd83ea 0x168c40d47e18b3e 0x1f962b487e10f9e))) (q (q (w 0x1fa63d4870f0f75 0x1cf42cf86f10e55 0x1bc63f483070e56 0x1bc23eec1f90fb9) (w 0xc043b147ed8e5e 0x1c3c3b248438e46 0x1fb63f687751086 0x1484357c0130d5d)) (q (w 0x210e2c285730aea 0x1fdc40e87dd0dcd 0x120c16148498fbe 0x103c1ee83710fba) (w 0x11442484630962 0x2b4088810b0086 0x4c00886688907 0x15cc2ba85210cd3))))) (q (q (q (q (w 0x1f5431748498b0a 0x5c413d835f1173 0x21242ce88bb8e72 0xa7418c83010e7a) (w 0x443d648498e9a 0x15d429088c98026 0x66a484c5850ae6 0xd7c317883d107e)) (q (w 0x26e618e827b12d3 0x5a448485950f7a 0x1d3442487290f76 0x4c008869a9093) (w 0x15cc2ba85211377 0xc0437f49bd8b0a 0x21264248709137f 0x20524e0c43b134d))) (q (q (w 0x1f7416149c38876 0x156c14e82e31202 0x220410a49c5864e 0xaec3f649c7922e) (w 0x5c413d835e8fdb 0x272e17f87711393 0xc644e6c29d122d 0xc6445c89ca939f)) (q (w 0xc744b448b9853a 0x1edc3de827302e2 0xbfc3af49d18ec6 0x165445c89d093a7) (w 0x22e63a685690b3a 0x274638182ff0e11 0x27424eac1b10565 0x10ec3b748b99172)))) (q (q (q (w 0xc6414e896b05fe 0x44009865093a3 0xf3c25d89ca93af 0xbfc2c7848513ae) (w 0x20f430b862f0d76 0x15d4418855b13a2 0x274618c85850ae6 0x272c317883d139d)) (q (w 0x1d3418c89d10b3a 0xbfc38149d19172 0x269c2c749d193a2 0xd7c317843b10ce) (w 0x56425d87b702e2 0x4ec09b80bf0252 0x156c46483cf07ae 0x15c42b985751062))) (q (q (w 0x25a20acc2730b0a 0x16543db87bd02e2 0x56613981590b3a 0x1dec0ac831d0b6d) (w 0x27443b187b30e12 0x4a20acc74d1172 0x18c09d8137017e 0x1cc03d83bd0f0a)) (q (w 0x18e3f68159076a 0x33c09d80290571 0x56617f875f0053 0x1cbc0ac80290ef5) (w 0x1484004402980c6 0x18e2c285730aea 0x21220acc3010e65 0x566014815900c6)))))))) (q (q (q (q (q (q (q (w 0xa743a683011175 0x26fc0ac859d0632 0x19cc457848282b3 0x18dc41e882f0bbe) (w 0xd7c31786310c66 0x118c219831d04f6 0x16742ca87b70f7a 0x5a4056884900c6)) (q (w 0x1ca43d887b30e12 0x566014874d02b2 0x5c424284bb0029 0x151c1af858f07da) (w 0x185c2f5862f0d76 0x13ec4e68619107a 0x44009866704f6 0x166a3f6c55b0632))) (q (q (w 0x20f4480896b01be 0x1fe40b8835f0c5e 0xf941f384bb04f6 0x166e18c829d07d2) (w 0x14742cd80630fd9 0x15d4418850b0a42 0x166e3a685850ae6 0x16323f6c3ef10f1)) (q (w 0xc642ad88498a52 0x22bc4e4881c915f 0x20f430b862f0d76 0x16542ce89cf0632) (w 0x22be05f82b48633 0x22e63c588cf002a 0xc663a683190b35 0x1a6a2cdc0631379)))) (q (q (q (w 0x4ea45dc8cf115e 0x22ec4b4c05f019e 0x26e218cc3190e0a 0x16543db87bd02e2) (w 0x18c48448bb8b3a 0x1ec438488bb1213 0x1d3401481590632 0x2fc467869c8053)) (q (w 0x1cf20acc969056a 0x206a0acc1590602 0x10ec2b243198896 0x56417f877492d3) (w 0xa601487bb0f1e 0x237c0acc7b11211 0xbf438488bb1213 0xbf43dd474d8e9a))) (q (q (w 0x166a014c0290e9a 0x167c387859b8e26 0x16323a6c2bb0e16 0x7e429682c310b6) (w 0x18942e348bb8ab6 0x5940b789b9862a 0x118425849bd82d6 0x149c2e585af07e6)) (q (w 0x163c2c6848f0912 0x186c30b86730d76 0x1efc36e8627122e 0x22ec2ad84330f86) (w 0x21224dfc29d05c6 0x27144e4c6170d76 0x2b43ec8043008a 0x1b744de89bf062a))))) (q (q (q (q (w 0x1f8421987c30f7e 0x16543e888bb0ab6 0xc5614e82e30b3e 0x1f1403180130d59) (w 0x15d42c285210a32 0xdb412082b28fb3 0x1f1a4dec5850fb2 0x8e44de859f062a)) (q (w 0x4c008868a862b 0x14642908575137f 0x222c3c2892900c6 0x165447849cd8efa) (w 0x27344de83150b3e 0x23c64e48916862b 0x16543e889c98ab6 0x273e171829d0b3e))) (q (q (w 0x4c00880090d21 0xb8c14e88f093a3 0x24f43e448f18ab6 0x1f1c47885b693b3) (w 0x44004868a91e3 0xaec38749db8026 0x1f4218ac31511e2 0x20c2478c59f0b2a)) (q (w 0xc5618a89dd864e 0x1d924efc3fd0811 0x273c3ec89e18606 0x4c008866693c7) (w 0x27962ba87fd00c6 0x2714022827d0439 0x13ec26e83710702 0x19fc2c783e105c6)))) (q (q (q (w 0x183441e88670b76 0x27940e082b10c12 0x142c28c85210a3a 0x156c171829d1252) (w 0x244eb49c58166 0x1dcc2b985750a36 0xac43b581c10b0a 0x120a4ebc0b30606)) (q (w 0x10cc24f82e302d6 0x275c3ea86088907 0x1f564e2829d05c6 0x210e3f880631085) (w 0x271642183030ed9 0x10e424b47d58faa 0x278c3ea88308873 0x38404d4497939e))) (q (q (w 0x10c10c409b87fa 0xc544ee84968fab 0x25ea18ac0290e9a 0xb8c088810b008a) (w 0x123c1f98878892f 0x122435d858d0a4e 0x119425584b10c2e 0x176c327866b0906)) (q (w 0xb8c45d84330ab6 0x442232c46302d6 0x21e2241c04502de 0xbd23a6c489091e) (w 0x18042f4822f023e 0xac2035c06b0b96 0x24464422f8d9e 0x167c0ac87e88bd3)))))) (q (q (q (q (q (w 0xa415d83150f52 0x163c24789b8862b 0x178c23286bb0906 0x156c30d883d0c2e) (w 0xb8c19388bb0866 0x1bdc48b8601853a 0xa7417187ff0fce 0x206c2cc8823064e)) (q (w 0x15aa367c7cf0b46 0x151c27987e98876 0x20543a6851307de 0x163c2c6848b0a4e) (w 0x17ac2f186bb0906 0x1bdc30c861b0c2e 0x245c13a87ff0fce 0x206c219855b0d9e))) (q (q (w 0x208c19388bb0b46 0x1f3c14e82e30b32 0x277a289c88b0cae 0x149c24b806b0942) (w 0x6cc0df848f0912 0xac4241858f0b1a 0x20bc2f184650d76 0x20f430b860b0c42)) (q (w 0x10cc2ad86150c36 0xa7417183271176 0xb8c48b406b8166 0x125e193829d08cb) (w 0x1bdc24b830300d5 0x1ae41187ff0fce 0x16642d1881b0a26 0x270c2b444978f9e)))) (q (q (q (w 0x1f9c37b860112d6 0x161c14e82e30ffe 0xd4c1b44513864e 0xaec289823906da) (w 0x206c3dd85870f9e 0x15e40944353928a 0x1bc409d8137017e 0xd0c146808f0eea)) (q (w 0xaec1b6836911ba 0xd4c41186f91002 0x23e3e7878f0cae 0x163c360861d122d) (w 0xb8c22584b9090a 0xd4e193855b053a 0x161c1a9806b1035 0xd4e21d888c80d7))) (q (q (w 0x12e6354894b0811 0xd4c40a83f901d2 0x17bc15881c1103e 0x186c305882f0bc6) (w 0x10cc05982e30c2a 0x13ba232c4650a27 0x13ec2af81fd097e 0x10ec446881f0af3)) (q (w 0x120c2d88641072e 0x1824307883f0bc6 0xb8c3ff86f70562 0x180620d84330166) (w 0x18040e08353103d 0x178c2de84b88c03 0x10cc304860f03e2 0xb1a25cc0e907f2))))) (q (q (q (q (w 0x158407486cf83fa 0xc941918601102a 0xa74171851308ca 0xc8e3dd871d101a) (w 0xb8c304883d0d9d 0x11960748561053a 0x5d424a863b0bd9 0x1aa422980450286)) (q (w 0x17bc204810d0216 0x185430d882f0bc6 0x3a41fc842f05c6 0x158407483050d9e) (w 0xc8c40d8439102a 0x23c059806b1046 0x1eec171829d092e 0xc5440687cf0e3a))) (q (q (w 0x155c42440298052 0x23e293864480d7 0xad40f0867b0d35 0x144438182b3039e) (w 0x10ec2b584fd0e36 0x1ac35e85eb0a82 0x9ec38f852909f2 0x50e2cf85950e16)) (q (w 0x99c10581a90565 0x37c16882d302eb 0xc5635f85ef120e 0x1564216848b0b1e) (w 0x1c7c18d81430e2e 0x16742ca870b0e32 0x50e38387090b3e 0x9d413d89bd0e05)))) (q (q (q (w 0x10e629485b68647 0x136445286970a82 0xc8c25f878113aa 0x159c27984fd0e36) (w 0x7b400788288647 0x1614159802b09be 0x50c1914453856a 0xbf438541438e0a)) (q (w 0x11841d943238b3e 0x13f42b3449588ba 0x166c1818702892f 0x50e38481430646) (w 0x18bc191c86700d5 0xc6c2cdc35f0a27 0x16743d087a702e2 0x17b6175827b0b2a))) (q (q (w 0xad2300c1e30565 0x1e2c39c88b9019e 0x272c1af830102e2 0x1ad431dc2eb0b3a) (w 0x155c294831b0b1a 0x1ad613d85950f22 0x251a367c4fd0fd1 0x1ac40e86f18cae)) (q (w 0x8540f982d301be 0x18cc43385df0bf2 0x16542ce863b0c5e 0x1e0635a82eb04f6) (w 0x13cc3c0831b0b6d 0x3c00380d89053 0x15ac4ea88289093 0x18ea35ac6b50876))))))) (q (q (q (q (q (q (w 0xc6c2ac848b0c72 0x16743c587910f12 0x256443b463b8b2a 0x17f42f186f09053) (w 0x13e43c046f1842a 0x7cc27c86f08f03 0xb44167881d01be 0x16743c083170636)) (q (w 0x9ec31d82eb0b2a 0x1e06133820a8de3 0x1bc245dc2d105a6 0x17b435a863b13aa) (w 0x10222f6c14304f6 0x18ee21980ad08c6 0x22ea35ac0bf0d21 0x74c0f3869101f2))) (q (q (w 0x3ec24d84208de3 0x7cc169843b0aea 0x174427584ed072a 0x155c2ca859d0d7a) (w 0x1a4207dc4bf11e2 0xb4416780f90352 0xac07d806b062e 0x14a42cf82b3056a)) (q (w 0x229c2a040fb91e2 0x252e28884d91193 0x3ec3e64959837a 0x3ee2cf84f90d9e) (w 0x1f2424583150b15 0x10cc2ab852901f6 0x1e543f088f11116 0x167c01481430bda)))) (q (q (q (w 0x22944a0876281f7 0x251c3d685dd119e 0x82a18ac0df01f2 0xb4c13385ed8352) (w 0xac18a894185a2 0xacc15a81b10146 0x13e436787b9097e 0x1ea42ce87b705d6)) (q (w 0x2fc39743158b3e 0x74c0f181e70f5a 0x167c3d482b3056a 0x26e60f885da8e5f) (w 0xfe42198947083e 0xd7c41b8214939f 0xb44169831703e6 0x6c405189cf01be))) (q (q (w 0x5c417582b3056a 0x275e417863a906f 0x20de13d84fb106d 0x1ee24eec6730955) (w 0x269c2ac88370e5e 0x1edc3de83150f6a 0x3ec3c987a90ef6 0x16742cf80290286)) (q (w 0x4434940fb8b2a 0xc563cd80130012 0xc5429082ff0ec1 0x1cbe2c285730aea) (w 0x272c0b888b90e71 0x20de175835f0602 0x16140318521137d 0x22e63c285750ae6))))) (q (q (q (q (w 0x26fe0b881690e71 0xc6c13d844b106d 0x27407f48379062 0xb3c169815b1397) (w 0x17e410a81f313c7 0x13cc01588370c66 0x15a42b382b50362 0x20de175827b0566)) (q (w 0x20de41b88b913a5 0x243245cc78513b5 0x145445c49db8636 0x24f441b49e78a36) (w 0x114a397c1430e5e 0x114e2b386db02b2 0x1cbc3c9877b127a 0x1c3e4de870e8db7))) (q (q (w 0x4da397c7790f2a 0x6a406c82d31236 0x148c0f683d7001e 0x15cc2ba84df0056) (w 0x159c2c282b3056a 0x1cbc4dec9bd106f 0x229448549e98db6 0x12ec3c5890d0d72)) (q (w 0x6f421d8789093a 0xcf44f380970f1a 0x20c41308291062e 0xda428585710aea) (w 0x15a43af858506da 0x1df44e6856709e6 0xa436d872f13d2 0x19fc26d409781f6)))) (q (q (q (w 0x13dc26c40fb8caa 0x17a225dc4bf093b 0x15cc2ba84e1070e 0x261236dc7b10a3a) (w 0x22da397c2e9129e 0xdf41d5c3ab07da 0x16f433f85eb127e 0xba4158860f0c1a)) (q (w 0x1040e0843b09f6 0x9ec0b884330e5e 0xc842d848b78166 0x123c076494f863e) (w 0x219c2ef858f128e 0x253c1af862f0c66 0xa6c36485ad0bb2 0x11445b854d0532))) (q (q (w 0x2cc174872f0086 0x1ebc3d586d904f6 0x16b620d843302e2 0x237c2d686db0f71) (w 0x22de2e8860c8b5b 0x1b241cb82b109d6 0x253c2cd49cd8c82 0x12fc2948557139a)) (q (w 0x7043978043008a 0x16b427984fd0f72 0x9ec05982e90836 0x5c43d787ab0db2) (w 0x7dc2fd45ad8866 0x16424f3c6c90b52 0x14b44f4c62f10ce 0x279c4a785b106be)))))) (q (q (q (q (q (w 0x13ec3978043008a 0x5c413d82e90382 0x1ee427e86da93cf 0x273c07180e713ce) (w 0x16b44d387b50ab2 0x1edc3de843311be 0xbf436c87ab0f5e 0x16542ce80b305d2)) (q (w 0xe1c0e886ac8b5b 0x15d427084e3005e 0x14742cf87c50ae6 0x1b6e2cf89e10d5b) (w 0x21e21d5c43b0755 0xca419584c108ba 0x156448686a30812 0xdfc1d587c907f2))) (q (q (w 0x261449f804106fa 0x16ec33f85eb0906 0x183443385e30b7a 0x13ec15886090c1e) (w 0xba436d87cd0382 0x1f0c3df86dd0166 0x23c43f084330b3e 0x14343a643ab852e)) (q (w 0x7ec36dc4d90b16 0xdfc25f85290aae 0x16f433f8483127e 0x183c30688670bc6) (w 0x70415885fb0c12 0xeac27984fd0f9a 0x1efc36e80b305d2 0x1f84219859f0f86)))) (q (q (q (w 0x27321d5c29711e2 0x278625f85290aae 0xcac07184c30b55 0x122c486841f0d46) (w 0x1fa43e483f90ab2 0x16f433f893f0702 0x183c30681f110ce 0x70427d82b10c12)) (q (w 0x2cc17486ad0f9a 0x10cc3e187bf0dba 0x9bc14b88f10fc2 0xeac13a876504fa) (w 0x155c36d46ad8b3e 0x24fc1bf84bf0a52 0x183443385bd0cfe 0x70415886090c1e))) (q (q (w 0x1ab427984fd0f9a 0xa5c1d5826f04fa 0x1efc3e187a90866 0x16b43f088f10dba) (w 0xeae2cf80b305d2 0x16b61d582fd1211 0x1ab601980310219 0x19a236dc1bb1355)) (q (w 0x23043ec46698012 0x182418b83229213 0x27940e082b106d2 0x14642908831052e) (w 0x13f42c287d902b2 0xeac05982e91212 0x26ae3e289d09213 0x142c430c8611061))))) (q (q (q (q (w 0xeac24b49d18b0a 0x4ec491813693cb 0xda439483d7067a 0x15cc2ba830f0a46) (w 0xa5c2c287a90ec6 0x2742479c2b111e6 0x250c3d1492389e6 0x248c2b349438ec2)) (q (w 0x1b6c479860d0bd6 0xeac2d6890913ca 0x23ce0a182e90166 0x9a413a836d0ec9) (w 0x16b41d5890911e6 0xcf44b341438286 0xeae1b68369067b 0x24922d6c1650215))) (q (q (w 0x18442de82b10aa6 0x23ce26d86830d02 0x25e0148143012d 0x5c418d827b0b35) (w 0x1f1c404880f05d6 0x50e2cf859d0b2a 0x1c540a18843106d 0xbf43e341438f66)) (q (w 0x2435748378b3e 0x1e1c41b89c48d5f 0x25c3d9879d0286 0xc5c1af40978052) (w 0x1e403782928287 0x17602e8846906f 0x21be27c852910dd 0x1502484c32b0b1d)))) (q (q (q (w 0x1642491c5270a1a 0x10224e2c545094a 0x13624e8c3fb08ba 0x16424f2c50d0982) (w 0x12ba4f3c4af0a72 0x155c2c549eb87da 0x19fc48549ed8a52 0x70427d82b10c1a)) (q (w 0x118428288789217 0x15542c5832b0652 0x1564486848b0812 0x2052282c9d107f2) (w 0x120c4f7c5050d9e 0x184443385e30b7a 0x1f9c37b86090c1e 0xa5c05982e90ffe))) (q (q (w 0x2406d49f18866 0x4ec09b809f0246 0x36a091c24312ce 0x8dc04f89f3800e) (w 0x91409d813713eb 0xd9419d89a100b6 0x1cf428f85170246 0xac418287750362)) (q (w 0x242c40f89f10606 0xba437c88010a16 0x1eec3c782970166 0x48e406871d0f4a) (w 0x2614323804313c1 0x16ec24189d10a0a 0x184443385e30b7a 0x1434304860f0c1a))))))))) (q (q (q (q (q (q (q (q (w 0x13ec48582b10a1e 0x1ffc3f386f70382 0x10cc14b80b305d2 0x24b2485c5a31036) (w 0x207c4f882b10362 0x2cc17481231216 0x1e3c14b871d101a 0x48e2d1881b0f76)) (q (w 0xdfc1c089e10c8d 0x14144e8893f13ca 0x184443385bd0cfe 0xac4304860f0c1a) (w 0x1f9c37b81c109f6 0xa5c05982e90ffe 0x27ba282c81b0866 0x183c30888670b7a))) (q (q (w 0x1ffc3f386f70c12 0x242e21982970166 0x4ec09b851713e9 0x268402d824d048a) (w 0x6c41b2873d0676 0x207c48582b1060a 0x9d413e87750a0a 0x168c40d812304d2)) (q (w 0xba43d286f91002 0xa5c38e880d0166 0x1f3a091c7bb0f1e 0x1eec091850585fa) (w 0x166428241238f1e 0x1e3c3dd81231046 0xc0c1d587748247 0x48c28286f91002)))) (q (q (q (w 0x48e3d287bb0f1e 0x241c03580df12a9 0x122c2ac81f110ce 0x278605f869c9217) (w 0xacc15a81e703a6 0x73c288877493df 0xac452869d09b2 0x1ac15982b50d72)) (q (w 0xb3c169831701f2 0xca43a649f1897e 0x1ac2c5850f07e6 0x1af44f284d90a8a) (w 0x20fc2e888a50d2a 0x27c40f984ed0d0e 0x1bdc2948557097e 0x168c40d87ff0fce))) (q (q (w 0x6a401589e093e3 0x1cf44fac2b3056a 0xfe4485864f0c76 0x1be44f888151052) (w 0x1c742d1881b0866 0x12aa4f8c4fb13aa 0x2054245890b0cd6 0x1cf40b584630d9e)) (q (w 0x10cc4f8881f13de 0x27be38e85a31036 0x27860f081cf13c1 0xacc15a87750e7a) (w 0x1f3c4f8c2ff0602 0xaba4f7c9ef13ef 0x1afc41788a50ce6 0x2fc39e806b0d72))))) (q (q (q (q (w 0xc5c40f869d09f6 0x6c40f181e1039e 0xacc15a83651036 0x9ec3ba87cf0b46) (w 0x1c744f7826904ea 0x208c2cc89f683c7 0xa9441641e383c6 0x17241bf83810546)) (q (w 0x1ae420589d113ca 0x242c2c5864f0cf2 0x155c25f83f90916 0x1bdc21d88150a52) (w 0x10ac27987ff0fce 0x207a157c9d50632 0x159c157831989fa 0x3fa157c6570ad2))) (q (q (w 0x85a485c20b001e 0xcfc1b44217929a 0x20340f182af1046 0x1e943dd812313ee) (w 0x1d02014c029012e 0xc0c1b4836d067a 0x25e2cf87510d9a 0x1d22091c31b00d5)) (q (w 0x198204bc09705fa 0x240f1c0130022 0xcf605f8660855f 0xacc15a81a90056) (w 0x37c23182d30e42 0x17bc339841f0956 0x276c24585590d7e 0x143c323494d87f2)))) (q (q (q (w 0x13644f283fb13df 0x80c0d1819f0b92 0x17cc0ad8351049e 0x190c32082cf05a6) (w 0x13ac276839703e6 0x1ae435e88a50ba2 0x48c2948557097e 0x1d3c367875909ea)) (q (w 0x1d743a482bb0e96 0x19820d1c7550e8e 0x1c8401580bf119e 0x80e15982b50e82) (w 0x68a127c2ff0602 0x1d740b88433129a 0x16742ca87490eae 0x1d0a0d1c7470b3e))) (q (q (w 0x26f404b85f3849e 0x1d0c3a987010346 0xcf204bc747012e 0x68e15982b503c2) (w 0x33c19ec1e10571 0x1d0446781a28e97 0x25362e686ba8347 0x167c3a482fd0be5)) (q (w 0x18c29081e28be7 0x15cc2ba83030e82 0x17cc3a187510b0a 0x25c2f987490e1e) (w 0x1d4415740978e8e 0x148417f874083c7 0x16142b9857503c6 0x1d1c3ad80970be6)))))) (q (q (q (q (q (w 0xdfc32240298052 0x163204bc9e509ba 0x137619482af8a5a 0x151c2a083ef011d) (w 0x17ce2478908811f 0x1c3e1f183e10b15 0xfe41fe85d501d9 0x117424484548bab)) (q (w 0xdc4205445587f6 0xc5c035490986ea 0x10241e5840a937b 0xfbc23084a88797) (w 0xf741f084ae93ef 0x85426a854093f3 0x27ee137825904b6 0xf1e1e483c7081d))) (q (q (w 0xf261ee83e30a89 0xc60198031021d 0x1a6a4fec45d0955 0x171a4ffc0bf019e) (w 0x23e2a3808f07e6 0x1c4c2b985751375 0x2fc06787ac9377 0xcbc19685c69403)) (q (w 0x9d413d8764865b 0x281606f82d09407 0x22e23ecc7d90ec9 0x44245cc5730aea) (w 0x25d2503c04502ce 0x15d44d54a0981be 0x244dd4a0b8ae6 0x26ee2ba85730e26)))) (q (q (q (w 0x1a72357c7f10d5d 0x200400980090022 0xff4052840a941b 0x143426a83b30b66) (w 0x143c3224a0f8a1e 0xb1204bc9e5012e 0x70c10e4325864a 0x1f74162421d8086)) (q (w 0x149427546458586 0x1f8c37988788fbb 0x242443c46f38ff6 0xdc420346ad8d5a) (w 0x33c00a47e386ea 0x259a484c739017e 0x1632508c3651362 0x70c49f4a13864e))) (q (q (w 0x2856452882f0702 0x285e32384c30b51 0xc9614e80e50649 0xa9615283fd0b91) (w 0x130e15184c30b91 0x286606780bf0d4d 0x12aa50dc0430219 0x237209fc13f028e)) (q (w 0x51e1b4836d051a 0x272250ec3fd0815 0xda24e4c29d064e 0x73c35a4a1f9342) (w 0x288615982b50056 0x25aa511c5990acd 0xa7442dc90d10b6 0x10bc4d14a25864e))))) (q (q (q (q (w 0xb8c1758794944f 0x226e217889a9453 0x28ae39380cf0d25 0x194639188af0ca1) (w 0x186a516c5a3125d 0x13f4471461b8bde 0x28c632b8a26945f 0x162a519c2e31449)) (q (w 0x286251ac5590916 0x28de15a82b3039e 0xacc15a81cf1401 0x280650082b49473) (w 0x14fa51dc5df0cdd 0x28f62c5885d90ba 0x28fe14f82a10b4d 0x6f413a85111305))) (q (q (w 0x39c07185aa9307 0x10c05481109483 0x290e2e886188153 0x1d6a522ca271385) (w 0x29261718a478a06 0x5ac08580e91385 0x270e21986590b7e 0x292e336882f1489)) (q (w 0x82c295819d1481 0xb4c0f9826709da 0x42c05480df05a2 0x193c32c883f0b7e) (w 0x205425f8a450aba 0xfcc27e843b103e 0x1ffc3f386f70962 0x1d6c525843309e6)))) (q (q (q (w 0x206c0b584630a06 0x21e20cec71d0146 0x117c276848d03f6 0xdfc29a83f30956) (w 0x136c4f284d90962 0x194c41f867f0cde 0x27542ae864f0caa 0x207c40a84bf148a)) (q (w 0xba43c784fd0876 0x13cc3ff87e70dee 0x118c0b58433015a 0x1b2422f8646949b) (w 0xfbc0e082b113ca 0x1e3c4a082b688bf 0x42c05480df08be 0x195430885bf0cfe))) (q (q (w 0x207c40a8a450cb2 0x292c25884fd0876 0x140c3ad8a4d033a 0x40c3ff87e70dee) (w 0x5ac21980ad09e6 0x2912054c81b08c6 0xb8c23180ad1386 0x206c05487a5148e)) (q (w 0x6762e783968153 0x42c50380e901ca 0x20fc2df882709de 0x7f42af864f0cb2) (w 0x13bc4ee868c856f 0x10942118395090a 0x220c0fe855f097e 0x18ec5138553102a))))))) (q (q (q (q (q (q (w 0x12fc2af81fd056e 0x1ffc37b85030eb6 0x2a4524843309e6 0x2b440d816b08c6) (w 0x265425544238632 0x117e2f186730216 0x25f22e7c0a90ad1 0x7de27784eb03ee)) (q (w 0x18fc2d381b5012d 0xe041bf81f7072e 0x143441641f7897e 0x135c0e181b50a1e) (w 0x1a3434081f709b6 0xff41fc881508be 0x1f9c37b854b07f6 0x1a0625f84330ffe))) (q (q (w 0x135c108853509d9 0x13ba441c4bf09b6 0xdf41d1839512ea 0xfb402084bf1106) (w 0x65447380289107 0x220c2ab88230b32 0x4ac23f81030b9e 0x193c41f820f07fe)) (q (w 0x12c408886550cfe 0x19642df810b01be 0x1a0431d86530cde 0x5ac2198463015a) (w 0x108c3d284fd103e 0x291c279881b0152 0x13b41098544832b 0x19ac338883f0bd6)))) (q (q (q (w 0x7da109c4f30962 0x18ec4e88a2707fa 0x20fc41788a5081e 0x10cc056866b0cda) (w 0x7ec0ce41f788c6 0x69a0cec4ed09d6 0x1ac2d981fb04ae 0x154c1fe83b30e9a)) (q (w 0x285435d863b13ca 0x1a1c344882f114a 0x123c245819d0d1e 0xfcc0fb84ab0912) (w 0x14a42ab821307de 0x15a42cc89d51046 0xba4175878f0f9e 0x1bdc25f85030eb6))) (q (q (w 0x2b427987ff0fce 0x206c231816b0866 0x2a618c81950152 0x191a0cac1c111e5) (w 0x24d20d3c3970c82 0x2514054421383e6 0x153c46c82b084af 0xba40e081950aa2)) (q (w 0xd7c10987a4832b 0x20fc319819b09da 0x9ec2ed85df107a 0x18d218cc5570a52) (w 0xd7c27684238ba2 0xb4c18b81f30b9f 0x108c1af468185a2 0x7f418e85ce8847))))) (q (q (q (q (w 0xdf41d145cf8aae 0xad401580d89107 0x205407c88d98566 0x1a0406f810b085e) (w 0xffc09581030632 0x173c3d28557015a 0x5a413d84bf0a52 0xc2c3c7416985d6)) (q (w 0x208c27e881f02d2 0x95c2d185970f9e 0x2a652380a909e6 0x8d20b4ca3b095d) (w 0x186c3544257835a 0x186e0e382b08633 0x108212bc26304ad 0x28843b248e7886e))) (q (q (w 0x27c417e878e91e7 0x270e2f5863492fb 0x45c08a818101b9 0x6060ee82b881bb) (w 0x105a4eec4750bd1 0x111420b49f18712 0x281e2ca8568882f 0xb4250ac4450ad1)) (q (w 0x13f43dc47818f02 0x29162ca85669443 0x13e413d85290b9d 0x258e1c489628b9f) (w 0x2772523c16b0215 0x13b24eec7b108d2 0x7f429482c71486 0x26e40854a4989f2)))) (q (q (q (w 0x15cc4ee49b9883e 0x15cc2f449dd8b0a 0x292e2ce89448bd3 0x652526c6a30c11) (w 0x167442241958166 0xb1c309810c949f 0x29462cf893c8c27 0x28c05982b50ef5)) (q (w 0x61c147836c94a7 0x5dc454836694ab 0x22a652a8a1f1342 0x1614236847b0bd1) (w 0x140c3a345e98f62 0x704159877a943f 0x234252bc4d90362 0x6c407d4a5988a2))) (q (q (w 0x1dec52982b31136 0x10c446084f3032a 0x292c3db8a590e12 0x3ee25f8a510f6a) (w 0x17a433dc67b01b1 0x195433f8a570a16 0xacc22d802b144e 0x13cc5298453056a)) (q (w 0x83c3d987090f6a 0x167c5288a59097e 0x28c2229c7b91182 0x10e42768687105e) (w 0x260c3b1815908b6 0x114c3c981fd05c6 0x15743d9870909e6 0x294452c84bf0f6a)))))) (q (q (q (q (q (w 0x114e3dc88c10b3e 0x121c2db84390b15 0xac44f286c90c8e 0x195443386110cfe) (w 0x1eac3d7864f0cb2 0x13cc52587b70db2 0x29443da855d1182 0x10e652c87090166)) (q (w 0x16dc13a848b10dd 0x5642c287630a16 0x2cc21c8a2708b6 0x114c3bd82e90382) (w 0x157407d838106fe 0x167c52587b70f72 0x29643848a510f6a 0x287c46084fd0f66))) (q (q (w 0x1a1427540fb9182 0x114e22288d08873 0x5c443240fb81f6 0x219649d87088d0b) (w 0x21be34b88a514ad 0x2182518c5291061 0x13f43dc84bf10de 0x159c07d87a904f6)) (q (w 0x67422f868c90c3 0x269c245848f0876 0x12fc2a284ab07e6 0x1ee4294855703ee) (w 0x10cc056856709fa 0x116c2db85710e52 0x27742c285e90f66 0x9ec36c87ab0f5e)))) (q (q (q (w 0x1edc0b888610a16 0x3ec3d482eb1496 0x269c21d845e83ef 0x1ca421984ab015a) (w 0x17a43d9845b0ae2 0x1a7c33989dd0b0a 0x1edc0b882eb03ee 0x142c07d87a91496)) (q (w 0x20bc20441f790c2 0x7de0fb88648bd3 0x7de0fb84f30acd 0x15020acc1590ec5) (w 0x10e42a2469f8a22 0x218628185668873 0x12ea0fbc1f70e8e 0x154c20f44bb8382))) (q (q (w 0x2196074843112d6 0xc740fe886d1219 0x1512436c5290ab2 0x17ac4eec35f094e) (w 0x243436086bd1066 0x7cc1674a538a52 0x156452bc5d109da 0x1fb252dc529097e)) (q (w 0x1af451a47ed87e6 0x1e4c529831714b6 0x12fc294827b10da 0x13f428187b90e8e) (w 0x13cc3de87b70f6a 0xe2e1c5841290db 0x3d43d984330e11 0x239e215842711ce))))) (q (q (q (q (w 0x13ac27e84bf0f71 0x162a529c4f3072a 0x219c52988e7090a 0xc743c98557107e) (w 0x162a52dc7bd0f6e 0xfcc0ce86890d76 0x1d1c25f827b0a8a 0x121427e85030f72)) (q (w 0x13cc36c87af11ce 0x162a52ec5570836 0x12fc13d84390946 0x1a243dc87470d76) (w 0xe5452984fd0a06 0x13cc52d869514ba 0xc743c985570642 0x1ef429487bd0f6e))) (q (q (w 0xd7c25384388947 0x1d1c41984bf04f6 0x13f4281868f0f72 0x296e279839514a6) (w 0x20cc2f5827b13b9 0x140c36086bd0e8e 0x296c47384850b22 0x1edc27985290aae)) (q (w 0x15ac43684a30f7a 0x1ea40fb85950856 0x1512251ca4b01f6 0x13b4253883f0d2a) (w 0x12fc13d81fd0b9e 0x13f428187b90e8e 0x1e4c294855b09e6 0x1edc215856b0946)))) (q (q (q (w 0x1ea40fb85950f7a 0x1d1a251ca4b01f6 0x13fc30e85d10336 0x1ac3dc86c10d7a) (w 0x1aa2e7c31d097e 0x239e344886d8d76 0x140c3a381fd09da 0x15ac27985290b9e)) (q (w 0x3ec3d4831d0ab6 0x173e0fb85950f7a 0xc4a4eec0c70569 0x220a52dc5c70c4a) (w 0x7044c284db0082 0x155c25f877b14a6 0xfb428887631472 0x1ca429485450a82))) (q (q (w 0x17442f5835f02da 0x1af441985ff114a 0x9ec27986c10d72 0x1294211819c9107) (w 0xd7a211c27b07e6 0x20fc419819d02e6 0x108c2a286950d42 0x1b643d78557097e)) (q (w 0x123c245827b09e6 0x14a43de87b70b22 0x15ac3de87b71106 0x1ea40fb85951496) (w 0x287c2b58a2101f6 0x295c35e41738ad6 0x1e4c27985570b16 0x12fc0b983170b9e)))))))) (q (q (q (q (q (q (q (w 0x1ef429484fd0f72 0x108e0fb85950ad6 0x1a5421c89230fd9 0x674320883f072e) (w 0x12fc18f8321129e 0x129613d85570a52 0x19042e7c50d13dd 0x10e42a2839710de)) (q (w 0x122c24484a507e6 0x14a42ab827b0846 0x140c3dc8747097e 0x15ac279817309fa) (w 0x1edc36c87ab0f5e 0x1ea40fb85950f7a 0xd7a0b9ca4b01f6 0x2702211c31f04e2))) (q (q (w 0x7dc0b98a4b0b2a 0x76448287b8894b 0x1a86114822b03e6 0x11443848a05021d) (w 0x1d1c3b186a10082 0x9a413d82770f26 0x16442a28317063a 0x16fc3358867107e)) (q (w 0x12bc33b86710bd6 0x10761fc841c8ce3 0x28d2338c5290ce1 0x1ed443386a18a52) (w 0x25d4276486f8876 0x37c0738879098a 0x174435489070f26 0x1a8435f86bd0bde)))) (q (q (q (w 0x1b643d587af0a52 0x108c255845d0ab2 0x1ecc437862f0cd6 0x10ec22287090f6a) (w 0x19c41f983ef08a2 0x5c422887088ce3 0x1ef43db84a50ce2 0x292c07d87a90b2a)) (q (w 0x7dc0b985630946 0x19c64aa890c894b 0x1e4c29e814305a1 0x241c35484af01be) (w 0x1afc41985ef0ce6 0x15642948a350d82 0x1ed44d387b302e2 0x114421d84450e12))) (q (q (w 0x7dc2ca87bd0f6e 0x128c52580fb0f52 0xb420a1c4a502e6 0x225c3d6417386a2) (w 0x128e15981e1119e 0x1642252c43b0731 0xb4c18b80df10b2 0x21c425546a1859e)) (q (w 0x1ca4231863b0db3 0x1dec35082051402 0xb9c1fc87470f26 0x1ecc0b882eb05c2) (w 0x111438487b5134e 0x292c3db84510876 0x14a40a180fb0f52 0x7dc2ca87bd0aae))))) (q (q (q (q (w 0x1d8a3d5c56b0856 0x1c243bd84a312b2 0x9ec17582e5097e 0x140c27e87470f72) (w 0x14a40a180fb0f52 0x13cc0fb85950f7a 0x1aec48640fb8f56 0x1aec4f341438c2e)) (q (w 0x7de0f888550cd6 0x1ac2251c5390b19 0x259c1b3453990f6 0x1eae2cc85688d63) (w 0x26da07dc0fb0f75 0x14a448847bb89ea 0x227a42cc4f50aae 0x17a4336486f8876))) (q (q (w 0x21c627a84d88bd3 0x21ee296852710f1 0x852441c29b0b4d 0x1ac2482c4fb0382) (w 0x1ac60c381771342 0x121e246848710f1 0x169a246c5991089 0x21d2488c0a50162)) (q (w 0x2214255494f81a6 0xe5421248858b1e 0xb1c277895981be 0x3f24bac83d107e) (w 0x84408640fd82ba 0x7e40fa85aa82bb 0x7e62d1856c83eb 0xdb2108c5970ad1)))) (q (q (q (w 0x14222d5c5a30316 0x166446e836902a6 0x7e20a9c28f050e 0x1052284c5030896) (w 0x15442764985886e 0x12ba4d3c91703fa 0x1fa043c0870106 0x13b24dbc18702ee)) (q (w 0x45a128c25504a2 0x3cc16a425581e6 0x27062608a1685ab 0x135450783fb0815) (w 0x102c2a784d689ab 0x5760ae82c68817 0x28324f7c1d30565 0x244a500c5770afe))) (q (q (w 0x1ccc334414d829a 0x1cce18587ce8cd3 0x244e05b80ab0e29 0x2816002800f03dd) (w 0x1d4c3ab842d0ea9 0xb9416d8794942f 0x1d2416c8744943f 0xba438542d9943e)) (q (w 0xb9c3804a2185ca 0x45a510ca210e92 0x3fa011c1130046 0x154115415582aa) (w 0x8aa529c5031473 0x227a52bc50300ae 0x9dc3b04a5d8856 0x2986412877894bf)))))) (q (q (q (q (q (w 0xb42531c8c70f39 0xb743854a6581ee 0x10b438b4a678efa 0x2042534c7150e32) (w 0x201a535c433085e 0x29a453588090862 0x1c2c21787c894d3 0x10ac53481f90f8e)) (q (w 0x12fc27a84ec83f3 0x1f22536c86314d7 0x15b444887e10862 0xc9c16548918856) (w 0x1aec51a42cb853a 0x14a4535868914df 0x16e623185b894e3 0x1a2c539ca6500fd))) (q (q (w 0x298410282070696 0x1a421a5c03d05ce 0x8141a588cd01ee 0x1a2c17386908697) (w 0x29861738a6094eb 0x29de5308a670f29 0x81c01e834b00fd 0xb9c3e2434b94ee)) (q (w 0xacc1a58a798f0a 0x13c1138a530b32 0xd2e28182690456 0x1f4417382b30f21) (w 0x2684539866494f7 0xb743d38205040e 0x201453d82b30f22 0xf452988610696)))) (q (q (q (w 0x9a4115804f044e 0x2684539434b8a06 0x814103869d14e7 0x20043c782dd0f4a) (w 0x23041598a7b807a 0x13c1138a530a06 0x29f628182690456 0x29fe3e482e70f11)) (q (w 0xfe425f894d00d5 0xb9c14b87c70f9a 0xb9c3e74a818ab2 0x2a062728a809507) (w 0x12bc262853d09d9 0x16d433985d1092a 0x14a435f86bd110a 0x24341ae827f04e2))) (q (q (w 0x1e1c3c5877d0916 0x2a043bf86d10f06 0x21bc07d8a7f0ab2 0x3dc1688317068e) (w 0x81c03f8a75027a 0x7cc53b8a79040a 0x231c52e804f007a 0xd2c2b5844b073a)) (q (w 0x9a452982270456 0x4f6159850314fa 0x1c5a138c8e10f21 0x155c3dd434b90de) (w 0x297628e84e891c3 0x29d609e835b0e15 0x4f453a859f0e39 0x12aa09ec5030ace))))) (q (q (q (q (w 0x29b448645e98bd2 0x37c16981f30a52 0x122c0fbc1f7083e 0xd641ae855907f2) (w 0x1c2c38c842b0e2e 0x167c2ce856b10de 0x1c5443085030e3a 0x9dc3854a6d918e)) (q (w 0x764381871d0b3e 0x1c6a53ac13d10c2 0x1c0a536ca7514da 0x1c2c412827703aa) (w 0x12fc4384a758b3e 0x29f6247858e90e3 0x2a162ad832d0b8e 0x29b43838a750e39))) (q (q (w 0x1c2a536c13d10c2 0x1c7c281835b1446 0x22bc39e435b94da 0x76c417869d0c76) (w 0x1aa43c7865d039a 0x1e941fc848b05ba 0x208c40a880d1036 0x76c35a82b48c77)) (q (w 0x1f1a35aca77039a 0xf41144a6d85ce 0x2fc3954a758072 0xb8452f4a87856a) (w 0x2a263f0881a94bf 0x156435a85b90e55 0x167c47887950916 0x166431d46b587f2)))) (q (q (q (w 0x1ad43e4463b8f9e 0xffc544863b0b3e 0x112c21d8a5f0c77 0x754430835b0856) (w 0x1ad6281856b027a 0x1f1c52fc59f1019 0x1ad443088c71517 0x2a341708a62951b)) (q (w 0x1e9235ac35b0d6a 0x29dc2cf8a6385ba 0x222c1ad86b510c2 0xd6c35a886114c2) (w 0x298643787888d6b 0x15641fc81f70f19 0x10ac3c481d90916 0x21bc3c8878b0ebe))) (q (q (w 0xd641ae82770ad6 0x1e3c44585950b3a 0x7de46387870a06 0x29ba1acc86f14fd) (w 0x29be483835d90aa 0x10cc07c88150916 0x22944384a8d81be 0x1dd453585110d0e)) (q (w 0x1a740ef81d7103e 0xb440f981a9151a 0x14a42ab81b1059e 0x207c0ec8774951b) (w 0x7cc2e88a6b0606 0x15403582290d7a 0xc5c19a89a101f6 0x29d42ab8529151a))))))) (q (q (q (q (q (w 0x168c54488010a06 0x2a3e4638a8b0b3e 0x8862ac82210d41 0x29ba538c55914e1) (w 0x156424582d101be 0x4244f583a494df 0x19cc44d890706fa 0x1ae435f882f0bde)) (q (w 0x8845378317121a 0x15641fc84a50a52 0x1f844488a7f0916 0x2a3c3e7856b10de) (w 0x2a2c059850314ea 0x208a084c2e7118e 0x42447887cf0b32 0x26dc1b2410985ce))) (q (q (w 0x9a408481f68443 0x1ad4430835b027a 0x1f3413b877283ef 0x20540f98a7086b7) (w 0x20a45448823103e 0x20a61aa85990b3e 0x22463e382770ed9 0x29c429481f30d41)) (q (w 0x1dda44dc55d0916 0x1f3a4f5c7750b2a 0x27ac13b8a6f91e2 0x226e1fc889a951f) (w 0x2a463e482770edd 0x226c3f082770ee1 0x2a3c2c385a51522 0x29d4414835b1122)))) (q (q (q (w 0x774463886104d2 0x10ac437813d03aa 0x7dc35a856b0896 0x41c513413d8a06) (w 0x19b40f8882f120e 0x1a72083c4ab0cd6 0x1be405f80cf12da 0x41e231810683ef)) (q (w 0xacc15a81cd1455 0xae21adc727115e 0x41c1ad46b583b6 0x122c0b8842f05c2) (w 0x10bc0834a8f8ab2 0x1cea083c48b0ab2 0x226c548c667017e 0x7340ed81dd020e))) (q (q (w 0x41e21782b3056a 0x1cfa547c171151e 0x19943bb80bf061a 0xad40e681db03aa) (w 0x1dc2547ca8f0566 0x7340ea8909061a 0x227c22582b3056a 0x7343284a8f951e)) (q (w 0x62415a82b30056 0x2a560c487749527 0x7dc54bc30d0e79 0x159c2ca886f056a) (w 0x16543d28a950a06 0xb842818a8f0ace 0x22bc1868736951f 0x7340ea86750ede))))) (q (q (w 0x2a3c15a82b30056 0x13d44a54a8f90de 0x6c40ee880b097e 0xacc0ea876d0a52) (w 0x159c4068595101e 0x4f45478503118e 0x252e46087a4827b 0x16e2547c3271219)) (w 0x18ec15945b987f2 0x227c0fc8a8b0896 0x21bc28188c70ace 0x1f9827a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,1053962173398220933),(8,1053962173398220947),(9,1053962173398220963),(10,1008895386771816544),(17,972865490711134341),(20,8117522257819062239384),(24,10330573028833030774791),(35,1188963496839159812),(36,1188972292932182020),(44,756688309946753156),(46,584378428267149782079415623825),(49,9445872497405120061573),(53,25636626494),(67,12986944728738331500553),(71,4103509997918718048664726944687801635594027014),(75,7971868418978875625020946746196004),(77,1022564164152757960321387364371),(84,1135035204906491929),(102,14295670937),(110,4381525415372725074774249677324420),(117,10256632915856673923090),(118,10256777044239291965458),(125,1523770),(126,1004402782663532690),(127,963857191877664914),(128,963870386419851410),(131,30409761938180331797312828548900454425),(132,5213032408601013645906365844463641),(145,210015244263483),(158,6678482546587129552921),(159,12986944727638819987479),(161,1400689309610860606),(163,77380661222661496774066310),(165,129660762420795607546544150),(166,7600855791170697257094),(169,9408767325229861380230),(170,963855542610223250),(172,9445872497403776942124),(174,3456996641631095966555654758990648349246537748),(180,10367507070271575687200),(185,76773873933023404744753302),(186,105015508533415),(188,8301962670360853979270),(190,8301962670360853946502),(192,125906229469332),(196,12148121769),(200,1013416029299327112),(202,257522056795314166893839196185),(205,13209264942483874701353),(206,487303957775044284740388646570213633032198),(209,815243902067245096),(211,32039855021073394857205826),(241,1053962173263708200),(245,1026919682631073957),(248,3383639),(250,12961311734122568021084135179107221508),(251,623986464083504616639525224597),(252,6715430087281764409369),(257,815243894483910684),(261,95668787273890),(262,100067236438178),(264,17114603736),(265,12281438247),(267,107900466539568310081847304),(270,732891939054749633958316810245),(272,62266801009146552286158982),(279,11474127044566887727124),(295,815243895893352488),(296,13208400238713250390063),(298,7969817686545936883848),(299,128654404575399),(312,9371810779537410039833),(338,15385116036111570264083),(342,6004128081140543686442366439596053),(343,1720444884563247151),(347,31149413417770502959747519600333800067133905993734),(357,93696437024585678579875862),(358,12752183431),(362,855784545655709849),(364,864791195288018997),(394,1053962173263822902),(396,11474298200046774444057),(401,27717001278),(402,93696104717478324525588505),(406,118479416146543790589607942),(408,1582186424452580546205703156662278),(411,7600927858112328761478),(414,99517413359749),(421,92918933798936),(422,510089633756279616533794332806),(425,17181745367),(428,7084360465151898886169),(429,819754649325584412),(430,1544804498559213655),(439,89070240825411),(444,887298196832829572),(445,109412279795844),(449,1459221259950268420),(453,120960776315013),(457,1026937276964839556),(459,21878194247),(460,14362927238),(469,77378853383189980524052614),(473,15053020595190753755202),(475,923326993851793540),(480,986377388634980484),(481,1058434982672908420),(482,128657491853447),(483,12544182333624384331796),(484,202317119479856),(485,12544182333624451440660),(506,1513262256791060496),(507,123159329734800),(517,7221379650771543236786418746949652),(523,14295793812),(526,103367511432038939215175750),(529,11806488200064675471392),(540,35667370430756019440762928),(547,16979796094),(553,16980287681),(554,15237582615369187237914),(559,71284232806784039183714656296160665620),(562,11400479683159368474649),(575,1135030266232471708),(577,693275741697817789794676277265),(579,17614238573116594006839822204813836294),(582,140202028310681),(586,123314344747336099095494722),(587,2097381),(588,1008928926708973726),(589,1144037465621479582),(590,13134568224772870971428),(593,14093884494343395852337),(594,14564253830),(602,9482567811772752035991),(604,765076263939606970228950638612),(605,1603340847750225961),(609,15385116037760636379171),(611,29924234800717893378031620),(618,31058125321383706399000244610833897980857164021764),(622,1720444884563222575),(642,138551350485045),(643,15385080012813586153514),(644,15101075625),(649,21542985790),(665,16040935598),(668,19607897943394122334570776875350802452),(682,1945619916787433522),(695,139103792013528),(700,1612344196633911337),(717,4685765762786624143392),(723,14499438098204019703812),(724,14647012050793696116740),(725,123708011577501),(726,693275741697817784297118154772),(727,14794766178158820032578),(728,14610172612439680614406),(729,15089733908562725355524),(730,15089787958356128956422),(731,16979574869),(732,2393564522011522253559765085167641),(733,3481897),(734,3514709),(735,3547417),(737,3252489),(738,14351918195407746891782),(739,14462598659850004201478),(740,1878065922376876082),(741,14794640053176776130566),(742,1896080320886358066),(743,14610312254268725903426),(744,3481959),(745,2662679),(746,1724210334306181784301373176725508),(747,3252503),(751,3449113),(753,3514649),(754,15101239489),(755,3219739),(756,240188780772721990180549165076),(757,3481969),(758,95668787273893),(759,3514711),(761,14093884494344469569567),(764,3449129),(765,2109509264084285687177835008262164),(767,3547433),(768,15369412781),(769,1582186420220897410657437207363590),(771,3285297),(773,3416373),(776,3547445),(777,19607897928538539447156311339269521416),(779,3449143),(781,93091014604860055328292869),(782,3547447),(784,3416379),(786,3219773),(789,34897455101274887546878067786901735213978574200838),(790,113810326306948),(796,1445725307293909054),(798,17181253785),(800,3252551),(802,3456776132010745021351053678364112711363723268),(803,14610298737421724516418),(804,104465886945443),(805,2941225),(808,6678496062888065990684),(809,3449173),(811,1482773),(813,7010605014608906477714),(815,1044931881915957401),(816,756693807639068712),(818,1144003375592931454),(819,1026909785281298532),(820,1053962173263609884),(824,14094136713517801939031),(825,3514721),(826,963859390498111574),(829,64079820704596833462296708),(830,3449189),(831,3481957),(832,30409133057207596911991481603058958368),(834,96717644530288697490612249),(836,3449191),(837,810737003167514676),(840,864780198695960640),(841,819744202422255670),(845,729666712316706840),(846,138549337931908),(847,13577299091390623776813),(848,3712091991949047133647127209238610),(849,1860051523867394098),(850,12215214247),(851,954852191243370580),(852,12617996332616766644249),(853,574471886044236157014057746564),(854,254443782487278882599412736104065745586019662980874256),(855,1053962173800874068),(856,633887566915092320453106311302),(857,510089633756239082487679156358),(858,99517144924293),(859,510089633756252594936701231238),(868,14647012061241271173124),(871,1876183),(876,12581116359116990382112),(877,1026915276597567525),(880,981897982156169379),(881,869299193298362528),(883,93696436772382450179784742),(884,119311239397460),(888,567041524839882434775293927488),(889,564532698138107373520033136656),(903,210015244697679),(919,2048741263435771121737145893683208),(921,138551350435869),(933,99517413433477),(934,21103644608692609047026881621257224198),(947,1603338648726904873),(960,824251101994041494),(971,32644723624129695970598953),(981,17114529985),(982,837758600931737658),(989,1612358493506674726),(992,495451488039313449),(1002,732891937394475107832152924165),(1004,9445872497404179644460),(1006,13208400240362920886342),(1008,141304223498304),(1009,1531274456747122755),(1010,14496301120),(1012,1900759),(1014,2150175605558518093897894350536710),(1042,810731500172943415),(1043,1612345847780401199),(1044,5213143836504135406537924597186694),(1045,13577290084191100739601),(1046,2150158270771006118228631549427716),(1047,3416405),(1048,2072702),(1049,3547457),(1050,2109620692288900960889202582781972),(1051,105564995911839),(1052,1026915284316102803),(1053,8707786535833684967581),(1054,3383607),(1055,3383655),(1056,2941285),(1057,9445872497405522714708),(1058,17181614233),(1059,71335257271255916770336908),(1060,954852741670437013),(1061,886458763938104511956177436694),(1062,23575750763100529028571140),(1063,2629913),(1064,2793781),(1065,14295670931),(1066,3449175),(1067,3137879),(1068,196821105025094),(1069,314466089639624967374240104473),(1070,1724939137671037008),(1071,106390158035981836896362528),(1072,2097321),(1073,3137895),(1074,56830784658965454775324308222159282201),(1075,3383679),(1076,106389051217824416216391709),(1077,129757741392036),(1078,28186763326),(1079,1761449),(1080,195720318328868),(1081,11843246595068828188704),(1082,1013428677709635732),(1083,7896030713549163741318),(1084,2150158270771006118235229424582662),(1085,2576140869556192473976841217114118),(1086,14093884494344268242999),(1087,1044931881915932808),(1088,2548009),(1089,118779396986073866154590212),(1090,314472436869256960633098190880),(1091,959366236701114504),(1092,141300197654580),(1093,141299324289076),(1094,17181745368),(1095,954858789118541908),(1096,954868685662224433),(1097,16980443361),(1098,1876184),(1099,12147957907),(1100,1876121),(1101,55313042175280901553578069),(1102,70126110225840184721735812),(1103,1769641),(1104,1384601),(1105,12148088995),(1106,3416421),(1107,3023205),(1108,77378853383189980255592582),(1109,139103791751321),(1110,127557846032520),(1111,12147990675),(1112,7600882805620897611910),(1113,927846538478362758),(1114,869295345141883030),(1115,2941237),(1116,139101912596532),(1117,100616589557910),(1118,15975132598552018321428),(1119,127558718496932),(1120,16980443329),(1121,106114214723608),(1122,1900757),(1123,1745065),(1124,1607845547359404080),(1125,139103792013465),(1126,140200014766230),(1127,12148121763),(1128,16980312257),(1129,138550008356917),(1130,12544763297975442276372),(1131,140204712984792),(1132,954862637275086994),(1133,106115422937238),(1134,9408767325230800699526),(1135,102266124640309),(1136,196821105025062),(1137,1900769),(1138,1843369),(1139,24093122622),(1140,62266210636771150550663302),(1141,1532030),(1142,1139529467276009620),(1143,1139529467276009625),(1144,141304223744064),(1145,864790644794064940),(1146,139098421936152),(1147,98966247579672),(1148,16980123817),(1149,1657394489109315664),(1150,129757943210197),(1151,8560149534498828394632),(1152,11437553315291949621270),(1153,1720444882952634419),(1154,89464237146016167670128678),(1155,103367511432038939215175702),(1156,8264956585624875040796),(1157,64683951573016868994351255),(1158,1720444883154165822),(1159,120960776315085),(1160,118780098020886115820675078),(1161,954846687443263509),(1162,89464237146017267181756452),(1163,11437260579666835947561),(1164,118209782268057),(1165,119859250946199),(1166,120960709206212),(1167,120960709206221),(1168,8707786537483153735837),(1169,13577375654233758277680),(1170,102761941677051505598177305),(1171,118210252169369),(1172,139104060408001),(1173,17181712537),(1174,15839568036),(1175,17181745377),(1176,16980386008),(1177,17181630617),(1178,12282282047),(1179,17181745321),(1180,16980385945),(1181,2097305),(1182,2097367),(1183,7221379649562506678158901750562836),(1184,100616589582486),(1185,107602810480749305265569828),(1186,2097377),(1187,693275741587177865995402526740),(1188,995408229403304106),(1189,127556302323766),(1190,1724943535046279218),(1191,1013428677709832349),(1192,118209782268051),(1193,1157564759190519904),(1194,12282150975),(1195,15369412777),(1196,118761684787223),(1197,14295670941),(1198,15839568068),(1199,15839568077),(1200,16980418765),(1201,15369732309),(1202,17181712597),(1203,7600927850414807957638),(1204,17181769943),(1205,93694961032856553415655449),(1206,64684283618911595967692934),(1207,89466672332408328712167432),(1208,17181712599),(1209,6896781864114308599321605406228500),(1210,68625776815220554741226912745613836326),(1211,11363446581224343371796),(1212,93091014604861155041419284),(1213,1582191373794443236556237485244420),(1214,16911966267),(1215,108864805871769),(1216,93696104703966975753502742),(1217,454894352381354025),(1218,120960709206164),(1219,1144052858851360960),(1220,8006589573104699326596),(1221,1153027620231028905),(1222,1144031965311123575),(1223,139650191573111),(1224,6899875012220888047756),(1225,118761685434463),(1226,118761684983831),(1227,837765198806908986),(1228,7969961814378463568008),(1229,7600927850414539522182),(1230,1026913077574344741),(1231,1044953874764980293),(1232,7600927858112060326022),(1233,12544200349672563974164),(1234,6383294111765882896529),(1235,7261870196599025378279780038139945),(1236,11437260579666835972137),(1237,1053962173263904832),(1238,1144019321196298385),(1239,8707908163811694452905),(1240,118210252169375),(1241,118210252169363),(1242,13208400242012188352550),(1243,7600927848764735201414),(1244,19608019702233996458672799008914849812),(1245,139101912367128),(1246,25637150847),(1247,1008892082800304153),(1248,2048768509300306193827614299308036),(1249,3023169),(1250,7748791630851305666718559866585121),(1251,2109524120271635952903890521079844),(1252,571989592027619369),(1253,963857191877664917),(1254,36264825269981265361741495143346520082626266578948),(1255,19608080564318087995829644182501376020),(1256,12544222869320035377172),(1257,810742495289237556),(1258,1482789),(1259,15385021453372368330777),(1260,140750373961792),(1261,14093884482798926438459),(1262,12147990681),(1263,12544200349672429223955),(1264,9297974259800998125717),(1265,963870936712544405),(1266,1603340298196131876),(1267,7748752016769568874162902570246176),(1268,1445725306757038142),(1269,141298787926060),(1270,25636626526),(1271,15369412771),(1272,125908578640020),(1273,7822230224806176006290),(1274,138550613172381),(1275,12986944728738332057677),(1276,1585320401054588960),(1277,7464659626082869524201589289902121),(1278,106389051217826065685323808),(1279,6678451024144356253720),(1280,15705145531),(1281,105564659392553),(1282,1026919682362613907),(1283,17114833112),(1284,12281241623),(1285,139101912694848),(1286,138554170360012),(1287,31058125321384038766863754439154514044222273798148),(1288,532376483693722668607133188230),(1289,14093884494345341984823),(1290,2097365),(1291,8265105231901643972648),(1292,7822234727856383107156),(1293,693273020434064473370916978693),(1294,12544182333623511449619),(1295,864791187838902313),(1296,864783497632882741),(1297,17114661057),(1298,38386973832960382882734105),(1299,12544200349122673451028),(1300,864791187838803993),(1301,55012803243485373355442204),(1302,15369773249),(1303,1876193),(1304,2072687),(1305,38386973832960382815510553),(1306,1720444884026662999),(1307,954862638415978580),(1308,1044931881915941009),(1309,2892057),(1310,38387748699821211369848912),(1311,14499438109751106387972),(1312,14456936645532034035208933836733857796),(1313,2941239),(1314,17114833128),(1315,693275741697817783197606526996),(1316,314472436905979291651161792534),(1317,2072801),(1318,1391677162620862514),(1319,139103322153113),(1320,16980304065),(1321,96768365985937),(1322,1153027618821611665),(1323,96768365985945),(1324,16980123801),(1325,1582171565847120350799612606545926),(1326,9335097462317819207844),(1327,141301472829524),(1328,98967388602420),(1329,1135007165481132057),(1330,104465886863507),(1331,7084360455804573655095),(1332,1008923978503487577),(1333,1612353545167478822),(1334,7822284224564619026457),(1335,141300130103360),(1336,572012684523528230),(1337,62266800977620253570891910),(1338,127555161366663),(1339,7084369478402896764953),(1340,932350688062021657),(1341,5111645119383282737956356543160345),(1342,14093884494344469594143),(1343,7896071253637961555993),(1344,2587175035046681765692219758549202008239677465),(1345,1135012663039270937),(1346,7951650389208442629143131976761350),(1347,864790644122976284),(1348,141302277341248),(1349,141301471936576),(1350,5111637692649741381369131577286681),(1351,14093884482798926389303),(1352,68915450169053607925415964),(1353,99517144072220),(1355,138548934615085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2461467,get4 s2461467 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2461467 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc231dc0cf0d69 0x228c00a46b58312 0x1f3a54ac8af0c76 0x208a54cc7d1148a) (w 0xad254dca231182 0x2c41441f783ee 0x255c0ed81f701b2 0x231c43782b3056a)) (q (w 0x23042b5844b0ace 0x1a420fbc50303f2 0x7340ed816b150e 0x1f1c3e582b3020e) (w 0x4f443781f70f92 0x7e42b5844b118e 0x288c41141078a06 0x159c08388f11532))) (q (q (w 0x1c72083c503027a 0x4f628185670b2a 0x118c2f441f7820e 0x1c2c1fc81f982da) (w 0x231c460871514d2 0x28c45189ff0dfe 0x224c38c848b056a 0x140c0fb871f0e3a)) (q (w 0x41e43781070e2e 0x7de41288c314cd 0x19c438b45e9820e 0x241c38380df0d9e) (w 0x15640f888670bd2 0x4f438f87170916 0x1b3c4638a690e2a 0x174c07545e9893e)))) (q (q (q (w 0x4fc05c80a70706 0x1722075c409080e 0x2e405382a9098e 0x13940ec8702827f) (w 0x4fc46a837d0612 0x17bc48380eb08ba 0x1c4451a86b90d7e 0x15ac2ac84c90d86)) (q (w 0x127c53489f707f2 0x122c46387150e0a 0x1c2c41286cf0e2e 0x1c7c29481071182) (w 0x19ac38e8503027a 0xaba075c5e90c9e 0x28d209fc557063e 0x1c1a154c5c90d72))) (q (q (w 0x226a0fbc10703ee 0x127c437871714d2 0x7dc38d88c70e2a 0x3ae09e871f01d6) (w 0x140c07588e30e31 0x1e3417387cc81d7 0x1acc2be8234827b 0x8141108289051e)) (q (w 0x7de19a82cf040e 0x1f2c110c8c11035 0x140c472878b05ce 0x1e1a184c0eb020e) (w 0x2840aa438394da 0x29ec0848a528143 0x55628188c10f1e 0xd940a780ff000a))))) (q (q (q (q (w 0xbec2be82350512 0x81410380eb020e 0xcd416880a1059e 0xa3c52940ff90c2) (w 0x2304400807f151a 0xb3c103803d0a06 0x3fc4d8880d066a 0x2304463830901d6)) (q (w 0x3fe07d83350a06 0x19d211ac8c71019 0xc0c3ba45d390de 0x140c46082890f1e) (w 0x19c6084878e8bd3 0x1ace281804f0456 0x23040aa8671044d 0x3fc2f486b30a06))) (q (q (w 0x3ac08385031182 0x3dc4aa40ff90c2 0x13c1ce86911502 0x8ac103820500fe) (w 0xb9c084822714a6 0x15ac53a8a79118e 0x3de4378a7f0a06 0xe745358a5d0f19)) (q (w 0x556113822b03e6 0x76409ec89b0279 0xbfc294875f02aa 0x1e3c4ed86bd0ba2) (w 0x29fc2ac80f70efa 0x10cc281886f0ad6 0x5562bb878e81ef 0x13c348834714c9)))) (q (q (q (w 0x8ac103820500fe 0xb9c084822714a6 0x140c53a8a7902aa 0x1a8a07bc0f701f6) (w 0xdf42724109897e 0x1ae410f882f124a 0x10cc2948a350d42 0x29fc1fc848b0ab2)) (q (w 0x140c4378a7f027a 0x231c1c180f70866 0x3ac184886101fe 0x10cc44d413d820e) (w 0xc2446380ff0706 0xe92102c10701d6 0x22e2027c04f071a 0x1a8210fc3a5070e))) (q (q (w 0x12bc1f6821f0446 0x14a451a86bf0ce6 0x1e3c102878d0732 0x106c2ac848b07f2) (w 0xe0c07b84330a06 0x5c43698861118e 0x41c07f813d0efa 0x3fc1ac80eb0612)) (q (w 0x1e3a07bc0eb020e 0x3dc53b85031182 0x252a07fc0eb020e 0x29dc07f82dd0a06) (w 0x3de075810701ee 0x1f3a07fc1070f1d 0x3fc17388610b32 0x3fe07b882301d6)))))) (q (q (q (q (q (w 0x23042b3859504e1 0x41c07580f701fe 0x75c11540eb8a06 0xec01e82d281ef) (w 0x41e541878e81ff 0xdb41b38341136d 0x1cec0678a90827b 0x87e42084ea840b)) (q (w 0xb3a111ca630e39 0x10a2115c2d302b6 0x3c4b640f981f2 0xb74174874484e3) (w 0x1de417187428613 0xa1c4db43098612 0xc221acc36706d2 0x22a2184c10301d6))) (q (q (w 0x144443843838b3e 0x40c075439d838a 0x1d4c44d87548853 0x15a421584450876) (w 0x40c510875b0b3e 0x23043ad45e985d2 0x28842f4875909fa 0x15a22f4c2e90206)) (q (w 0x17a43a182eb1116 0x1e32338c4290612 0x222c2b384fd1136 0x111421d87870f12) (w 0x1d0c17586710856 0xc2618484290bd2 0xb3a2f4c0a105a1 0x21da338c207068a)))) (q (q (q (w 0x229c47d46a181fe 0x1352359c511073a 0x12240d344d58372 0xcd416741a78916) (w 0x20a61478a38904b 0x208a420c63306bd 0x40408b48778b6e 0x42a080c06f00a2)) (q (w 0x10c4523484f909e 0x28c08a48b981d2 0x45a461c0df0082 0x18742aa48d5813a) (w 0x8bc16348e392d6 0x852117c2950166 0x1f724a5c4f904f6 0x1f7632183b3072e))) (q (q (w 0x1f720d6c1ad0415 0x1f761fd83fd0b66 0x12921ccc03f0731 0x15f450044a5807e) (w 0x25b606389fe92ab 0xb2a4edc0d31431 0x140402742cb8ab6 0x26e150809a809f)) (q (w 0x9c24bcc2db12f1 0x3fc4584271801a 0x27fe10780289163 0x29ca2eac0330ba9) (w 0xf840d34a018016 0x8be16e822e834f 0x1d32355c8ad0d55 0xcc520474d87c2))))) (q (q (q (q (w 0x28e62ad8a489433 0x21924d3c55f134d 0xd40fa48658ac2 0x121e1f0848683eb) (w 0x1fb229cc2dd0a71 0xf8c43d47ed87ba 0x16e621985b890f7 0x19124fdc4fb13f5)) (q (w 0xb8c0ae464585c6 0x18ae387862a82bb 0x26a15bc2e3056d 0xdd42ea409b814a) (w 0x69e1b981a686eb 0x1bc21b9c5610b71 0x10b444d45b983ba 0xade27c82b68bab))) (q (q (w 0x7f44bc88b709dd 0x1a0a378c4bf0abe 0x13dc378470f8c3a 0x226e48189168de3) (w 0x1a7245bc57b01f5 0x1a72520c1cf03c2 0x292645788a30c76 0x172e2e585d901d9)) (q (w 0x1a4a2ecc2310489 0x25ca349c0bf039e 0x1140874a53905e 0x162a532c16f14c7) (w 0x1e92533c58f04b6 0x14a44644a6d8ae2 0x29b43d3894314e7 0x1d8428882750362)))) (q (q (q (w 0x13ec15980cf0d26 0x27bc3d1835b0e8a 0x4ac45782b51456 0x162c29a84a886b7) (w 0x2944ef45358912 0x250e05984088d27 0x2cc30d84d50561 0x11a423a831489ab)) (q (w 0x1b9e19386e693bf 0x28ae3e885970f95 0x29b61c284770825 0x1c3e14a870f122d) (w 0x29d627c84f50eb1 0x29b62bf8a6d0dc1 0x4a53bc51f0025 0x1b8253cc5210a32))) (q (q (w 0x1c72370c57f00c2 0xa544b54a7b82e2 0x145e28b8a7694ff 0x1d5a53bca7b06bd) (w 0x9ec3a14a7b84f6 0x2a0e22182109503 0x2a1e0e885170495 0x29b2546c3990745)) (q (w 0xa2c4744a6d888a 0x6ba474c00d1322 0x26a20d7c21503e6 0xd7a440c9151102) (w 0x27163198699138a 0x2206172831d1101 0x2a462bd83231045 0x129c22882ad12e5))))))) (q (q (q (q (q (q (w 0x116c239881b14ee 0xb941af816107b2 0x15141be83ed0f1e 0x193c33c869509b6) (w 0x2a442fa86090c5e 0x12fc27d8a6d101a 0x1f3c2bd88230a52 0x73c0e5875b0d6e)) (q (w 0x9241348a87103e 0x1b8412589550362 0x24d4006857f0466 0x15ec41188810f4a) (w 0x207c3c7875b0f9e 0x72c13486b70aee 0x9240d881a9039e 0x8cc3708a870496))) (q (q (w 0x12ea0e5c00d0afe 0xb940d785f7114a 0x6be27d82330382 0x207c0d782b30f1d) (w 0x4da0d7c7cf04d2 0xbec459895507a6 0x6bc3ad88e90242 0x29e428586b70482)) (q (w 0x8cc3708a870396 0x24ea0d7c00d0afe 0x29cc25d42418b4a 0x15ec41182ad89f6) (w 0x207c28587cf04f6 0x1e3c4c8875b150e 0x1b840d78245039e 0x15fc0e58a790466)))) (q (q (q (w 0x183433f84ba87a7 0x1e9438e80b312f2 0xc5c38784ba87b3 0x142c1ec818306ca) (w 0xf4c41287a505b6 0x1d6c0d481cf0f1e 0x207c0d78991048a 0x2a1c0e58a79101a)) (q (w 0x29b42bf82330dc2 0x1df416f8778835f 0x15643c443d3943e 0xb242a682c087b3) (w 0xb2653988708583 0x2052253c1450215 0x13d446446b790de 0x2182370c511073a))) (q (q (w 0x9dc370470f8b2a 0xa8407082c69103 0xb4c04e862c81c3 0x22b602b88ac9193) (w 0x26a2474c33f0b25 0xb6c10c493585b6 0x23143f84a1f8382 0xfa41f588e894db)) (q (w 0x73c0f0862c91d3 0x1b9e14e86e68c5b 0x16c2539c1fd0581 0xd3a023c0470b86) (w 0xfa41f585930af6 0xd3e402807d00f6 0x15121f5c95501f5 0xbf41f545459386))))) (q (q (q (q (w 0x15c440045c3876a 0x25143fc49c3900a 0x216e14a885a950f 0x1fd2548c57701f5) (w 0x242c46d4a99921a 0x2a7603e807b104a 0x1ff43f884d50975 0x23042b484fd088a)) (q (w 0x1f143e986e507b6 0x1ec414b88010b86 0x184441788a5153a 0x1e6c54c86c10d72) (w 0x170c3e2820f10b6 0x1fe421881031386 0x1ff23d8c7f5128a 0x24ec38947d38baa))) (q (q (w 0x15a421d87b110b7 0xb4448582ce8f63 0x40c20d807d00f6 0x242e3d88317041e) (w 0x242c54cc43b0fe9 0x2cc309490b8ad2 0x10ac22281fd0fe2 0x156c54c80e9052a)) (q (w 0x6ec18846138f36 0x2cc1b984b912ee 0x11143fa87f10916 0x11419686250876) (w 0xc9c37283db0c26 0x112c3fc43118f36 0x170c2b4890b0622 0xc4642d87b11386)))) (q (q (q (w 0xc4618882e910b5 0x12e627e87d30fe1 0x170e2b48567088a 0x1f1417584510e25) (w 0x15a42e1880511d2 0xae22e1c5691532 0xb8c42d4613818e 0x170e54385c30f36)) (q (w 0x10ec22284b90fe9 0x159c4a287f90973 0x189647488050ad2 0x270c1da8a3307d5) (w 0x1e6c2b4843b0fea 0x1fe449d87130c4a 0x289a3d8c96507d7 0x58422d84bf056e))) (q (q (w 0x24bc25e84b70ffa 0xf6c1f283e90896 0x10bc312879b0dca 0x2b41f589710fea) (w 0x24ec38987b10fe2 0xa4431682b2856f 0xadc33485ab115e 0x1cc1df83b507d6)) (q (w 0x1e1410783bd00fa 0x12e44e140738622 0xa462b389450ff2 0x18bc41e81f110c9) (w 0xc7422887130d0a 0xa443cd834f0916 0x1cc3e2827b0b86 0x25143fc893d0fea)))))) (q (q (q (q (q (w 0x32c15c40738ad2 0x1cc2cf88008523 0xc4610588c8856f 0x1a241a7c6bb1389) (w 0x14a430087fd14d6 0xc742ad84f903fa 0x1f1413d879b05be 0x20142ce87f9056e)) (q (w 0xf6e03988010b2a 0x19a41fc848b03f1 0x2fc3f887f514d2 0x28c06180f9017a) (w 0xf6c15982b50c5a 0x16742ca87f9100a 0xefc1f483b51002 0x1f1403983e7077a))) (q (q (w 0x15dc1a840f9856e 0xac0f681a9059e 0x1f403d82b3056a 0x1e6c16f879683f3) (w 0x83c3fe851103f2 0x1dac15b87c504f6 0x3e6039859501f2 0x1e6c16f89c91521)) (q (w 0x165440282b70f8a 0x79c18841f980e6 0x7e415989ef056a 0x2004107807d01f2) (w 0x79e227889481f3 0x1e140fcc2fd1521 0x1cc2cf87c501f2 0x219c4f640739002)))) (q (q (q (w 0xade0c1836481f3 0xb1a188c1fd0f75 0xfc42a341f583ea 0x1cc0c08750876b) (w 0x1ce03987508303 0x600085f10391 0x21320e4c86f00e5 0x62429143bd8036)) (q (w 0xf6e2818072877f 0xd7a1f2c8011182 0x7243fa43e78a8a 0x140c22888ac8393) (w 0x215c48643e980e6 0xfae245831d0d52 0x107c06f857702e5 0x1ec48686bf0bde))) (q (q (w 0x122c2c3880100fa 0xfac3cd842d07f2 0x1f140e483e90e26 0x1e1203ec9c307ca) (w 0x272c4dc81810166 0x175416887fd01be 0x122c20d807b062e 0x10b41fc817101d6)) (q (w 0x1c4c1f5879b00e6 0xf943e281c907d2 0x140c536807d1386 0x224c400407380e6) (w 0x1ce03987f907b6 0x1ce03985571385 0x11e423484750cd1 0x11dc2358a0c80f7))))) (q (q (q (q (w 0x3b203ec80d0e7a 0xb42076c5d70132 0xdf441a417386c6 0x15344c284130146) (w 0x20520c0c4370a92 0xb9c4a341c98ab2 0xc1407d43db8166 0x1cf21f4c72b07cb)) (q (w 0x141407d43eb8e66 0x10be46987ce87e3 0x4cc09d84590251 0x15c42bd83f088b3) (w 0x5e60398178896f 0xcda03fc07300fd 0x1cc0be433780e6 0x12e603988b082fb))) (q (q (w 0x22ca282c07311b9 0x1cc4d0452380e6 0xd36039834c8a8b 0x259a009c0730025) (w 0x1cc031454d80e6 0x46039801080c7 0xeaa004c0730011 0x1cc50843ab80e6)) (q (w 0x51e03981468b57 0x54a2e1c073136d 0x1cc358415380e6 0x17c603988a88baf) (w 0x7da312c0731401 0x1cc1c141f780e6 0xd6603983588707 0x6ba0a6c0730299)))) (q (q (q (w 0x1cc0e541af80e6 0x4f6039813c8397 0x29e228bc0730a2d 0x1cc4cd462d80e6) (w 0x3f607e842080e7 0x19a64ce86db0e81 0x2042358c55d1029 0x11d44d546db8aba)) (q (w 0x10ec22586da8dcb 0x203c2ca880c8db7 0x1cfc23c81808e27 0x7042ae830b102e) (w 0x208c41082e911e2 0x1f2399c5570eba 0x20541f881810afa 0x207c185855d0382))) (q (q (w 0x16643e7875b020e 0x13cc27e87330b2a 0x155c1538713118a 0x6062ab8876820f) (w 0x41c0c08599096d 0x16542cb881a820f 0x1cce4a988228b2f 0x157440b47518b2e)) (q (w 0x168c2cc881c8ed7 0x1e6e46381068f0b 0x6042ca855d0d6d 0x155c3cd8713020e) (w 0x6063c28a2a820f 0x1d723c2c5571061 0x10ec358479b8a06 0x41e3c281070ad2)))))))) (q (q (q (q (q (q (q (w 0x28822ebc5d70755 0xbf43a346b181d6 0x4400983788e8f 0xe441c787b1878a) (w 0x7a600481e8871f 0x4400480130029 0x53c04681988723 0x1f209ac1350272)) (q (w 0x209203dc3ff00f6 0x1ca201ec1f7007a 0x1f61f4830b05fa 0x1daa0fbc5570e3d) (w 0x1e142d243e98aae 0x7de08381f68e53 0x15a40fb843f07d1 0x156438b41f78e52))) (q (q (w 0x25c4498844f0e3e 0x10fe0fb81070b3a 0x1a72394c1070e39 0x3d408980230176) (w 0x15640c281af102a 0x208c1f883eb085e 0x7dc21f8729089e 0x156c2ac879e8047)) (q (w 0x155c4c74185931a 0x14c03f40238046 0x10fe2ae871683ef 0x25a20cbc071032d) (w 0x12dc01147298a06 0x4400986668047 0x4434d44b78012 0x7260e488228ed7)))) (q (q (q (w 0x1e1640e85591021 0x16642cf85571045 0x24f421f40238046 0x8e011893b020e) (w 0x41e0c6817b00fd 0x1daa21fc0f31199 0x1e423b5c0090026 0x201a1ecc02307b2)) (q (w 0x23b23ddc80f0ab2 0x31434e47c581a6 0x215c48340bb8176 0x1d0a062c48b121a) (w 0x274c3bd47478e8e 0x122c20e47d391be 0x118c05b89a28fe3 0x164424588148feb))) (q (q (w 0x1ff60f080148ff3 0x200622c81570265 0x20163af830d0e49 0x2c09289a500fd) (w 0x7de01c81f6906b 0x1d32131c2630359 0x4fe2c6813f0a5e 0x14be0e681db0d4d)) (q (w 0x216e18082fd0e49 0x65e0a8819706a1 0x3721a8c48913f9 0xd1c03f81f70566) (w 0x3c00382090352 0x3fc45d82d305a2 0x11a437240dd81ea 0xd1e07a84248413))))) (q (q (q (q (w 0x58417e8a810b35 0x3ec1cd831b022e 0x15ac07a80dd068e 0x175427e878c88d3) (w 0xbf43c386e58f12 0x175439d489381f6 0x15ac2bb88929153 0x174442c446988d2)) (q (w 0x13f435e878d1127 0xd1c07d83950246 0x1e1c372856b01ba 0x11442b5846905ca) (w 0x1af4449875888d3 0x3ec1ca812309fa 0x1b962b580dd068e 0x1d5427e85d50eb1))) (q (q (w 0x11a43a9856b0dca 0x11a6228898708a2 0x216a372c5bd0d7d 0x11442bb80fb11de) (w 0x15dc3a3485b88d2 0x211442d85a48e8f 0x13f43e6446988d2 0x15ac06e87c90baa)) (q (w 0x37623484510f8e 0x1a2435d899313d9 0x3d41a3839510b2 0x1f241fc82a890b7) (w 0x13f43e684bf10b6 0xa5c228856b0a52 0x1df43e380dd0f52 0x23bc03e40dd88d2)))) (q (q (q (w 0x114406e877d0aee 0x211206ec24108d2 0xc0439b42a98b4a 0xe6c0cb811688d3) (w 0x15ac07a834705a2 0xd1e4548734832f 0xd1a1cdc42d10d1 0x13f40cb84690602)) (q (w 0x27742b5857701f6 0x1f221a3c45101ba 0x65c234c7cd0baa 0x15dc1a387c709fa) (w 0x3742b589dd019a 0x11442b485a508a2 0xbf42bb87b681bb 0x3743e581978f16))) (q (q (w 0x15dc18087b6868f 0xd1c4ee87b78e72 0x37612080dd0f96 0x3721a3c5291101) (w 0x203a06ec451113e 0x6b242dc0dd10ee 0x111c4c341ad8462 0x1e4a06ec45101ba)) (q (w 0x226a223c31d0636 0x136a3c9c83d10ce 0x14a42c848698702 0x21a60e188689103) (w 0x224e44e802f074d 0x26d21cdc48b0735 0x15dc223489b83fa 0x7e44ee8778888f)))))) (q (q (q (q (q (w 0x37439380dd0f4a 0x18742e8819a9153 0x14a42c886c10d7a 0x185c1a748ad863a) (w 0xc744d4852909f2 0x66a1a7c27b05be 0x21b20cdc31d11ce 0xc740cd86178c2e)) (q (w 0x269a436c8a90337 0x13e4035861710c6 0x32c19e48638a52 0x14a44f4835e9153) (w 0xc0454848b184f6 0x4fa459c451130e 0x18bc1f983ef10ce 0x14a413d835f07ce))) (q (q (w 0x21b6459886c827f 0x21b4459c2a70e8d 0x101c4cf87f09193 0x1ae435f882f0bde) (w 0xfe425483ed0b1e 0x23244ee874287db 0x16323f8c86d0e42 0x1fc44c348c990f6)) (q (w 0x5b444247f188a2 0x6c443848cd88c6 0x5b41af853b0566 0x52c08d8a908a77) (w 0x209c1f982bd0b6a 0x29ac1cb86430a76 0x19cc2e884ad10b2 0x1afc35e8833114a)))) (q (q (q (w 0x12fc2c886c10d72 0x1b3c27987590a52 0x233450b842d0ad6 0x5b418e86cb0e9e) (w 0x108208dc75308c6 0x1af42e88859072a 0x1d54367875900d6 0xc7408d84850916)) (q (w 0x1fc41858743130e 0x114406e886d0e8a 0x52e43187948237 0x46c06e82d90e92) (w 0xaf44ee877c857b 0x1f3215ec11b0e56 0x1af42e886cf0622 0x13f41f642d98b1e))) (q (q (w 0x19cc2e883110f9a 0x118c48686bf0d7a 0x1e5416c87c9085a 0xe5427842d981ba) (w 0x1af406f85d1084e 0x14a430b806b0596 0x13cc3d4848503fa 0x122c3e4856b0aee)) (q (w 0x1e5422882bd05b2 0x46c3e3874901ba 0xe3427442418482 0xb2e2bb87a8857b) (w 0x3743ca82d9864e 0x11444c3811b0482 0x23bc18587268237 0x374228811b069e))))) (q (q (q (q (w 0x5b4540835e8483 0x2654539430b8e4a 0xc2c317883d0f26 0x3741208779063a) (w 0xf4c08d845111de 0x90608d80dd019a 0x122c06688ad0ef1 0x3740fc80cd0f12)) (q (w 0x1d0a120c2410236 0x90408d88b3019a 0x46a120c451130e 0xf4c0a542a98552) (w 0x1d2408d80dd019a 0x3743ca82d90482 0xae208dc2a90482 0x1ce448488af0ffa))) (q (q (w 0x9060cd87a08297 0x46c3e5875701ba 0x46e14185d881bb 0x376228889f01b9) (w 0x1642154c5290dc1 0x287216cc3e307c2 0x2e430d40a7814e 0xc2c428840e8617)) (q (w 0x12c205cc0b90702 0x1f22185c35f0946 0x15dc3de434f90de 0xe3606e87d105fa) (w 0x19921cac1fd1295 0x1dda1e9c0bd0196 0x32c33288cf061a 0x225c4ee873f056a)))) (q (q (q (w 0x3743e8838d0f22 0x163a06ec0dd1046 0x67c4bd438d8912 0x182c529419f8036) (w 0x11ec236876a87db 0x1216247887a8843 0x25cc48184610b1a 0x279a251c9d10562)) (q (w 0x12b61af88c9091e 0x4441618085033d 0x12c20cfc42306be 0x141a29dc46107de) (w 0x2a422c8c6470a4e 0x13e409f45d98636 0x286230bc8b1027f 0xd4c40a87f90a5a))) (q (q (w 0x128c0d981c1103e 0x251c08884830086 0x219c305882f0bbe 0x29dc31786310c66) (w 0x5c421980b304f6 0xb9c3ff86f70fce 0x251c50484ec8947 0x1b0435e85bf0ba2)) (q (w 0x14a427a84bf00d6 0xb9c0598937103e 0x169438e84a30eb6 0x67c4bb44a381ba) (w 0x20cc30885bf0c3a 0xa5429c806b0d82 0x1f9c3ff84a30f4a 0x2cc173843302e2))))))) (q (q (q (q (q (q (w 0x206c06e81f90e3a 0x37438e419f83f2 0x252c07c85f48947 0x273c06f82d703e6) (w 0xb5e1a988150916 0x16f433f89d1012d 0x1b24158860f0c1a 0x10c02285c70b62)) (q (w 0xb5c40f84fb0e5e 0x1f9c0b884330166 0xb5e17387ff0dee 0x28641f981690905) (w 0xd4c40a848b139e 0x6cc0e081bf103e 0x10cc059875b05ae 0xb9c3ff87e702e2))) (q (q (w 0x29ac2e885e082d3 0x37c0f9852907b6 0x24dc40f82d1059e 0x1e942d2835702d2) (w 0xc5c190831f0946 0x206c0cf831d03f2 0x10c088416983f2 0x67e29886468087)) (q (w 0x5a40d9c1f91019 0x43e043810e82d3 0xa5c15883230c11 0x1c2c05985770f52) (w 0x12142c741bf81ba 0xc0c16542d78b1a 0x5a40df87c685cf 0xac414b82ca837f)))) (q (q (q (w 0xc7e191864e8597 0xc7c207837d09cd 0x6ec3e687650a3a 0x6c421980b30382) (w 0xc8e27f8a5c8643 0x117c116816f0501 0x10ec29385071246 0x16cc2d483b30c0a)) (q (w 0x6e4507837f09a6 0x1af42f583230f9a 0x843e486b90d7e 0x289c035854f06fa) (w 0x2744204840f0d26 0x2cc36e87bf0f86 0x1d943a481b10866 0x15dc3d48303063e))) (q (q (w 0x374358870b0642 0x24c149422d8f96 0x27fc41d892104ba 0x15cc2ba85771356) (w 0x6ec3e687650a3a 0xa4e0d8820f0382 0xc7e27f851d09c5 0x36c09d814d0271)) (q (w 0x97411b800f000e 0x26ac030883b1242 0x1e36f85750ae6 0x29e15284d1014d) (w 0x27042e483f9069d 0x1b743df87c3014e 0x1ae422e84610866 0x20bc3a481c700d6))))) (q (q (q (q (w 0xc7c3e6806b0d72 0x15dc3d483030eca 0x118c39582930e92 0x1c2c155822d08b6) (w 0x1ac40df81b10f8e 0x36e0b487cb01ba 0x16f4207837d12b9 0xac43b2860f0a3a)) (q (w 0x15dc3d482970606 0x4e63e3870b0166 0x25c22f81650b8d 0x18343e4867f0876) (w 0x27444b98a270c1e 0x2cc36e87bf0f86 0x14d432340978866 0x27942a886c9093a))) (q (q (w 0x1954308867f0562 0xdfc4fd80970cb2 0x1f0c27d81950702 0x19b42fb86dd0f7e) (w 0x177424186b90d2e 0x25e059843307da 0x1ac404b81390f99 0x1f1c38587cb0866)) (q (w 0x4e60ec831e812f 0x15dc3d483030eca 0x596513834e829b 0xa5c158860f0b7a) (w 0x1c2c05985770f52 0x122c1a741bf8d62 0x6fc3a4422d8956 0x36c06e87c7012e)))) (q (q (q (w 0x28d4076409782d2 0x74443d85b10d22 0x1c241810b03ca 0x183c28e88670bc6) (w 0x58415887650c12 0xc9c18183290656 0x15dc3d489ff052e 0x1b743df87c3054e)) (q (w 0x36c38584330166 0x1cac22e846108b6 0x1f2c358809708c6 0x3b60b487c701ba) (w 0x16f426084830d59 0x182430786a30bc6 0xa5c194832b0562 0x65420085770f52))) (q (q (w 0x1f0c07687cd09f6 0x1ac438584330166 0x117423080db01ba 0x5a43e387cb012e) (w 0x246c04e813481db 0x15d40eb82d10d22 0x21c209ac649000e 0x183433f81350a16)) (q (w 0xc0c15887950eca 0x15dc3d48297064e 0x3b43a4814d0f9a 0xc5c38580b3054e) (w 0x118c395845b01b6 0x3743e586b1012e 0x8b204bc1690f8e 0x24b2076c7490cda)))))) (q (q (q (q (q (w 0x6c40dd87650a3a 0x23a09ac1c10f9a 0x132c26782f308aa 0x180c2d383fd0d46) (w 0x17ac076816f0b8e 0x5943278655105e 0x2cc36e87bf0f86 0xcac19482970866)) (q (w 0x7140e381b90e92 0x16a44e0859081db 0x71c0dc882f014e 0x2134042808e814f) (w 0x4441ba892509a6 0x6e421980b30216 0x23e34b85dd038e 0x12840b2c87b0b15))) (q (q (w 0x42432741bb82de 0x6ec085808f06ea 0x1efc3e185dd0d72 0x6e421980b30dba) (w 0x23e22e8461038e 0x142c04782f1014d 0x116c230845d000e 0x1f340e2876501da)) (q (w 0x1efc3e182a7029a 0x1c2c3e384330dba 0x4d43a482970362 0xc9c35883290656) (w 0x1f2c2bb807d0f52 0x25c06d80dd02d2 0x23e12c84ec800f 0x1e0b480070f9d)))) (q (q (q (w 0x1c06e82b50e09 0x5b409f88cc812f 0x1c340e9896d0dfe 0xacc06e87190d86) (w 0x29e06e80070e0a 0x1bfc04e816d0d01 0x1c0c0e7896d0d36 0x12fc16487070a22)) (q (w 0x1c64015819b0a52 0xacc27d827b01ba 0x1c14053871b01b7 0x29e04b800701ba) (w 0xd2a076c8a312d9 0x3b437f88cd0916 0x1c1404b80a70e02 0x25e00380dd0e32))) (q (q (w 0x1b3c38d80db0569 0x10ac534889f0e02 0x1c06e8705012e 0x6a4015869a812f) (w 0xb3c15a82b3013a 0xc5c18e870705a2 0x36e28882c8814f 0x1c38280a7012d)) (q (w 0x3ac380409781ba 0x144427d82c8814f 0x1c6c3818a0301db 0xacc4b689ef039e) (w 0x4d604e88ba8213 0xacc01581090cf5 0xb7c383820f056a 0x3740038705012e))))) (q (q (q (q (w 0x2743c089508213 0x25c08480a6827f 0x1b4430b409781ba 0xbac053c1710efe) (w 0x25c003878b0bb2 0x48e09180fa8213 0x5361af827f0959 0xd7c211827714b5)) (q (w 0x122c530416982e2 0x10cc0ddc4ab02db 0x123c44041bf82e2 0x9fc09182ef02d2) (w 0x19dc433883306be 0x1e0c36881bf0cd6 0x6fe095830902e2 0x1d0c2bb81390fa5))) (q (q (w 0x1ae445289e483cb 0x108c0a6827f10f2 0x14f44f2422d86be 0x189c24785af095e) (w 0x1ae41898169114a 0xd7c0a6827704fe 0x24343c4416982e2 0x5a4317886710de)) (q (w 0x1e0c3bf86d105de 0x5a63c583090866 0x12bc073853d0459 0x21bc3c4848b018a) (w 0x48c360883306be 0x1b440f2878d02d2 0x5c421987830efe 0x1174230812b0612)))) (q (q (q (w 0x25c0848743037e 0xb5a062c0070f16 0x219c419835f04fe 0x1174062866b0cee) (w 0x1dfc36881bf08c2 0x4243a1830902e2 0x316003878b012e 0x26ba0b4c39b14c1)) (q (w 0xb5a0dfc4ff0a3a 0x6fc3c689d106fe 0x2014207827f06fa 0x219c419882f06be) (w 0x5a433586770cda 0x31439280ad08c6 0x5c4219877f0da2 0x25c08487430612))) (q (q (w 0x3162ec80070f16 0x1912084c57702b1 0xdc416b4159947e 0x10cc018840f078e) (w 0x18cc433882f0bbe 0x12c41a8862f0c62 0x123c44241698866 0x14ec3f182d6837f)) (q (w 0xc4116c8850912 0x219c41785df0ce6 0x18bc31886330c6e 0x9ec12740318866) (w 0x3ec0b8803106be 0x3ec1808a930aee 0x9ec02440318aee 0x21cc1af401d803a))))))))) (q (q (q (q (q (q (q (q (w 0x5c4024c27f07e6 0x312018c0310866 0x2a4c12742938cae 0x93e0b8835f04f6) (w 0x163426e85270d59 0x20bc2ef82d90be6 0x18bc318863310ce 0xa4c5488433049e)) (q (w 0xc422e846108c6 0x166a018c097018a 0x2102127c17104fe 0x5c424182790bbe) (w 0x25c12780308527 0x56454240318bb2 0x5c40b4415985b2 0x3ea0b4c6370ce6))) (q (q (w 0xa962bb824f85fe 0x2a4c10140318062 0xaae21487448407 0x80e17582a50405) (w 0x99c00780eb0415 0x36404e82d105a6 0xacc01582030256 0xb8417582ab056a)) (q (w 0x25c06280dd0062 0x25e467814a8063 0x213c1af414b8ee2 0x1d5c13980ec8407) (w 0xacc48481d31032 0x9043ab40ed856a 0x314076814a8483 0x31439c8a950062)))) (q (q (q (w 0xac33d40ed8062 0x90409582b50566 0x52c18686b48297 0x374062803101da) (w 0x316067869c8063 0x3b617580eb0e85 0xa7c2c685a9033d 0x20f432281590542)) (q (w 0x2c4021414b90ce 0x9e413681588087 0x52c2ef804282b3 0x52e219862f0c66) (w 0x16fc342804302b1 0x19dc41e88671066 0x10e0b884330cd6 0x261a0acc8571205))) (q (q (w 0xcc2e5419f8876 0xbac075875a8483 0x2052177c71d054b 0xbc6255848b033e) (w 0x10cc0b8858706aa 0x2b423189471476 0xb3c06f89f50e7a 0xc5c18e87a505a2)) (q (w 0x10cc0b882f085e7 0xffc01880dd0e3a 0x902178c58706aa 0x6fc4a38099121a) (w 0xac0e780a30d3a 0x9b415982b50eea 0x16fc1af827904e6 0x19dc02188671066))))) (q (q (q (q (w 0x1f9c37b82f10cd6 0xbcc21981710ffe 0x1e3c06e871d05de 0xd541ff80070062) (w 0xb4c3d240438b0e 0x1a14101814b01be 0xa4c0d7877504e6 0xad401580a30d3a)) (q (w 0x1cf44fa88af0566 0x10c231845d08c2 0x5c43ff87e70dee 0x1c7417782f30866) (w 0xc4003878f01ba 0x10e2c3835507fe 0x26615989e10569 0xc0439e824f0eea))) (q (q (w 0x1c3c7804301f6 0x161c1aa83ff0062 0x1dd45248a968087 0x1d6c003878f0312) (w 0xd541ff80310086 0x52e4ea80438b0e 0x1cf2076c0ed0e09 0xef408840c5818a)) (q (w 0x14ec0a686c10b7e 0x10cc02481690846 0x74207420382e2 0x19b42df882f0222) (w 0x221424482030cee 0x108c2e285c106be 0x10cc0b8804902d2 0x5c411d835e803b)))) (q (q (q (w 0xc6c2bb877a82d3 0x1c1407680a70407 0xffc003878f01ba 0x29e0a5858706aa) (w 0x48e31788670245 0x118c00ec1bf0039 0x1e0c3bf86d1015a 0x5520dfc43302e2)) (q (w 0x161c1aa83ff000e 0x1ae418541558296 0xbd431186210ce6 0x244408f82a30342) (w 0x29421185c70bce 0x2214244848f0092 0x8b208fc43302e2 0x18dc433882f0ce6))) (q (q (w 0x12408f862f0c62 0x532024c43302e2 0x130c318866d0d72 0x100c09c878d0002) (w 0x3ec024845d08c2 0x1b4405280b102aa 0x10cc0b887830efe 0x80c0538743037e)) (q (w 0x37438280ed0f1e 0xffc003875f0086 0x60a5858706aa 0x7621981710039) (w 0x6c42680e714c1 0x1b042df810b0222 0xd7c211827f05ae 0x5c43c1877f0da2)))))) (q (q (q (q (q (w 0x117423081230e86 0x1b440008155003a 0x3b421987830efe 0x1c1405380430406) (w 0xffc00380dd0f1e 0x60a5858706aa 0x219c3bf86d105ad 0x18dc339853b06a2)) (q (w 0x80c00081690c5e 0x10cc07680430f1e 0x1c0a5870502e2 0xd542c380dd07fe) (w 0x1e340db85b2803b 0x150c29381e5092a 0x1dfc368801d07e6 0x18d42f582770f06))) (q (q (w 0x5a431b86730376 0x80c05387430002 0x10cc07680430f1e 0x1c1405880a502e2) (w 0x3741ff80070296 0x1e3200ec3550b0e 0x126285851110d6 0x44416b816d010d)) (q (w 0xd4429d8049003a 0x18dc43385df0ce6 0x40b4862f0c66 0x6c410180a70e86) (w 0x1dfc368878f0086 0x3b4382843302e2 0x3741ff80070296 0x52000c3550b0e)))) (q (q (q (w 0xb3c015809d0352 0x7615982d1056a 0x1e2c40d89d50061 0x161c1aa83ff000e) (w 0x6f406d40018002 0x10e227889e8063 0x1260008a4b0e39 0x1dd415988971481)) (q (w 0x29613d8031010f 0x15ac27989310eb6 0x207a053c001089e 0x24c405380db945e) (w 0x227c0008049089e 0x29e0248001089e 0x7da073c1d50c25 0x5f4089811901e6))) (q (q (w 0xb943ad40ed889a 0x113c498811f8f1e 0x12605380010092 0x462053c2770d3d) (w 0x3ac024405180a2 0x48c02180008247 0x40c15240438092 0x10e0008a4b0086)) (q (w 0x29d438e80a5103d 0x1260008a2f0eb6 0xd541f581af0175 0x2412052c3470eea) (w 0x7cc05dca6b0c96 0x2940768345059e 0x9ec29482fd01f6 0x1c743c7881f014b))))) (q (q (q (q (w 0x12407f80430002 0x79c38e40498eb6 0x362024c0490002 0xad401581cf026a) (w 0x2663ba80990566 0x36c018c4f90061 0x26608183ff0132 0x8c410582f9059d)) (q (w 0x1a74013802b0496 0x9e0e588bb013a 0x16c41fa816307cd 0x5c20d89cd0c9a) (w 0x20d4040869d0d42 0xc5c1a2817900fe 0x7cc0fd822b059e 0xfac0e580270176))) (q (q (w 0x7043ba850b0a1e 0x207c1a384bf055a 0x40c1aa80ff093e 0x25f407d852909f2) (w 0x1ffc3f386f704f6 0x2643c780b3145e 0x124021800104f6 0x66c3d240178eb6)) (q (w 0x5e00b80278eb6 0x10e1b8837709ad 0x12639e80bf0189 0xbec2be81ad04ad) (w 0x148418a4081859e 0x1674495871a8133 0x5c52580008177 0x5c4728000802f)))) (q (q (q (w 0x5e4ac88588003 0xaaa062c54f0819 0x8c11740db9452 0x48e2ab831081db) (w 0xe5209ac4f71135 0x13d4359413985be 0x53616685aa8297 0xb220aac5d91039)) (q (w 0x1584471416389ea 0x5b601189cc82d3 0x1fd20bcc54b0fb9 0x157c09a417d885a) (w 0xc613a8030826b 0xaba0bcc3f902f1 0x155c00041a190ce 0x156c433858c835b))) (q (q (w 0x6ee22d8a26836f 0x6fe40a80f50e39 0x72e01b803509dd 0x1f1437f830111e9) (w 0x79e27e871a83cb 0x1c5438e844503c9 0x155c42d41e5835a 0x3342c3880d1272)) (q (w 0x7de0f281ad06aa 0x2032101c19b0f39 0x156c116c0dd1272 0x7dc2c383550f3a) (w 0x79406681ad03ca 0x1e1a0fbc8f703cb 0x8b2117c1e5035a 0x8c00083550b0e))))))) (q (q (q (q (q (q (w 0x372116c1f7045e 0xd542c38557149e 0x2943ad422f8f1e 0x211407f859d023e) (w 0x8c2c3835501ba 0xbf454887a4814b 0x7e43ad411f8336 0x8b411780a5023e)) (q (w 0x8b446381e503ee 0x37405d881e814b 0x294011858706aa 0x7940fb822d045e) (w 0x155c51780dc814b 0x104a05dc58706aa 0x2ec052411f871e 0xbc1bc40a583ee))) (q (q (w 0x161c0d687ba8177 0xe2c060837883cb 0x6bc23888750826 0x214c520877483ef) (w 0x8b618681f98566 0x20fbc6f903ed 0x202117c78707b2 0x8c00340818142)) (q (w 0xd5417080da8143 0x7de0fb83ea81b7 0x2022040c08105a1 0x1e1a11dc7850002) (w 0x47a120c587000e 0x90208fc5730aea 0x1a9a120c7870046 0x93e31d88af1146)))) (q (q (q (w 0x50c4b5815910c9 0x261a0acc31d0287 0x95e222858706aa 0x161c40681c90001) (w 0x9b627e88c48393 0x8ea139c1ad0ea5 0x161c117423b8b0e 0x161c1aa83d9000e)) (q (w 0x80e0d68202800f 0x1e413389cb05a1 0x278c2f6822f93c6 0x9e615982b504ef) (w 0x9e0528103004e 0x16c4323850f0769 0xa842d484910926 0x149c10e829f1206))) (q (q (w 0x6842fc85eb12d6 0x18d441e8867036e 0x68627d862f0c66 0x1e3c1f881f7085d) (w 0x724225802706aa 0x6dc12b8006836f 0x9445f4027804e 0xe9c1d0809100b2)) (q (w 0x8b439e40258712 0x10ec0d6880d129e 0x161c1aa819f004e 0x7dc1f84059804e) (w 0x207c13d82a90eea 0x9c21d83550d9e 0x8c000880d0eb6 0x9c0cf80590f1e))))) (q (q (q (q (w 0x1ec2013c58706aa 0x1661c58413070a 0x18e2048ca4b004d 0x9ec40386850916) (w 0x9cc2ec81e50002 0x29401380910476 0x4fe007813e833f 0x202c51b80310ed9)) (q (w 0xac09f80d9035a 0x40c15982b50d9e 0x4fe0cf8273014a 0x9020cfc20304e5) (w 0xd540cf813f035a 0x111c013413f8122 0x111427e8024833f 0x1e840d0835e804b))) (q (q (w 0x1fdc0aa8a7b1032 0x36c40886ef0fbe 0x22c20aac587030a 0x67c0cd879f0916) (w 0x24401389bf02aa 0xe64012827901b6 0x256c0528103027e 0x122c0ac4155827e)) (q (w 0x5543ab87550e8a 0x294081827901b6 0x144c34241558122 0x65c052815984f6) (w 0x9c0aa85d90e8e 0x247c00941558122 0x66e2b985750b02 0x2943e281590f6d)))) (q (q (q (w 0x4fc2ec84450122 0x5640cb419f804e 0x24401385d9033e 0x3543304091814a) (w 0x15a415a88530336 0x9c0488747088a 0x1a02013c13f02aa 0x224404e84bf09ea)) (q (w 0x255c0c4852f1016 0x14a40b882b3056a 0x4472823b000e 0x3ac2c3835507d2) (w 0x9c46380a50206 0x24645786a0800f 0x50a09fc8e5004d 0x4fc11d81438916))) (q (q (w 0x3ac3ce8807063a 0x40528103004e 0x1e2c38007030a 0x21bc00388c7004d) (w 0x10c442f4007804e 0x8040ff897a804f 0x1a6a052c2c3058a 0x4209fc00b0006)) (q (w 0x2a543ab41558aea 0x15240d282c682b3 0x7600e87a082e3 0x6161ef841d0fe5) (w 0x244451f81710b91 0x5060a084a682e3 0x10220cbc3e10309 0x25f445b419b87f6)))))) (q (q (q (q (q (w 0x67c00385b6833f 0x6660498198833f 0x159a0d0c2fd116d 0x67c43b41a58f36) (w 0x290c2bc419f800e 0x8bc10541b7922e 0x79627c87668393 0x19920fbc0cf0ca1)) (q (w 0x1d6a0ffc0cf017e 0x67c4068201918e 0x67c11a42038ae2 0x67c406421d8e1e) (w 0x8be49e8806845b 0x63e0c7810701b9 0xcd441180070f9d 0x6a4350423b8692))) (q (q (w 0x1d940de87488483 0x15d409442578f9a 0x167c3b242738aee 0x84c035427f800e) (w 0x84e41f886711c2 0xa4e221846f0825 0x1a440e783070ec9 0x34c395802b0186)) (q (w 0x1ea42bb87ce8187 0x15c406e40c38186 0x8c1f582a19272 0x4da06bc77d01ae) (w 0x92441b81290332 0x26ac2c280610b3a 0x15cc2ba862d08f2 0x35c06481af07e2)))) (q (q (q (w 0x7ac0f78a050356 0x35e061877d0056 0x47c27085630b09 0xe3c4d584750a36) (w 0x1a42094c5730aea 0xfac21780c103a2 0x30c3be802b0252 0x18b2061c8c701ae)) (q (w 0x245206bc5850aea 0x203a0ccc1350a6e 0x22e20d5c007033e 0x7244f141af815a) (w 0x7ae23c85848393 0x1f442ab893901b9 0x7be3e78451140e 0xa8e13e826f10f1))) (q (q (w 0xa962148a290e91 0x1f42155c1511001 0x19bc01340a18142 0x13dc10f84ba855b) (w 0xb1a10fc023097e 0x1772157c5550c3a 0x6be1fc81af13ae 0x7d614e832503e9)) (q (w 0x25dc16388c30431 0xa54308861d0bfe 0x2ac45c42c38d1e 0x16742ca80a0858b) (w 0x12fc0fe82ae8593 0x30c1048418855f 0xe2447e88bf0a2a 0x9f410d420989fa))))) (q (q (q (q (w 0x14ac0fd84f08437 0x161c22280a083f7 0xde4209427d893e 0xf1400980090022) (w 0xd9c0c68336859b 0xa5c35142d786da 0x20c42642df8046 0x50412c815d0036)) (q (w 0xb1c158810d0216 0x20f430885bf14fe 0xa54011864f0cb2 0xaf200dc0e90166) (w 0x121c20f40838a02 0x3c07788ba8217 0x96632982ac82bb 0x24f2156c4fd09c9))) (q (q (w 0x11143d542bd8b32 0x59e0b38a6285c3 0x15b204dc11d0135 0x167c422411d8892) (w 0x167c2ca80dc85df 0xda4146833685e3 0x10f44cc428d86da 0x235c45580dc85e7)) (q (w 0x60c32d40dd8046 0xcd41a6826301de 0x15a217ac82511b6 0x22d408342f185e2) (w 0xbe602b80f505e6 0x109207fc0ff0dad 0xc1e01f803b086a 0x186a185c4fd0de9)))) (q (q (q (w 0x5bc08740af815e 0xc462db86f8821f 0x1382189c19f0d4d 0x15dc37c4315870e) (w 0x1b4373831b932e 0x1a3c30e807700ea 0xc7607f81fd11c2 0x1b1444384511139)) (q (w 0xc7416d82e30da6 0xc01d83150dea 0xfc37e80ff0072 0xb8c18e830a862b) (w 0xc6a185c6fd01fe 0x1a2424586bb10fa 0x1bd421388e10dda 0x5424d84fd08a2))) (q (q (w 0x7f418586c50322 0x34001803b0016 0x1d4036803f0072 0x3fc37e855b00ee) (w 0xaba185c3b9062a 0x2c2bd87ad053a 0x3a42b0800d0006 0xb8c15e86ed07f2)) (q (w 0x223a157c30b01fe 0x1d403682af05c2 0x1bd2157c30b00ee 0x1eaa157c2af12be) (w 0xabc36282bd88a2 0x15c437c42af8616 0xc00580070cca 0x2c0018691001a)))))))) (q (q (q (q (q (q (w 0xabe157830b801a 0x3400580030625 0xc4c28486de8627 0x1c5418664862b) (w 0x2c18a85e50d22 0xabc366800d0006 0x140c21d86aa862b 0x1b401f80390006)) (q (w 0xc7e15786cd062a 0x288c37e8a250635 0x1aac228813f01d6 0xe418f86ed0a06) (w 0x1dc03a806d007e 0x5415786cd01fe 0x34001800b062a 0x1c1018664827f))) (q (q (w 0x1a4400680030016 0x2c157813f062b 0xe8a09fc00d0006 0xf4401f803908a2) (w 0xabe362813f079e 0x1eb418b829d02d1 0x29c4332857b0b26 0xfe417181fd097e)) (q (w 0x126436685330dea 0x140c27e86a70dda 0xe94222843b0ac6 0x2c00a82af0746) (w 0xfc01c800d0006 0xee407f807700ea 0x4fc1e783d10776 0xe422583a282d3)))) (q (q (q (w 0x4fc1e783d1007e 0x844332413f82d2 0x340058691000e 0x8463d581698006) (w 0x64434d82e30639 0x2c001803b0072 0x5a20c8c0ff001a 0x64433342af945a)) (q (w 0x19841088665055e 0x5a4001800d0016 0x83c18a850902d3 0x34001800b02d2) (w 0xfdc1d141698896 0x4fc036803f0072 0x29c4188419182d2 0x5a400a80ff03fa))) (q (q (w 0x199c0058003001a 0x1dc03a888f0cc2 0x34001800b00da 0x10ec0c8406d892e) (w 0xd4c001813f0726 0x34005806d0cea 0x167c34e406d8006 0x2c189869100eb)) (q (w 0x1b6036800d0006 0x2c33285950d39 0x1b450a8003001a 0x94538866680ef) (w 0x5a400a803f027f 0x1dc03683070cea 0x34005866103fa 0xb0a0c8c0ff0006))))) (q (q (q (q (w 0x13f433381230382 0xb6c0c8811d09e6 0x111418386750ac2 0x3fc0fe807700da) (w 0xc006800b0cc2 0x1a2c443813e823b 0xfc01c803b023a 0xc1c33a8169002a)) (q (w 0x3fc0fe807700da 0xc006800b0cc2 0x1dc003869100ea 0xe6006800b0006) (w 0xc18588c10d39 0xe4281800d0016 0x10dc07e84248007 0x19942b8869c8017))) (q (q (w 0x2ac523400d800e 0xee001807e8073 0x141201fc003066d 0xc291406d8006) (w 0x1fe001854480ef 0xf0a07ec003076d 0xc1e040ff8006 0x4fe0018378823b)) (q (w 0xeaa0b4c0030a99 0xc0a341918006 0x84600185c2828f 0x17c20a9c00302a5) (w 0xc1c142af8006 0xc1e00183588587 0x1ca09ec0030279 0xc08340738006)))) (q (q (q (w 0xb5e00182d6820f 0x63a05dc0030175 0xc2eb418f8006 0xa36001828c8617) (w 0xbe217ac00305e9 0x84409b40038006 0xb5c0bd81688423 0x1142da417b851a)) (q (w 0x16ec3218251143e 0x18243068397107e 0x1bc42fd80e901ca 0x8c05980ed12ee) (w 0x7f425f82db052a 0x94c042804681db 0x24d40a28915143e 0xb6c14a8023058e))) (q (q (w 0x24c01d404783fa 0x2161b4825f029e 0x5520a2c7511429 0x18c49480150a42) (w 0x2a2450a401581ae 0x1ce20a2c145000e 0x556185857707ca 0x1194513845b0211)) (q (w 0x5543d089790036 0x1fdc49e881114d2 0x1d5c17488090166 0x55638c877110c2) (w 0x2062076c4fb01d9 0x125c3e5893b02aa 0xb7c33c839c82ab 0xfe42bb80fb097e)))))) (q (q (q (q (q (w 0x20640aa893d1022 0x206c0a28809092e 0x5560a28809033e 0x5543f080010ea1) (w 0x8c40d81451012 0xd8416a8072828b 0x11b42b9839082ab 0x260a128c81b08f6)) (q (w 0x9cc108425f85c6 0x1e8400e822b0676 0xf5c40c81a904be 0xe4426f87191212) (w 0x15cc46089dd056a 0x1dc412885850aea 0x56445782b3012e 0x1e2c40d859f0256))) (q (q (w 0x296440d401d828a 0x3642818838812f 0x137c04b84450056 0xad41598569002a) (w 0x167c2c285731182 0x740a2878b1036 0x26c0b381f4802b 0x25e41e80e905c6)) (q (w 0x25c3d081c90569 0x1dc4467857701f6 0x1b6c25f886903ca 0x16fc33f822109e6) (w 0x289c32786590caa 0x116c3ef87f71032 0x1ce440480ad0856 0x1d5c2cf893d1022)))) (q (q (q (w 0x7438c844511f2 0x206c0a2878b002a 0x5427e88c0802b 0x206c2cf85691036) (w 0x5640d859f1276 0x543e5819f1011 0x1f2c0038751142a 0x6340284015802a)) (q (w 0x14610582ce803b 0x25e14582830075 0x29f204dc0d50679 0x15dc03e41418282) (w 0xec0498136828b 0x9f4487409384e6 0x11e400a87d11416 0x1d22050c1450142))) (q (q (w 0x2843e74145913e 0x56641888228143 0x2860508167800e 0x7d61ef83e309d5) (w 0x282105c19f0fdd 0x28f2108c59f0b2a 0x20c40f5850b09ea 0xf841f183dd0046)) (q (w 0x88409687308443 0x1fec22d8962825b 0x27e424f8211025a 0x1ffc1f083dd0952) (w 0x12fc44687fa825b 0x11142b284f303ea 0x1ffc24f82110046 0x4b6096866b107e))))) (q (q (q (q (w 0x88600385e50f85 0x884128c5711005 0x4b63ff812d002a 0x1f0c0008a071005) (w 0x6011843b14a2 0x7042c2851d0ff5 0xa5c18182b10ed2 0x250c22d85770f5e)) (q (w 0x167c52c87110166 0x1fcc1fc819f0f86 0x197441786630c22 0x8c1f08001030a) (w 0x114446580dc8003 0x23043e141858a06 0x1d3c281819f0443 0x1ffc09687ef0002))) (q (q (w 0x1cc418287ae8003 0x87c28581eb0aee 0x1ca41a9874f0ff6 0x10cc21887ef0fe6) (w 0xf8c1ef80150422 0x1fba096c0010ffe 0xa5c14982b10166 0x15dc26d87af06fa)) (q (w 0x1a3c3438611114a 0x1fec25f81c103ea 0x13cc28184fd0e9e 0x1c44096856f0046) (w 0x4b6000842b0ffe 0x1fba139c7ff1272 0xac4398840503d6 0x136c3d78297060a)))) (q (q (q (w 0x1a1c30888a50aee 0x7040fa850b0d1e 0x13f43fd84bf043e 0x9cc10880dd09e6) (w 0x8c09681850e9e 0x10ac3ff83e307be 0x3ac3a740018002 0x226406ec71105d2)) (q (w 0x374000412d8002 0x7ae49c801481bb 0x1a541ce82810791 0x181c343883f114a) (w 0xbb430f84f510b2 0x1a403283df041e 0x40c09687fb0002 0x84615d835501ba))) (q (w 0x87e06e89390ffd 0x211421581970fdd 0x1ffc2cf82f11266 0x7d434685ef043e) (w 0x8c108874f09ee 0x37409687fb097e 0x32f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5302059061),(1,968380035039043737),(3,1040449),(4,128657491853445),(5,7933059327279603318930),(6,89070240825409),(8,128657491853459),(9,128657491853475),(10,1835104),(11,13208841652501574623255),(13,6916519578589406715916671059927065),(14,7969862727489610219665),(17,974901),(18,1031441425945133208),(19,106390158035981836828803097),(20,8117522257819062239384),(24,69825766727721),(28,693275741697817796392014520342),(29,11678236816),(30,869297544702009501),(31,106115691405456),(33,1603340847951945795),(35,3457018417376693639787922948336568929183907844),(36,1135006622772535324),(39,1031438677166071941),(40,855784546192654498),(44,1053963273715253461),(46,584378428267149782079415623825),(49,1153060607593128069),(53,25636626494),(54,140200686117008),(57,106114751733918),(58,1157531217979129988),(59,12819243169),(61,128657693253660),(62,105565599793205),(63,106115691372688),(64,7896062250293507981464),(65,1062975417483559045),(66,9445602264932857208983),(67,138550613057580),(71,108203214782563846782967855),(72,7896030721796440563864),(73,626464157329412339003865317516),(75,97318390276254),(76,76473302901278405414985782),(77,117110136479877),(80,139653010686005),(82,421969742677092898114142294722180653645828),(83,13577299091390623916077),(84,1135035204906491929),(87,93091014604860055328333829),(92,250091696476507745731731668997),(93,108312969625746),(97,959372284820365376),(98,12544231877068844466196),(102,14295670937),(107,1153060607593128099),(109,100059920670745),(110,10201194549),(112,93696104703966974746763283),(115,815246651652546713),(117,11342643257),(118,2048733843351580090512104843583494),(123,8560081978854747472005),(124,27717001310),(125,1523770),(126,112710814679172),(127,129203489095812),(128,534854781218009700555769921681),(131,106114550341785),(132,1153060607592185900),(133,31240913386210605432363385994084585947308176310278),(135,7140101456227307312071546056654865),(141,6899870508621260685452),(142,120407396073604),(143,1139536614571835605),(145,1612358492365447209),(148,1139536614101876800),(150,15368577077),(154,1612349146516611113),(156,1333101227520892964),(158,1153061705292841117),(159,108312768168068),(160,63476316187891192268105411599045697556),(161,38386973832962032150175769),(162,118760141226024),(163,1153061705292816544),(165,572012683382399021),(166,7932969250889076678816),(169,140200686002345),(170,77680605177708426292412569),(172,2080894),(174,100616589484179),(177,572016533082341412),(178,63473212956931659042167560216395251718),(179,2080833),(180,106114751766686),(182,4426847663431725740809464272782103843524624388),(184,312072347167440170125231950652994691582459328507985924),(185,1157531219388539030),(186,105015508533415),(188,487301631382615699638531194916551111262212),(189,1153027620029702297),(190,12544222867120810532893),(192,141295700672576),(194,139099563565109),(196,12148121769),(199,9371729704300569567350),(200,1153027619761266848),(202,257522056795314166893839196185),(203,869295341919920181),(204,886454532660828861807764774948),(205,12544200351321898524692),(206,487303957775044284740388646570213633032198),(207,696385),(208,17113292853),(209,815243902067245096),(210,140754535039016),(211,4685950429615417294919),(213,17047388225),(214,8523522113),(215,29319661241960341291900953),(217,116553870221365),(219,30527959768693672912502825),(221,12544781313474604245012),(223,1135007721545449496),(228,7896030714649346506901),(229,1612353544764801031),(241,1053962173263708200),(242,195719848108073),(243,128103306002456),(244,579421832369809290518511001762),(245,16979796064),(247,12886155328),(248,3383639),(250,1612353544764801103),(251,54710239747192787537592348),(252,138552760770604),(253,13208400238711371325481),(255,9371761230047985442942),(256,16913178664),(257,17113292840),(258,8412530538214551486492),(260,9335083944373252522048),(261,14227726401),(262,100067236438178),(265,227061433098341),(267,107900466539568310081847304),(269,89464347826474012186386440),(270,17114144833),(272,139103790817344),(273,1135007171856506933),(277,12282282143),(278,16913170497),(279,140751716139092),(282,16912818260),(285,138551284424887),(288,7896030713000146174098),(295,954862638147543124),(296,16979574863),(298,7969817686545936883848),(299,8412580083309285474341),(300,103065612032041606598361113),(303,454893801954418713),(305,11476992167),(310,1876181),(312,963870936913961112),(315,7896030714649547833493),(316,963870937719308440),(319,1157564203998896172),(326,1153027620029702304),(328,99516809420933),(336,139101107069046),(337,2150158270771006118236879430336518),(338,864791188308697113),(340,572012681570418733),(341,57733070791552625393418380),(342,15369535652),(343,1153027619761234077),(347,869299193499590809),(350,17114341529),(352,11437260579666835849238),(353,1139516820879122589),(354,693275741660924309345717690393),(356,9482765981153552236597),(357,762647535841722860103662862356),(358,8634067138275356352716),(364,210015244378174),(368,17114505409),(371,1139516263136403501),(375,139102516682905),(377,968374535937269896),(378,7121285486199130357913),(387,1153027620230996125),(388,810717758425079833),(396,11474298200046774444057),(406,118479416146543790589607942),(408,1582186424452580546205703156662278),(429,100067706118198),(430,1544804498559213655),(439,89070240825411),(441,29319919505400515398967321),(445,109412279795844),(454,14093884494344469831742),(455,1053968221517553861),(459,21878194247),(460,1753287),(462,195719848173613),(479,8744810658609149419689),(484,202317119479856),(485,12544182333624451440660),(489,9371761230047717007486),(492,139652339499127),(498,12482682909),(500,17047404663),(502,1032469801304868079467978063892),(507,123159329734800),(517,7221379650771543236786418746949652),(523,14295793812),(526,103367511432038939215175750),(528,9335106465116410019864),(540,35667370430756019440762928),(543,140200014766233),(553,16980287681),(556,56220954281838906400981132),(559,71284232806784039183714656296160665620),(564,564565342529856740876622667840),(575,1135030266232471708),(577,693275741697817789794676277265),(582,140202028310681),(586,123314344747336099095494722),(587,2097381),(590,13134568224772870971428),(594,1777863),(602,9482567811772752035991),(603,1053967671761666148),(604,100616119697552),(605,1603340847750225961),(611,29924234800717893378031620),(618,31060344256422155993830572333275958307556545470470),(622,1720444884563222575),(651,1067479020399337635),(715,17249067104),(723,14499438098204019703812),(726,693275741697817784297118154772),(728,14610172612439680614406),(730,15089787958356128956422),(732,69218936137680961276256320),(733,3481897),(734,3514709),(735,3547417),(739,14462598659850004201478),(740,1878065922376876082),(742,1896080320886358066),(743,14610312254268725903426),(744,3481959),(745,761197407266439254),(746,6752080343662219419733),(753,3514649),(756,963874786144116888),(758,95668787273893),(759,3514711),(761,14093884494344469569567),(765,2109509264084285687177835008262164),(767,3547433),(768,15369412781),(769,1582186420220897410657437207363590),(776,3547445),(782,3547447),(786,869295345074593936),(789,4259943249667344671249764134080224530776006662),(797,99517144998021),(798,17181253785),(800,3252551),(803,14610298737421724516418),(808,6678496062888065990684),(815,1044931881915957401),(818,1144003375592931454),(819,1026909785281298532),(820,1026915284315185189),(824,102816619552937),(825,3514721),(826,963859390498111574),(830,3449189),(831,3481957),(836,3449191),(840,864780198695960640),(846,138549337931908),(849,1860051523867394098),(850,12215214247),(851,954852191243370580),(852,12617996332616766644249),(855,1053962173800874068),(859,16912818262),(868,14647012061241271173124),(871,1876183),(876,12581116359116990382112),(881,869299193298362528),(882,3137877),(884,119311239397460),(888,3726557585103372230676),(889,564532698138107373520033136656),(905,141301472280660),(921,141304290852960),(933,99517413433477),(934,2576128492272046993798200480104454),(936,17248010336),(949,1053962173263577112),(971,32644723624129695970598953),(992,495451488039313449),(1002,732891937394475107832152924165),(1004,9445872497404179644460),(1010,14496301120),(1012,1900759),(1014,262472608100405034160608231430),(1042,106115422937254),(1044,1044941227764777105),(1045,13577290084191100739601),(1046,2150158270771006118228631549427716),(1047,3416405),(1048,2072702),(1051,105564995911839),(1052,1026915284316102803),(1054,3383607),(1055,3383655),(1057,9445872497405522714708),(1058,17181614233),(1059,71335257271255916770336908),(1060,954852741670437013),(1061,886458763938104511956177436694),(1065,14295670931),(1066,3449175),(1068,196821105025094),(1070,1724939137671037008),(1072,2097321),(1075,3383679),(1076,107598235323386772274356229),(1079,1761449),(1080,195720318328868),(1084,2150158270771006118235229424582662),(1087,1044931881915932808),(1089,118779396986073866154590212),(1090,314472436869256960633098190880),(1092,141300197654580),(1093,141299324289076),(1097,70126110225840184721973384),(1098,1876184),(1099,12147957907),(1100,1876121),(1102,70126110225840184721735812),(1103,1769641),(1104,1384601),(1105,12148088995),(1106,3416421),(1107,3023205),(1108,99517413400709),(1111,12147990675),(1116,693275741660924309344107044884),(1118,15975132598552018321428),(1120,16980443329),(1122,1900757),(1123,1745065),(1127,12148121763),(1128,16980312257),(1130,7969714099905545527432),(1132,954862637275086994),(1133,106115422937238),(1136,196821105025062),(1141,1532030),(1144,141304223744064),(1145,864790644794064940),(1148,16980123817),(1149,1657394489109315664),(1151,8560149534498828394632),(1152,11437553315291949621270),(1154,89464237146016167670128678),(1155,103367511432038939215175702),(1158,1720444883154165822),(1160,118780098020886115820675078),(1161,954846687443263509),(1162,89464237146017267181756452),(1164,118209782268057),(1166,120960709206212),(1170,102761941677051505598177305),(1171,118210252169369),(1172,139104060408001),(1174,15839568036),(1177,17181630617),(1179,17181745321),(1181,2097305),(1182,2097367),(1183,7221379649562506678158901750562836),(1184,100616589582486),(1185,102762089264516544363667481),(1188,995408229403304106),(1190,1724943535046279218),(1194,1671355),(1195,15369412777),(1197,14295670941),(1200,16980418765),(1206,815240603533221912),(1207,89466672332408328712167432),(1210,68625776815220554741226912745613836326),(1212,11363649243207575085076),(1213,1582191373794443236556237485244420),(1215,108864805871769),(1216,93696104703966975753502742),(1220,8006589573104699326596),(1221,1153027620231028905),(1224,6899875012220888047756),(1238,1144019321196298385),(1240,118210252169375),(1241,118210252169363),(1244,19608019702233996458672799008914849812),(1245,139101912367128),(1246,25637150847),(1251,2109524120271635952903890521079844),(1252,571989592027619369),(1256,12544222869320035377172),(1258,1482789),(1260,140750373961792),(1261,815240603533221972),(1262,12147990681),(1263,9335106465120168362038),(1266,1603340298196131876),(1269,141298787926060),(1270,25636626526),(1272,125908578640020),(1273,7822230224806176006290),(1275,12986944728738332057677),(1279,8117522257818525302825),(1281,105564659392553),(1283,17114833112),(1285,139101912694848),(1289,14093884494345341984823),(1290,2097365),(1293,693273020434064473370916978693),(1295,732891939054745133107468615688),(1297,17114661057),(1298,38386973832960382882734105),(1299,12544200349122673451028),(1304,2072687),(1306,1720444884026662999),(1308,38387010586834742427328534),(1309,2892057),(1311,14499438109751106387972),(1314,17114833128),(1316,138550613188765),(1318,1391677162620862514),(1320,16980304065),(1322,1153027618821611665),(1323,96768365985945),(1327,141301472829524),(1330,693275741697817789794676293649),(1331,1720444884563509295),(1335,141300130103360),(1336,572012684523528230),(1337,11437260579666835873814),(1338,15302197353),(1349,141301471936576),(1350,972895181216448648),(1351,14093884482798926389303),(1352,2072634),(1357,15570837630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2461467 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb642cf83171315 0x1aec1ce87690ffe 0x21643438689114a 0x65c3cc82db0e9e) (w 0x4b43fd800107be 0x114450387fe825b 0x4b606e812d1006 0xb943a7818501b9)) (q (w 0x1ffc000812d0f86 0x37622580148003 0x23042b3859d0141 0x9ec1e440a1948a) (w 0x65e2208014825b 0x52108c5a10029 0x62c00a421f8b3a 0x9ce2d180148317))) (q (q (w 0x5213ec44f0029 0x12cc00a428188e6 0xa2e23380148507 0x520bfc17f0029) (w 0x127c23f4015897a 0xb5624f83f68527 0x120216bc49f08f9 0x127c0c942d9893e)) (q (w 0x63e038818e8327 0x7ea16fc55b1425 0xb7416241fb89f2 0x6e16e801a858b) (w 0x82a052c55f0149 0x82e10f8569032e 0x3743e182110ad1 0x255c3a7420b8416)))) (q (q (q (w 0x19427a84f90de6 0xebc1d6806900ce 0x600087830762 0xf841ef842d0839) (w 0x200c003822080cb 0x1a627e8067948a 0x17bc03284530fdd 0x1fec25f81f50d1a)) (q (w 0x1574105800100d2 0x4b43e140658fe6 0x20fc34a874f00ca 0x1a43fd84bf03ea) (w 0x600087f30aba 0x6000850300cd 0x1f0a032c00704a1 0x1ffc000806514a2))) (q (q (w 0x1960cb85688003 0xb4a033c19f0ec9 0x44406f808912de 0x17fc2df8045021a) (w 0x67c467869080d3 0x22605f80cf00ce 0x47a067c01303d1 0x13f42708583088a)) (q (w 0x4362b98575071e 0x97411b800f0125 0x1f4126824b106e 0x24da03ec5730aee) (w 0x167c16440939116 0x2409f82ac8223 0x24b428d80110026 0x230208fc5750ae6))))) (q (q (q (q (w 0x4c348811f09be 0x43435781ad0012 0x15cc28d80111062 0xb8c4e3410d8aea) (w 0x4b614e832703fa 0x25ea09fc07f05a1 0x426341ad8002 0x7d600085b083d3)) (q (w 0x171a105c0010c8d 0x42da42118002 0x8de00088788443 0x672125c0010659) (w 0x424a419d8002 0x976000860284a3 0x5e2156c00109a9 0x419841798002))) (q (q (w 0x29600080a48593 0xa8a172c0011059 0x42e742a38002 0x6e000801a85db) (w 0x11a076c00101d9 0x258406740018002 0x11e08f85750ae6 0x258427080110175)) (q (w 0x47c2ba857309fa 0x11c0e880bb821a 0xb8c4e44047823e 0x11c0e980ba819f) (w 0x2840494047823e 0x1c02381dd09fe 0x262023c831023e 0x1fc49340938a32)))) (q (q (q (w 0x15dc406409980a6 0x436132803a8177 0x1a9a08fc48b0dd1 0x22120e9c8a9112e) (w 0x10ac193855b023e 0x14642ba86ae823f 0x4320eec80d0a42 0x17403f410d82a2)) (q (w 0x1761dd83670676 0x934123808d0219 0x4362b8880c811b 0xa0c02e811f0f39) (w 0x115c2b985690d5e 0x584406858508b6 0x77405d87b306da 0x43440780070f8e))) (q (q (w 0x1e74512822e80bb 0x1dc0bf814f05a2 0x6444e4879c80ef 0xa240b4875300ee) (w 0x233c0e9871500ba 0x43440780070f8e 0x17b202ec0bb0f66 0x27416882d30676)) (q (w 0x1e7415981e10d4e 0x1c5415a820f05c6 0xdb203bc8cf03a6 0x7544c58289011a) (w 0x1de0ee80770ea6 0x1d4c17584510e29 0x1f1c2b385690a06 0x15a202ec05d00ee)))))) (q (q (q (q (q (w 0x3742b6407781ba 0x14a442e806a811b 0x1e7417187968177 0x202c288893d0122) (w 0x6a43b6875304ea 0x24ec06c871503da 0xacc41c82b50056 0x17624b886100ba)) (q (w 0x2461d483cd074d 0xbcc07a818f0971 0x1f442cf882281eb 0x43610781a5033e) (w 0x43608688c7101d 0x2602022c0450435 0x233c332411f8046 0x1f520a8c8971152))) (q (q (w 0x314434417f8386 0x28205ac0b50702 0xd6c39340c58ac6 0x107a0d4c779034b) (w 0x204a0e1c553057e 0x8920e9c81711c2 0x1ca0aac15500ae 0x41c02b8a5704aa)) (q (w 0x18f42288155040e 0x3f416c82cc80e7 0x224a0aac0ff023a 0x231c44c84510732) (w 0x1cc02b80030a06 0x12e02580f68007 0xc3e48007102d 0x3de2cb856880e7)))) (q (q (q (w 0x1e2439b80e70edd 0x39e17e830105fe 0x1f24073857b0f69 0x1ce43780730006) (w 0x144443888a7014d 0x7940de8216814f 0x5443bb40e789ee 0x45c020827b01ce)) (q (w 0x1060f9875d08a2 0x8ac03780f30972 0x10fc00388991042 0x39e2ae818e80df) (w 0x10b441583ef0215 0x7c434c85470ea2 0x19e433e85250a56 0x1ddc0f28511014e))) (q (q (w 0x1fac37d81b1039e 0xfe41f4827b09ee 0x226441082b3102e 0x29e06f84510ad2) (w 0x46454689dd0969 0xf4c0268291005e 0x15a41aa80a70cca 0x39c01d402f88a2)) (q (w 0xb4416982670082 0x22644108817005e 0x1bc3ae80cd101e 0x5d448c402f82ba) (w 0x462017c02f124e 0x840f4402d805a 0x1dd413f89ea8043 0x10449d87028083))))) (q (q (q (q (w 0x1ddc0cb80f6809b 0x1d9403380070eda 0x236139808c80df 0x1d7c39181f70569) (w 0x39e1398568814f 0x1be03780f781ba 0x125a085c8f90e81 0x10443041198082)) (q (w 0xa5c52682b082a3 0x12fc3b180b307f2 0x11143b785770eda 0x1d0433482e9127a) (w 0x134011856902a2 0x54608c87730082 0x40c1598241014d 0x1d7c457812b009a))) (q (q (w 0x29c441840a782a2 0x1bc08c877303fa 0x24f43b780a70ec2 0x18ec328406f8082) (w 0x1d02053c12b1146 0x5443af80a700de 0x234441c898880df 0x1bc10782b50566)) (q (w 0x1d7c02681030232 0x285446c40a782a2 0x5443af80410206 0x29c002804d00de) (w 0x10450a40058216 0x1600280670eda 0x1dd2020c1fd023d 0x22c12e4005800a)))) (q (q (q (w 0x1362a0853f04a6 0x862033c08506cd 0x1ee200cc019003e 0x1d2200fc577008e) (w 0x111402c406f830a 0x216018814480b3 0x101a045c25b011d 0x12242c5408f88ba)) (q (w 0x12fc1bf8178814f 0x46647c873c8217 0x93c2e683f90ba5 0x22bc451863b08f2) (w 0x1aec2af829d097e 0x1b4086831700d6 0xd6c2cf8a55060e 0xefc2c2406d8586))) (q (q (w 0x3fc333859f00da 0x18ec45188af01fa 0x4360c4800480db 0x22bc451806d0d39) (w 0x4f2036c1190c76 0xea09ec59902a6 0xdb44d6815b04c2 0xc5c1b3415186d2)) (q (w 0x56e444856882a7 0x92a0aec64103e9 0x17fc532817f147e 0x29cc0e186630b7e) (w 0x10c407481fd058e 0xb20bac4f70916 0xea444e83a7012a 0x1e44503878e805b))))))) (q (q (q (q (q (q (w 0x2560ad877d000e 0x2520adc5710f1d 0x175406e418988a2 0x11143c3843b0f12) (w 0x63e0ad8791012a 0x23c0cd838102e1 0x149c110823704a2 0x43c533832f0496)) (q (w 0xc240a189f7146a 0x1874417866b0d76 0x19740f888550b7e 0x1de407486a90cc6) (w 0x10ac3bf86d1031e 0x122c1ec81890e0a 0xfe406e815b0f22 0x11143c3843b0f12))) (q (q (w 0x222c2b3408f812a 0x13f40ad8791000e 0x12047c08f0f1a 0xe7c2b640958322) (w 0x5613e8117002a 0x5438e82e30f49 0x51c0a8812b0526 0xdb40b4815f051a)) (q (w 0x1c0437f89c906d2 0x57c00a871f01f6 0xdb4144836902d2 0x43e146814702a2) (w 0xaac3b5805f01fd 0xa2c14088af12da 0x5444678015021e 0x5a40af828d028e)))) (q (q (q (w 0xae202fc36906da 0x22bc4b682ab047e 0x1c1a087c169119e 0x43c149801500be) (w 0x57c146814702a2 0x561b4836d02d2 0x1cfa02fc0a90acd 0x3ec02f8721019e)) (q (w 0xae411f813280bf 0x43c4e481fe821f 0x1e9402f81a305c6 0xa3407d81470472) (w 0xa241b4816902ae 0x5402e88cf06da 0x47416b40158322 0x34c087405f81fa))) (q (q (w 0x3542088154821f 0x19442988cf056a 0x55c00a810f00cb 0x561b6836902d2) (w 0x17a032c95b00c9 0x22bc09882b903c2 0x15a206ac8cf0316 0x19406a82930506)) (q (w 0x1d2c02f4015802a 0x17e4678293115e 0x3f408e895b05b1 0x17c42982b303c2) (w 0x56467801504e6 0x36429800d0d21 0x83202fc1ef0e15 0x764002406590fe))))) (q (q (q (q (w 0x5bc35d816481ab 0x26e442a83cb13a2 0x3a4354801b065e 0xfe42ac84330286) (w 0x1cf200dc0b30916 0xdcc00d808f1492 0x1f9c37b85d50f4a 0x25344f640fd8916)) (q (w 0x2744010410f897e 0x2cc49285c90562 0x1b2010c82f052e 0x38c010808f12ae) (w 0x203448389f707f2 0x231430885ef0ce6 0x1ae435f850301d6 0x10c424589ed0d82))) (q (q (w 0xabc09e82731046 0x4ac01e80fb0aba 0x86001871d0dee 0x20342ea8957103d) (w 0x288c1398823118a 0x5f201ec08f0ace 0x2034231806d8db2 0x5ac411848b118a)) (q (w 0x159c13985990862 0x1cf4001871d007a 0x3f2010c5030042 0xb5201ec71d01d6) (w 0x15c01683a90122 0x231c406803d08a2 0x72016c503103e 0xb540c6810111aa)))) (q (q (q (w 0x25fc02b83870752 0x1aa200ec50308a2 0xf6245852906ba 0xb400e871d046a) (w 0x1e9413985991046 0x7620d83990042 0x74a010c55f12e9 0x20fc0fe84c90ae2)) (q (w 0x1e22016c0e9102a 0x9bc482821513aa 0x17d417181fd09f6 0x6da048c0e9005a) (w 0x1f241cb859f02a6 0x6d448a813904d2 0x7d40d68a3f0c82 0x5fc40a80910422))) (q (q (w 0x7f401685f5008a 0x1f6c072803305c6 0xdea016c4fb01d2 0x11600980090022) (w 0x1bfa048c1d10009 0x1c3e640e38842 0x69c0fd40e59042 0x123c0ce84c50e9a)) (q (w 0x14a41f983ef0916 0x20fc07c80eb89f2 0x406467800481fb 0x281a08ec0dd11a1) (w 0x1c2c003871f01ba 0x1fc1b3411d823a 0x15c42ea871e8263 0x111438a8717023a)))))) (q (q (q (q (q (w 0x159c0f385690876 0x1c7c003870a8273 0x4e409ec5950b3e 0x50e09e893c8273) (w 0x2a3c35e85d10245 0x4e438381430e2e 0x15dc38480470e36 0x50e08e85710e3e)) (q (w 0x1e4132819306d5 0xf544a4884700e2 0x15cc08e85810842 0x24a44dd85210aee) (w 0x14840a187010512 0xc438040719376 0x15c438f813d10c2 0x11c38d8071000a))) (q (q (w 0x6600c800080e3 0x25e203cc05d0f0d 0x184430e85ff0032 0x7f409a81c10d1e) (w 0x1e5403987488033 0x476122800480e7 0x1b6231848b00d9 0xcca0a1c2310009)) (q (w 0xe5c35485890292 0x67c2a8829d09de 0x51e12d86290c7e 0x51c4888a1b0b4d) (w 0x7f407082c7053e 0x51e0ea800481c3 0x120a4c1e10009 0x1484002415183ae)))) (q (q (q (w 0x55628f800482a7 0x12030c0610009 0xa2400241578492 0x57e119800482b7) (w 0x120b2c5190009 0x8f4002416f850a 0x5f611f800482e3 0x120bfc2430009)) (q (w 0x2644002405b80b6 0x62e42180048313 0x120b4c1690009 0x18c002418d8dc6) (w 0x63e11c8a0280c7 0x120a6c14d0009 0x262c00241918c02 0x65e28b80048327))) (q (q (w 0x95a08dc11b0009 0x35c002419b8472 0x67611c883881af 0x120d1c2f50009) (w 0x26c0024097812e 0x5ee0bd80048137 0x1203ec07d0009 0x12c00240938126)) (q (w 0x1600a80048097 0x138a00ac2e3035d 0xa9402f4197832e 0x1f3c0038732835b) (w 0x6be03b821f04e6 0x6d638e80a90091 0x1da0dbc19f0f99 0x22e20d7c1af0b2e))))) (q (q (q (q (w 0x9e0b580271476 0x320dec45303f1 0x360de81010136 0x26e1c080b1127d) (w 0x202a058c00d0355 0x1d404441bd836e 0x3406c810113b6 0x205203ac103056a)) (q (w 0x1d6c17180270fd2 0x1240da814708c6 0x16642cf82b31046 0x40c15a80a3035e) (w 0x1a3409141c3801e 0x1d243e4843b08be 0x5ac478810d004e 0x6b439587cf08c6))) (q (q (w 0x2fc15d80a30386 0x6bc219819f056a 0x48e0c881b6804f 0x48c2cf8191103d) (w 0x1c3894027804e 0x9c091ca5f0f8e 0x5241594027801a 0x1c72013c02700ea)) (q (w 0x9c15a80cb027a 0x1c7444b869c80eb 0x1d4013859f0202 0x4f644c881e8197) (w 0xad405e81010d39 0x17c058859500ea 0x165438e80270196 0x9c065805f0162)))) (q (q (q (w 0x1c01787a6804f 0x21c2cf859500be 0xbe4508103004e 0x1d63ca819f0f39) (w 0x16543e7800d0459 0x5cc01440878b32 0x52434e809d11b6 0xbc15a82b3021a)) (q (w 0x167c0068101000a 0x162cf80270f4a 0x2502014c259144d 0x4340a48691013a) (w 0x1d447982b31092 0xbc04381ab000a 0x1615a800d004e 0x34002819f00b9))) (q (q (w 0x20c401489d8804f 0x1cac0b584630146 0x1402e82b50112 0x6bc013805f001a) (w 0x6d2013c0270f9e 0x17408185671062 0x14080800d056a 0x1d6400a87a2805f)) (q (w 0x24f427e82051026 0x4340678754802b 0xbc40a857701f6 0x6ea03ac005127a) (w 0x12432e8929105e 0x1d424583730d52 0x40415a80a3035e 0x1402e802f004e)))))))) (q (q (q (q (q (q (q (w 0xa203ac50b001a 0x1e7c0d4808782d6 0x24a422d810d0392 0xad405181af054e) (w 0x40c080800d00ba 0x9c002893d005e 0x2240da85668113 0x40c08082b500ea)) (q (w 0x142c006800500ba 0x219c4de836680eb 0x21c40b1867904d2 0x1d401389d50113) (w 0x52017c005005e 0x6bc15d85670a06 0x34002805d056a 0x1e8a006c02f0202))) (q (q (w 0xacc0c881470392 0x40c49e802f001a 0x360808005056a 0x3401380710e39) (w 0x3b2002c0051276 0x2cc37880370382 0x560328228801b 0xc6200cc4f70031)) (q (w 0x1cb439b81750916 0x9e17185570d8e 0x6c40e282b3011d 0x1962b989de805f) (w 0xe342448a670591 0x1c10e873e80eb 0x15aa04ec1190e56 0x1c39540b1894a)))) (q (q (q (w 0x1cf42cf85950e7e 0x1cf42c38830817b 0x33e05e80768197 0x1c39584530e79) (w 0x125a076c0cb0e7e 0x17543934101817a 0x24ec39b86ff004e 0x1cd4080873b127a)) (q (w 0x32c39f80cf01da 0x9e04e8721017a 0x41c19d816f06cd 0x256c013409d812a) (w 0x32e0c08076817b 0x116415b805b00fd 0x44c07780f302d2 0x16e0c180c90892))) (q (q (w 0x23a064c14d0bd1 0x7435b40cd819a 0x1124468875b108a 0x7403787ce803b) (w 0x760ac8007019a 0x2a2c3a9818500f1 0x564003801d101a 0x6616d8018803b)) (q (w 0x5640038a8b1275 0x28e4019801880df 0x12fc16d82950a52 0x16c1828026819f) (w 0x1e9401881a301f6 0x83c037815905de 0xa843e7405b803a 0x74067802300b6))))) (q (q (q (q (w 0x760ac80070206 0x1c3e7820901c9 0xbbc09e405b82b2 0x1bc224801d00b6) (w 0x207a00ec06f019a 0x39202dc89911a2 0x16e228805b1132 0x1be45080310eb5)) (q (w 0x39c3e740cd800a 0x33e13e8159000e 0x26640a809901e9 0x2641fc848b021d) (w 0xa5c29480190f4a 0x33404780230206 0x1d6c00387cf0dee 0x56400e805b019e))) (q (q (w 0x68c00c87a48133 0x1f3c37b81030a52 0x26407d875b000e 0x56402d80cd011e) (w 0x6629480188133 0x16c03788a10131 0x220c31f406f82b2 0x216408583970d46)) (q (w 0x13d425f8557107e 0x26434a804c8133 0x10c26b81c70372 0x13d425f839d10e2) (w 0xfcc0ae40438a52 0x216404588fb072e 0x19e433e883f0d32 0x13627a84bf0aae)))) (q (q (q (w 0x28d402684bb0085 0x155c2c5848f0b1a 0x64c3aa40438a52 0x10e2026c0731266) (w 0xdc40d382a30fda 0x13d425f855709b6 0x2162039c48f0a52 0x1cc33c883f034e)) (q (w 0xc9c26e804d0382 0x143c2bb851101f6 0xffc08880430a1a 0x162c0538a35000e) (w 0x14a42ab858d062e 0x10c49986ea8087 0xffc0888529146a 0x6143aa4043800e))) (q (q (w 0x1f2404e879f026a 0x1361ff81111266 0xfe42e682971521 0x22942e8839d009a) (w 0x10c35c86bd0d76 0x14a425f8557000e 0x167c01780888087 0x23c002805f0a22)) (q (w 0xbe00381030086 0x56402d806f003a 0x1d2200ec06f03d6 0xaf400e4043833e) (w 0x16e21a89f0809b 0x14443ad80470eb1 0x1c229874880df 0xb84039c75b02b2)))))) (q (q (q (q (q (w 0x22c10187488117 0x2243ac407380e6 0x6c42cf800500de 0x1d6c023875b0566) (w 0x22649e875480df 0x10c03788310eb5 0x9a021c0730ea6 0x54408d406f81a6)) (q (w 0x8601085f480e7 0x22e04b81510239 0x9a04bc22d0f9d 0x11b4013409988d6) (w 0x33609d8026814f 0x20342ca81b300f1 0x1b5203cc00702b2 0xce0198035023e))) (q (q (w 0xd6167806705a1 0x1f1a033c1a102cd 0x123400e407980f2 0x33e06d82a4803b) (w 0x102041c1df0105 0x2440cb404185b6 0x34e00181a28123 0x3aa036c42d00d9)) (q (w 0x155c07e40db8aae 0x6e16e801a81cb 0x2073c54f02f1 0x16640ac40018382) (w 0x3b619f815881d7 0x562077c34102b1 0x49401340f38686 0x3f6097802681eb)))) (q (q (q (w 0x9a080c121004d 0x11dc013410788f6 0x18603080268217 0x9a063c0c7004d) (w 0x30401340bf817e 0x43623c80268183 0x9a087c183004d 0x3440134113830e)) (q (w 0x4660bb802681a3 0x9a08dc137004d 0x4ac09340278266 0x36609580d8823b) (w 0x1f32070c55f01c1 0x3740028031112a 0x32e06e81450196 0x1d243e086cf0f99))) (q (q (w 0xf43e4843b113e 0x14a402f80050f2a 0x21bc234411f8196 0x48608f80cb12ae) (w 0x9dc2dc80310f99 0xad415981210e92 0x47e00281ef023e 0x384425412194de)) (q (w 0x7c441f85e30582 0x7f42fa85fd107a 0x66c02387ce81c3 0x7f407480e1042a) (w 0x1f2413c8795019e 0x63c27c8121127a 0x7bc3df86dd041e 0x17c0658433000a))))) (q (q (q (q (w 0x1d24537886080bf 0x1df202fc11f00be 0x1f3a065c05f0142 0x140c02f877d0142) (w 0x38622d87d8819f 0x2cc34186110595 0x1f3c25d80e985d2 0x1df406787490382)) (q (w 0x384513411f80be 0x28c40b640e18166 0x26c17684cd01c2 0x1b7421989d1032a) (w 0x3a428884fb0f7e 0xa5c158860f0b7a 0xffc08885770f52 0x2cc174811f0f9e))) (q (q (w 0x1d2402f877d0382 0x1f3c0888077019e 0x1de02f877d07fe 0x11443e781110ad1) (w 0x1c2c02f877d07fe 0x13f4065405f80ee 0x17e3e7805f0f9a 0x1de02f88c700f1)) (q (w 0x1ea204dc0f90bb5 0xf92065c577060a 0x30c03e40cf8aee 0x282c062841500c2) (w 0x83c28585110b0a 0x1f602f8079021a 0x14a447d80db0b15 0xb9c3ec821f11e2)))) (q (q (q (w 0x43401187bf0dba 0x219c41f805f00f2 0x12ec33e86990cf2 0x1f606584f500fa) (w 0x1de03e80770e91 0x15a402f844500f1 0x214002407d91e2 0x1f402f8079088a)) (q (w 0x17c03c81290f9a 0x174400b890080fb 0xb7c36086bd0c3a 0x1dc3e640178a52) (w 0x1df402f80790412 0x17c03c844500fa 0x15416a405f8f9e 0xbea02ac3a70742))) (q (q (w 0x161203bc11b02e2 0xac06c4079820e 0xae15982b5033a 0x1f607d8303011d) (w 0x21607980ef0075 0x6f2061c0f50d39 0x3161aa82b500de 0x32e0ed81cd0ccd)) (q (w 0x316002830d0189 0xd206cc4f30259 0xec06c87a30676 0x23044ff81190226) (w 0x6c42bb8831003e 0x167c03780c70e36 0x2fc065875904ea 0x3143e682b3056a))))))) (q (q (q (q (q (q (w 0x15cc25b401f800a 0x7e00f80a7020e 0x1be062804d0f99 0xac06284530f99) (w 0x2184037801f000a 0x207c06287cd0b3e 0xae089803a803f 0x46408981690261)) (q (w 0x3b401a406f812a 0x15dc18287b8806b 0x12dc00f878d00f2 0x12da04ac5730aea) (w 0x2542b981530aea 0x2542bb807c812b 0x1e3204ac59f003e 0x2543e6801f00ce))) (q (q (w 0x1de0808076803f 0xdb41b480f302d1 0x207a04ac0eb021e 0x3ac50a401f803e) (w 0x316075893a817f 0x1e92063c16503c5 0x29d426c40cb80de 0x1e3a06cc01f097e)) (q (w 0x36e3e78067000a 0x25c03380bd0f1d 0xc3406d40678f9e 0x19e41887cf00ce) (w 0x5205ec153018d 0x314033401591fe 0x3e00789f2818f 0x23c18188eb01f5)))) (q (q (q (w 0xdb4089808481b7 0x2184021408586ce 0x97c38e40e181d6 0x20c40708035034a) (w 0x7c03380c701b6 0x2a4222805c806b 0xd438e85670ad2 0x3ac06380db1062)) (q (w 0x464015403580ce 0x1d6c0ad8084818f 0x19c01a883101d6 0x254006871c810b) (w 0x214418880d0196 0x19c00f808f01d6 0x29c3574085806a 0x19fc05a8000812b))) (q (q (w 0xdc41e85bd0b76 0x1bc4304860f0c1a 0x118c05b84f712f2 0x19c0548a9a8003) (w 0x20c4062880d0e3a 0x127201bc067010a 0x20fc33f81350a6e 0x25e42fd86090c1a)) (q (w 0x12fc14a84fb0382 0x66424e408583fa 0x186445285bb0ba2 0x82053c4bf0c2a) (w 0x4140168a1f086e 0x7f404280a70082 0xba427d81c1097e 0x2fc0334021852a))))) (q (q (q (q (w 0xb601a8005006e 0xfa01ac0fd05f5 0xde1b683670226 0x27b2020c4f5003d) (w 0x19e3218221091e 0x72c0338a35072d 0x9ac41f886710b2 0x21c415483f30cf2)) (q (w 0x14440a58529097e 0x23c0e28023005a 0x1d6a033c041003e 0x12415a40a18142) (w 0x1c460805e8093 0x140c4518049005a 0xc6018801e8093 0xb403380490086))) (q (q (w 0xb400387e48093 0x12407b406781ba 0x126016800700be 0x205423180ad010d) (w 0x140c460880d0e3a 0x23c026804310de 0x124003805f061e 0xc3c047404d805a)) (q (w 0xa440a40498092 0x17c02680f68053 0x172026c02d000e 0xc4016405d8246) (w 0x10a026c04d0063 0x1342228049113e 0x140c00a40318062 0x56c087818d00ae)))) (q (q (q (w 0x12602f80030062 0x27c18282fb01f5 0x1a941bd80f1022a 0x5432f889d10fe) (w 0x56c002808f0096 0x1c02f80030062 0x1242818057005a 0x22741cc802d000e)) (q (w 0xc40ad85030096 0x15c016800700be 0xbc3a9400388a2 0xb400f80030eb6) (w 0x2294156840a8007 0x1b0435c8611105e 0x41c04a40158166 0x1c47c805e8093))) (q (q (w 0x6c35b404b805a 0x23c01687e70dee 0x1ada00dc031000a 0x39a026c02d146a) (w 0x13d405c83ed0372 0x17242e8837f0802 0x13435c86bd002a 0x13d425f8023052e)) (q (w 0x1f9c37b8529003e 0xc400283090866 0xaa00ac0b3005a 0x19c446d818d029e) (w 0x1e9400a80fb0476 0xc4002808f0036 0x1ada00ac71d00be 0x1c7400a816b00da)))))) (q (q (q (q (q (w 0x1c001804b101a 0xc4002808f005a 0x2f403c81e2802b 0x22200dc5730aea) (w 0x167c00d816b00da 0x1d6c3a98701011e 0x17c01880150086 0xe001802d000e)) (q (w 0x5606080d10d39 0x24a00dc00700bd 0x10e494802b8aea 0x12e19a836313fd) (w 0x12026c06112a9 0x1dc0b440578062 0xb94293862a80c3 0x219c35182990536))) (q (q (w 0x19f434c86790046 0x7c27d802d09b2 0x1bdc00c87a480db 0xffc001802d003e) (w 0xc4002808f00ce 0x4240bd80e28033 0x1de2cf857301f6 0x19c00182db1391)) (q (w 0x1c02f801900ee 0x14047802d07fe 0xbc38340778062 0xb400c8067003e) (w 0x343d2402f80ee 0xc0188005011e 0x3600f806707fe 0x120c4e889e5046d)))) (q (q (q (w 0xcc03bc4dd0be6 0x219c2f185bd0cfe 0x1824307860d107a 0x3454882970562) (w 0xba40ca837106fe 0x8c01784330166 0xc4002808f0382 0xc00f84fb005a)) (q (w 0x6fa017c06707fe 0x19c016801f0baa 0x45c029813e8067 0x1c7408784510066) (w 0xc4017806f0b3e 0xce016800700be 0x1ae4034814100e9 0x27441f686590bba))) (q (q (w 0x13ec0e0802308ba 0x167c37b82bb003e 0xb4003805f00de 0xcc17480b30866) (w 0xc0188005011e 0x14e017806707fe 0x183c15185e30b59 0x82c36482b10bf6)) (q (w 0x154c45e406985d2 0x14344f2806d0d06 0x37c02980690982 0x3ec41288db03e6) (w 0x1f9c37b82bb0382 0x17c017806f0b3e 0xba4059802d000e 0x23c0ca838106fe))))) (q (q (q (q (w 0xc27d8031000a 0x19c019843307fe 0x19fc03b4053803e 0x183443385e30b7a) (w 0xa5c15886090c1e 0xba40ca837f00a6 0x1f9c01984330166 0xbc037859f0dee)) (q (w 0x704011800700be 0xb40188005011e 0xffc001801f09f6 0x4383402f80ce) (w 0x19c00f800302f6 0xc4002808f005e 0x1c02f80190b3e 0xbc1f2802d07fe))) (q (q (w 0x60188005011e 0x17c38e80d307c9 0x23c017802d000e 0x660008031000a) (w 0x642cf809d0271 0x1c02f80310002 0x236c0064001805a 0x37c18280fb1522)) (q (w 0xba41f685dd0072 0x118c05b80010866 0xb4003805f005e 0xc4002808f0382) (w 0x7c03383ff0006 0x203400e871c8003 0x62c2b98048800f 0x3600080310246)))) (q (q (q (w 0x203200cc071003a 0x1c7400e802f8002 0x111420a40198032 0x50c01a81568067) (w 0x44c0b4803f0076 0x8404740358232 0xc400f87a5000a 0x3fa010c019005e)) (q (w 0xce407a82f70116 0xcc1b2802700f6 0xce018815b0312 0x50c03980c305f5) (w 0x46408983630076 0xdc0c480150066 0xce018815b009a 0x289440a8437002d))) (q (q (w 0x1d6c111803301f6 0x84002808f0f4a 0xc4016801f005e 0x5e00c810300ce) (w 0x18400a815f02ad 0x8ec0268035019a 0x860008234802b 0x19f434c80e511f5)) (q (w 0x1ea017c0d90cf2 0x105a00ac0150afa 0xac426d80a306fa 0xa5c10986090cf2) (w 0xc24285801501f6 0x70427d802d00ce 0x23c00c80210eb6 0x5c000880d000a))))))))) (q (q (q (q (q (w 0xbc00f84bf0062 0x843ad84fb0382 0x7c37b8005011e 0x560338031005a) (w 0x54006810d1251 0x187405780a4801b 0x2ec36083f30c22 0xa5c033801f00d6)) (q (w 0xc24047802d064e 0x142c0168067000a 0xc45488041001a 0x340158019002a) (w 0x1ba006c0150062 0xc400a800d0b3e 0x54c008836e801b 0x15d406b80630ae6))) (q (q (w 0x1f9c086859f1252 0x4018800d0fae 0xb12006c02d0036 0x19c006848b0136) (w 0x1adc3ad4015805a 0x6c0008007002a 0x11d44944007805a 0xb400d803102a6)) (q (w 0x540058674802f 0x1dac00480450022 0x15d42b980170026 0x6c00e80070013) (w 0x2ac0424007805a 0x3416d801f0e3a 0x6c00e80070012 0x1e02b808f005a)))) (q (q (q (w 0x6c01880650085 0x1e00387a5005a 0x48c00d817b07c9 0xb40188005011e) (w 0x212004c001001a 0x23c16d80091226 0x1c001879d000a 0x40338031003e)) (q (w 0x114c00d4003801a 0x261008007805a 0x1404783e50019 0x47417d400b8062) (w 0x26cc4d882630afe 0x6c006823b104a 0x83c00683e5005a 0x2c11d80808023))) (q (q (w 0xc4002808f0022 0x6c00e8009041e 0xe0038003005a 0x1404780cf1019) (w 0x3400080310006 0x2001c4fd0003 0xe2400040058a02 0x261c38000800f)) (q (w 0x2005c4e90001 0x255c000400d82aa 0x4e36780008023 0x200ac04f0001) (w 0x940004017925a 0x6e04180008033 0x200ec8990001 0x9b4000401f808e))))) (q (q (q (q (w 0x9604880008043 0x2015c0d50001 0x24005400180b6 0x260158005001a) (w 0x81c03f80c70319 0x56c01582271052 0x941bd4005800a 0x404c80d10182)) (q (w 0x1c0018399123a 0x6400480548003 0xc00384450002 0x5f40bf80168003) (w 0x9c00780508013 0xd940b780090192 0xf400988148013 0x1c74000880d0f4a))) (q (q (w 0x116c37289428017 0xc5c02583f9121a 0x2840098009102a 0xc0058567000a) (w 0x203438e8433011e 0x37c25c40058002 0xfe43d280099372 0x4c40a848b007a)) (q (w 0x2cc00281610226 0x1c7440684330612 0x604780230002 0xee41dd810b00b1) (w 0x1c222801900aa 0xf3c16a40058006 0x189434e801b002a 0x1f2003c287051e)))) (q (q (q (w 0x1c1b2400b866a 0x203401e87a504e2 0x1c7400180b1000a 0x1f2003c013102a) (w 0x1e9400580070102 0x2c4002880d007a 0x1c7400988150006 0x44c00440018002)) (q (w 0xfe43d2800102c2 0x122c40680b3007a 0x2c440a80050862 0xc38e83090026) (w 0xc54d808f0046 0x1e00882788003 0x1c7402e803d1029 0x1454d8007034a))) (q (q (w 0xc00080130162 0x600e8003011a 0xc00980291535 0x2034056846302d6) (w 0x74000871d0042 0x600188c101ee 0x4010801f012d 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h51 h56 h58 h62 h64 h89 h92 h100 h122 h123 h124 h125
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461467 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4129 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u51 Z935 51),Z2122,Z3524⟩,⟨Z334,Z1203,Z2379,Z3782⟩,⟨Z545,(R u30 Z1503 30),(R u100 Z2689 100),Z3940⟩,⟨Z795,Z1732,(R u125 Z3187 125),Z4021⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4157,(R u1 Z45 1),(R u1 Z45 1)⟩,Z999,(R (R Z2217 u105 105) u123 123),Z3591⟩,⟨(R u65 Z424 65),(R u57 Z1251 57),Z2439,Z3832⟩,⟨Z628,Z1563,Z2799,Z3960⟩,⟨(R u1 Z817 1),(R u100 Z1865 100),Z3306,Z4043⟩⟩,⟨⟨Z141,Z1115,(R u100 Z2260 100),Z3645⟩,⟨Z473,Z1362,(R u57 Z2493 57),Z3886⟩,⟨(R u7 Z713 7),Z1588,(R (R u56 Z2881 56) u64 64),Z3980⟩,⟨Z879,(R u101 Z1898 101),Z3351,Z4066⟩⟩,⟨⟨Z293,(R u71 Z1163 71),Z2340,Z3722⟩,⟨Z496,Z1400,(R (R Z2588 u113 113) u122 122),Z3913⟩,⟨Z758,Z1641,(R u57 Z3015 57),Z4000⟩,⟨Z907,(R u37 (R u7 Z1973 7) 37),Z3436,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4133,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,(R Z2140 u58 58),Z3563⟩,⟨(R u7 Z342 7),Z1219,Z2385,Z3787⟩,⟨Z552,(R u30 Z1511 30),(R u125 (R u101 Z2740 101) 125),Z3944⟩,⟨Z799,(R u100 Z1752 100),Z3231,Z4026⟩⟩,⟨⟨(R u65 Z67 65),(R Z1021 u92 92),(R (R Z2222 u105 105) u123 123),Z3608⟩,⟨Z451,Z1291,(R Z2456 u64 64),Z3841⟩,⟨(R Z651 u69 69),Z1568,(R u56 (R u51 Z2811 51) 56),Z3964⟩,⟨(R u65 Z840 65),(R u100 Z1869 100),Z3321,Z4050⟩⟩,⟨⟨(R Z164 u36 36),(R Z1126 u94 94),(R u124 Z2265 124),Z3666⟩,⟨Z479,Z1366,Z2541,Z3898⟩,⟨(R u7 Z725 7),Z1592,(R u57 Z2920 57),Z3984⟩,⟨Z885,(R u37 Z1907 37),Z3385,Z4071⟩⟩,⟨⟨(R u7 Z316 7),Z1182,Z2361,Z3756⟩,⟨Z503,Z1408,(R Z2593 u122 122),Z3922⟩,⟨Z770,(R (R Z1655 u92 92) u94 94),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4006⟩,⟨Z911,(R u101 (R u71 Z1999 71) 101),Z3446,(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,Z973,Z2156,Z3570⟩,⟨(R u71 Z367 71),(R Z1231 u120 120),Z2394,Z3803⟩,⟨Z572,(R (R u30 Z1524 30) u62 62),(R u56 Z2766 56),Z3949⟩,⟨Z803,Z1758,(R (R Z3235 u61 61) u64 64),Z4033⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1051,Z2230,Z3615⟩,⟨Z455,(R Z1312 u58 58),(R Z2461 u64 64),Z3868⟩,⟨Z691,Z1574,Z2821,Z3969⟩,⟨Z864,(R u37 Z1880 37),Z3325,Z4055⟩⟩,⟨⟨Z184,(R u7 Z1135 7),(R u124 (R u100 Z2269 100) 124),Z3708⟩,⟨Z484,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2551,Z3903⟩,⟨(R u71 Z739 71),Z1603,(R u57 Z2927 57),Z3989⟩,⟨Z897,(R u101 Z1937 101),Z3401,Z4078⟩⟩,⟨⟨(R u71 Z321 71),(R u56 Z1191 56),Z2368,Z3761⟩,⟨Z523,(R u30 Z1449 30),(R u51 Z2619 51),Z3926⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R u125 (R u121 Z3132 121) 125),Z4010⟩,⟨Z916,(R u56 Z2027 56),Z3495,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4147,(R u1 Z37 1),(R u1 Z37 1)⟩,Z994,(R Z2169 u122 122),Z3577⟩,⟨Z387,(R u57 Z1244 57),Z2430,Z3828⟩,⟨(R Z598 u92 92),Z1554,Z2788,Z3953⟩,⟨Z809,(R Z1817 u115 115),(R u124 Z3297 124),Z4039⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1076,(R u124 Z2255 124),Z3619⟩,⟨Z460,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2484,Z3882⟩,⟨(R Z703 u94 94),Z1582,(R u56 Z2869 56),Z3973⟩,⟨Z873,(R u101 Z1891 101),Z3333,Z4059⟩⟩,⟨⟨Z188,(R u7 Z1146 7),(R u101 Z2311 101),Z3715⟩,⟨Z488,Z1395,(R Z2563 u58 58),Z3907⟩,⟨(R u71 Z746 71),Z1611,(R u57 Z3011 57),Z3993⟩,⟨Z903,Z1957,Z3427,Z4086⟩⟩,⟨⟨(R u71 Z330 71),Z1199,Z2374,Z3775⟩,⟨Z535,(R u125 Z1488 125),(R u56 (R u51 Z2654 51) 56),(R Z3936 u62 62)⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),(R u125 (R u121 Z3143 121) 125),Z4017⟩,⟨Z922,(R u57 Z2067 57),Z3510,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,Z938,Z2124,Z3545⟩,⟨(R u7 Z339 7),Z1209,Z2381,Z3783⟩,⟨Z546,(R u30 Z1505 30),(R u124 (R u100 Z2693 100) 124),Z3941⟩,⟨Z796,(R Z1735 u36 36),(R u125 Z3192 125),Z4023⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4167 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1002,(R (R Z2219 u105 105) u123 123),Z3595⟩,⟨Z440,(R u57 Z1253 57),Z2440,Z3833⟩,⟨Z629,Z1564,(R Z2802 u120 120),Z3961⟩,⟨(R u1 Z825 1),(R u100 Z1866 100),(R u124 Z3309 124),Z4044⟩⟩,⟨⟨Z155,Z1118,(R u124 Z2261 124),Z3651⟩,⟨Z476,Z1363,(R u57 Z2497 57),Z3895⟩,⟨(R u7 Z714 7),Z1589,(R (R u56 Z2883 56) u64 64),Z3981⟩,⟨Z880,(R u101 Z1899 101),Z3353,Z4068⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1167 71),Z2342,Z3724⟩,⟨Z497,Z1402,(R (R Z2589 u113 113) u122 122),Z3914⟩,⟨Z764,Z1642,(R u124 Z3095 124),Z4001⟩,⟨Z908,(R u37 (R u7 Z1974 7) 37),Z3437,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z966 u115 115),(R Z2141 u58 58),Z3564⟩,⟨(R u7 Z344 7),Z1220,Z2388,Z3789⟩,⟨Z569,(R u30 Z1512 30),Z2753,Z3945⟩,⟨Z800,(R u100 Z1753 100),(R (R Z3232 u61 61) u64 64),Z4027⟩⟩,⟨⟨(R u65 Z69 65),(R Z1022 u92 92),Z2223,Z3610⟩,⟨Z452,(R u30 Z1293 30),(R Z2458 u64 64),Z3854⟩,⟨Z652,Z1569,(R u56 (R u51 Z2813 51) 56),Z3965⟩,⟨(R u65 Z843 65),(R u100 Z1870 100),Z3322,Z4051⟩⟩,⟨⟨Z181,(R Z1127 u94 94),(R u124 (R u100 Z2266 100) 124),Z3670⟩,⟨Z480,Z1367,Z2545,Z3899⟩,⟨Z728,Z1597,(R u57 Z2921 57),Z3985⟩,⟨Z891,(R u37 Z1910 37),Z3386,Z4072⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u56 Z1186 56),Z2362,Z3758⟩,⟨Z514,Z1411,(R u51 Z2615 51),Z3923⟩,⟨Z771,(R Z1656 u94 94),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4007⟩,⟨Z912,(R u101 (R u71 Z2000 71) 101),Z3465,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4141,(R u65 Z33 65),(R u65 Z33 65)⟩,Z975,(R (R Z2164 u105 105) u122 122),Z3572⟩,⟨(R u71 Z368 71),(R Z1233 u120 120),Z2401,Z3823⟩,⟨(R Z595 u92 92),(R (R u30 Z1525 30) u62 62),(R u56 Z2769 56),Z3950⟩,⟨Z806,Z1763,(R Z3262 u123 123),Z4034⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1054,Z2236,Z3616⟩,⟨Z456,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2474,Z3875⟩,⟨(R Z699 u94 94),Z1577,(R (R Z2855 u115 115) u120 120),Z3970⟩,⟨Z866,(R u37 (R Z1888 u5 5) 37),Z3327,Z4056⟩⟩,⟨⟨(R u100 Z185 100),(R u7 Z1137 7),(R u37 Z2278 37),Z3710⟩,⟨Z485,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2557,Z3904⟩,⟨(R u71 Z740 71),Z1605,(R u57 Z2928 57),Z3990⟩,⟨Z899,(R u101 Z1939 101),Z3422,Z4082⟩⟩,⟨⟨(R u71 Z322 71),Z1193,Z2370,Z3762⟩,⟨Z525,(R u30 Z1450 30),Z2647,Z3927⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),(R u125 (R u121 Z3136 121) 125),Z4011⟩,⟨Z917,(R u56 Z2031 56),Z3506,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4151 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,Z995,Z2170,Z3578⟩,⟨Z410,(R u57 Z1245 57),Z2432,Z3829⟩,⟨Z602,Z1557,Z2796,Z3954⟩,⟨Z810,(R u100 Z1854 100),Z3300,Z4040⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u30 Z1087 30),(R u124 (R u100 Z2257 100) 124),Z3620⟩,⟨Z467,Z1341,Z2485,Z3883⟩,⟨(R Z704 u94 94),Z1584,(R u56 Z2875 56),Z3974⟩,⟨Z875,(R u101 Z1892 101),Z3335,(R Z4063 u62 62)⟩⟩,⟨⟨Z287,(R u7 Z1149 7),Z2329,Z3716⟩,⟨Z490,Z1396,(R Z2565 u58 58),Z3908⟩,⟨(R u71 Z748 71),(R u30 Z1617 30),(R u57 Z3012 57),(R Z3997 u62 62)⟩,⟨Z904,Z1958,Z3432,Z4087⟩⟩,⟨⟨(R u71 Z331 71),(R u56 Z1200 56),Z2375,Z3776⟩,⟨Z538,(R (R Z1494 u89 89) u94 94),(R u56 Z2660 56),Z3937⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),(R u125 (R u121 Z3144 121) 125),Z4018⟩,⟨(R u51 Z924 51),(R u57 Z2070 57),Z3512,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,Z2132,Z3547⟩,⟨(R u7 Z340 7),Z1210,Z2382,Z3784⟩,⟨Z548,(R u30 Z1506 30),(R u37 Z2712 37),Z3942⟩,⟨Z797,(R u100 Z1749 100),(R (R Z3210 u94 94) u122 122),Z4024⟩⟩,⟨⟨(R u65 Z64 65),(R Z1017 u92 92),(R (R Z2220 u105 105) u123 123),Z3599⟩,⟨Z444,(R u57 Z1254 57),Z2444,Z3835⟩,⟨Z631,Z1565,(R u56 (R u51 Z2807 51) 56),Z3962⟩,⟨(R u1 Z827 1),(R u100 Z1867 100),(R Z3314 u120 120),(R Z4048 u62 62)⟩⟩,⟨⟨Z158,(R Z1123 u94 94),(R u124 (R u100 Z2263 100) 124),Z3663⟩,⟨Z477,Z1364,(R u57 (R u51 Z2499 51) 57),Z3896⟩,⟨(R u7 Z722 7),Z1590,(R (R u56 Z2884 56) u64 64),Z3982⟩,⟨Z882,(R u101 (R Z1904 u69 69) 101),Z3382,Z4069⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1169 71),Z2344,Z3733⟩,⟨Z499,Z1405,(R (R Z2591 u113 113) u122 122),Z3918⟩,⟨Z765,(R (R Z1653 u92 92) u94 94),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4002⟩,⟨Z909,(R u101 (R u71 Z1988 71) 101),Z3439,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4138 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z969 u115 115),(R Z2142 u58 58),Z3568⟩,⟨(R u71 Z362 71),Z1222,Z2389,Z3791⟩,⟨Z570,(R u30 Z1514 30),(R u56 Z2754 56),Z3946⟩,⟨Z801,(R u100 Z1754 100),(R (R Z3233 u61 61) u64 64),Z4028⟩⟩,⟨⟨(R u65 Z70 65),Z1038,Z2224,Z3613⟩,⟨Z453,(R u30 Z1300 30),(R Z2459 u64 64),Z3861⟩,⟨(R u30 Z668 30),Z1571,(R u56 Z2815 56),Z3966⟩,⟨(R u65 Z849 65),(R u37 Z1873 37),Z3323,Z4052⟩⟩,⟨⟨(R u100 Z182 100),(R Z1128 u94 94),(R u100 Z2267 100),Z3691⟩,⟨Z482,(R (R Z1388 u89 89) u92 92),Z2547,Z3900⟩,⟨(R u71 Z733 71),Z1598,(R u57 Z2922 57),Z3986⟩,⟨Z892,(R u101 Z1932 101),Z3388,Z4073⟩⟩,⟨⟨(R u71 Z319 71),Z1187,Z2365,Z3759⟩,⟨Z519,(R Z1419 u60 60),(R u51 Z2616 51),Z3924⟩,⟨Z774,(R (R Z1658 u92 92) u94 94),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z4008⟩,⟨Z913,Z2011,Z3469,Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4145 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z992,(R (R Z2166 u105 105) u122 122),Z3574⟩,⟨(R u71 Z369 71),(R u57 Z1239 57),Z2406,Z3826⟩,⟨(R Z596 u92 92),(R (R u30 Z1526 30) u62 62),Z2784,Z3951⟩,⟨Z807,Z1765,(R u124 Z3291 124),Z4035⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1072 u69 69),(R u100 Z2251 100),Z3617⟩,⟨Z458,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2481,Z3880⟩,⟨(R Z701 u94 94),Z1580,(R u56 Z2862 56),Z3971⟩,⟨Z868,(R u101 Z1889 101),Z3328,Z4057⟩⟩,⟨⟨(R u100 Z186 100),(R u7 Z1139 7),(R Z2299 u61 61),Z3712⟩,⟨Z486,(R (R Z1392 u92 92) u123 123),Z2560,Z3905⟩,⟨(R u71 Z742 71),Z1606,(R (R (R u57 Z2929 57) u58 58) u61 61),Z3991⟩,⟨Z901,(R u101 Z1940 101),Z3424,Z4084⟩⟩,⟨⟨(R u71 Z327 71),(R u56 Z1195 56),Z2372,Z3763⟩,⟨Z529,(R Z1473 u61 61),(R u56 (R u51 Z2648 51) 56),Z3928⟩,⟨Z782,(R u37 (R u1 Z1677 1) 37),(R u125 (R u121 Z3137 121) 125),(R Z4015 u62 62)⟩,⟨Z919,(R Z2033 u36 36),Z3508,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,Z996,Z2191,Z3579⟩,⟨(R u65 Z415 65),(R u57 Z1248 57),Z2434,Z3830⟩,⟨Z605,Z1560,Z2797,(R Z3958 u62 62)⟩,⟨Z811,(R u100 Z1859 100),(R u124 Z3302 124),Z4041⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1105,(R u100 Z2258 100),Z3632⟩,⟨Z469,Z1349,Z2486,Z3884⟩,⟨Z705,Z1585,(R u56 Z2878 56),(R Z3978 u62 62)⟩,⟨Z877,(R u101 Z1895 101),Z3337,Z4064⟩⟩,⟨⟨Z289,(R u71 Z1158 71),Z2330,Z3718⟩,⟨Z491,Z1397,(R Z2567 u58 58),Z3909⟩,⟨(R u71 Z749 71),Z1623,(R u57 (R u51 Z3013 51) 57),Z3998⟩,⟨Z905,(R u37 (R u7 Z1962 7) 37),Z3433,Z4088⟩⟩,⟨⟨(R u71 Z332 71),(R u56 Z1201 56),Z2376,Z3778⟩,⟨Z540,(R u30 Z1501 30),(R u124 (R u100 Z2687 100) 124),Z3938⟩,⟨Z791,Z1712,(R u125 (R u121 Z3149 121) 125),Z4019⟩,⟨(R u51 Z926 51),(R u57 Z2074 57),Z3514,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,Z948,(R Z2138 u58 58),Z3548⟩,⟨(R u7 Z341 7),Z1213,Z2383,Z3786⟩,⟨Z549,(R u30 Z1508 30),(R Z2722 u61 61),Z3943⟩,⟨Z798,(R u100 Z1750 100),Z3211,Z4025⟩⟩,⟨⟨(R u65 Z66 65),(R Z1018 u92 92),(R Z2221 u123 123),Z3602⟩,⟨Z450,Z1288,Z2453,Z3837⟩,⟨(R Z647 u69 69),Z1566,(R u56 Z2808 56),Z3963⟩,⟨Z833,(R u100 Z1868 100),Z3319,Z4049⟩⟩,⟨⟨(R Z163 u36 36),(R Z1124 u94 94),(R u100 Z2264 100),Z3665⟩,⟨Z478,Z1365,(R u57 (R u51 Z2503 51) 57),Z3897⟩,⟨(R u7 Z723 7),Z1591,(R (R u56 Z2885 56) u64 64),Z3983⟩,⟨Z884,(R u37 Z1906 37),Z3384,Z4070⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1172 71),Z2359,Z3750⟩,⟨Z500,Z1406,(R (R Z2592 u113 113) u122 122),Z3920⟩,⟨Z769,(R (R Z1654 u92 92) u94 94),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4004⟩,⟨Z910,(R u101 (R u71 Z1997 71) 101),Z3443,(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4139,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R Z2143 u58 58),Z3569⟩,⟨(R u71 Z363 71),Z1225,Z2392,Z3792⟩,⟨Z571,(R u30 Z1517 30),(R u56 Z2765 56),Z3947⟩,⟨Z802,Z1755,(R (R Z3234 u61 61) u64 64),(R Z4032 u62 62)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1046 u5 5),Z2227,Z3614⟩,⟨Z454,(R u30 Z1305 30),(R Z2460 u64 64),Z3866⟩,⟨Z680,Z1572,(R u51 Z2817 51),Z3967⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1879 37),Z3324,Z4054⟩⟩,⟨⟨(R u100 Z183 100),Z1129,(R u124 Z2268 124),Z3707⟩,⟨Z483,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2548,Z3902⟩,⟨(R u71 Z736 71),Z1600,(R u57 Z2926 57),Z3988⟩,⟨Z895,(R u101 Z1934 101),Z3390,(R Z4077 u62 62)⟩⟩,⟨⟨(R u71 Z320 71),(R u56 Z1189 56),Z2367,Z3760⟩,⟨Z522,Z1447,(R u51 Z2618 51),Z3925⟩,⟨Z776,Z1659,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4009⟩,⟨Z914,(R u56 Z2025 56),Z3486,Z4114⟩⟩⟩,⟨⟨⟨⟨Z35,Z4146,Z35,Z35⟩,Z993,(R (R Z2167 u105 105) u122 122),Z3575⟩,⟨(R u71 Z370 71),(R u57 Z1242 57),Z2414,Z3827⟩,⟨(R Z597 u92 92),Z1553,Z2786,Z3952⟩,⟨Z808,(R Z1787 u36 36),(R u124 Z3296 124),Z4037⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1075 u69 69),(R u124 Z2252 124),Z3618⟩,⟨Z459,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2482,Z3881⟩,⟨(R Z702 u94 94),Z1581,(R u56 Z2863 56),Z3972⟩,⟨Z871,(R u101 Z1890 101),Z3331,Z4058⟩⟩,⟨⟨(R u100 Z187 100),(R u7 Z1143 7),(R u125 (R u101 Z2310 101) 125),Z3713⟩,⟨Z487,(R (R Z1393 u89 89) u123 123),(R Z2562 u58 58),Z3906⟩,⟨(R u71 Z745 71),(R u30 Z1608 30),(R u57 (R u51 Z3010 51) 57),Z3992⟩,⟨Z902,(R u101 Z1941 101),Z3425,Z4085⟩⟩,⟨⟨(R u71 Z328 71),(R u56 Z1197 56),Z2373,Z3764⟩,⟨Z531,Z1487,(R u51 Z2651 51),(R Z3935 u62 62)⟩,⟨Z787,(R u37 (R u1 Z1678 1) 37),(R u125 (R u121 Z3138 121) 125),Z4016⟩,⟨(R u51 Z921 51),(R Z2061 u120 120),Z3509,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4156 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,Z997,Z2193,Z3585⟩,⟨(R u65 Z418 65),(R u57 Z1250 57),Z2435,Z3831⟩,⟨(R Z621 u5 5),Z1562,Z2798,Z3959⟩,⟨(R u1 Z814 1),(R u100 Z1863 100),(R u124 Z3303 124),Z4042⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1114,(R u124 Z2259 124),Z3644⟩,⟨Z472,Z1353,(R u57 (R u51 Z2490 51) 57),Z3885⟩,⟨(R u7 Z710 7),Z1586,(R (R u56 Z2880 56) u64 64),Z3979⟩,⟨Z878,(R u101 Z1896 101),Z3339,Z4065⟩⟩,⟨⟨Z290,(R u71 Z1161 71),Z2333,Z3719⟩,⟨Z493,Z1399,Z2580,Z3910⟩,⟨(R u71 Z751 71),(R Z1631 u64 64),(R u57 (R u51 Z3014 51) 57),Z3999⟩,⟨Z906,(R u37 (R u7 Z1971 7) 37),Z3434,Z4089⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u56 Z1202 56),Z2378,Z3780⟩,⟨Z541,(R u30 Z1502 30),(R u124 Z2688 124),Z3939⟩,⟨Z794,Z1729,(R u125 (R u121 Z3150 121) 125),Z4020⟩,⟨(R u51 Z932 51),Z2117,Z3515,(R Z4128 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
