import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2373421 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543273516) (lf 57349) (lf 57349)) (lf 11611185285) (lf 1794253) (lf 2023603)) (node (node (lf 253969) (lf 983107) (lf 253969) (lf 253969)) (lf 7449600047) (lf 8043744303020015894674) (lf 3195139)) (node (lf 954862087519223940) (lf 30239992635415) (lf 12839492372788973043788) (lf 3195211)) (node (lf 10805829783) (lf 9371810785588483047582) (lf 1958055) (lf 15033171975))) (node (node (node (lf 1089541) (lf 12080185396) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 6241755149) (lf 8523849851)) (node (node (lf 1695919) (lf 14228774996) (lf 1695919) (lf 1695919)) (lf 62126769446959) (lf 52232641470535) (lf 3211535)) (node (lf 118208171548823) (lf 101717107974297) (lf 139103053652125) (lf 3211615)) (node (lf 53330676293657) (lf 869299194036617376) (lf 1941613) (lf 10201096216))) (node (node (node (lf 319495) (lf 116560447045686) (lf 319495) (lf 319495)) (lf 15771984035) (lf 909391) (lf 17181941996)) (node (node (lf 11879587985) (lf 14228062292) (lf 11879587985) (lf 11879587985)) (lf 105564995961004) (lf 9076770979996205891734) (lf 3178789)) (node (lf 12416393353) (lf 68723839311917) (lf 140202833862875) (lf 3309935)) (node (lf 123705863938193) (lf 42336097181701) (lf 1135037413930401964) (lf 12886179904))) (node (node (node (lf 79791760533807327459983364) (lf 12885884992) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 95119232770189) (lf 101553901350691461298487312) (lf 1153061708850118878)) (node (node (lf 12147990675) (lf 17046683768) (lf 12147990675) (lf 12147990675)) (lf 12282388627) (lf 14832853203) (lf 3309885)) (node (lf 14832345243) (lf 11732696719620923834398) (lf 53332622934048) (lf 12214255623)) (node (lf 801734203301724323) (lf 44535120437257) (lf 62129789829168) (lf 12885426216)))) (node (node (node (node (lf 286739) (lf 13892943916) (lf 286739) (lf 286739)) (lf 30239321546787) (lf 1794243) (lf 8523817079)) (node (node (lf 385055) (lf 17046683715) (lf 385055) (lf 385055)) (lf 11745452199) (lf 6174711890) (lf 3285391)) (node (lf 47830433718291) (lf 531458844581576726) (lf 139103053766869) (lf 3342667)) (node (lf 12819095707) (lf 35738356162593) (lf 1925227) (lf 983047))) (node (node (node (lf 2483134469) (lf 117659824472116) (lf 2483134469) (lf 2483134469)) (lf 26391030841352) (lf 15906513101) (lf 8523833435)) (node (node (lf 2214731789) (lf 15034081376) (lf 2214731789) (lf 2214731789)) (lf 35737416605713) (lf 531476438915366982) (lf 3326223)) (node (lf 6715326495144419672198) (lf 105565532897432) (lf 53332690034775) (lf 3342687)) (node (lf 10625756967207516225560) (lf 9445602264933327044768) (lf 68727060930637) (lf 13892780056))) (node (node (node (lf 1368199) (lf 12214796342) (lf 1368199) (lf 1368199)) (lf 59926672416805) (lf 1958095) (lf 2089087)) (node (node (lf 3422740499) (lf 14362214486) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 119311441764505) (lf 3211559)) (node (lf 155037179559963) (lf 1423205656265465900) (lf 140202833862815) (lf 3219847)) (node (lf 123708011454617) (lf 11953868503918561476612) (lf 69826572574767) (lf 1278031))) (node (node (node (lf 83572078723204) (lf 1597512) (lf 83572078723204) (lf 83572078723204)) (lf 792728653582860428) (lf 5839167571) (lf 1148553160883421374)) (node (lf 12147990681) (lf 33538661834789) (lf 14698569883) (lf 3277119)) (node (lf 990879889489084556) (lf 12953575583) (lf 123710025179297) (lf 1597447)) (node (lf 29140078338083) (lf 43985364631560) (lf 1007735) (lf 647208)))) (node (node (node (node (lf 1335429) (lf 11543642156) (lf 1335429) (lf 1335429)) (lf 100617059360931) (lf 1679437) (lf 8523800631)) (node (node (lf 1187975) (lf 14227767368) (lf 1187975) (lf 1187975)) (lf 16040583343) (lf 14564368595) (lf 3178761)) (node (lf 47832446984211) (lf 135802505339063) (lf 139103322218709) (lf 3342673)) (node (lf 14966841503) (lf 35738289045536) (lf 7449960547) (lf 17046683655))) (node (node (node (lf 1155205) (lf 138550545711156) (lf 1155205) (lf 1155205)) (lf 1342130966160039970) (lf 15906611405) (lf 68727731888189)) (node (node (lf 5435957257) (lf 1695864) (lf 5435957257) (lf 5435957257)) (lf 62126769446953) (lf 119311441748167) (lf 3162395)) (node (lf 2147688470) (lf 104465551409306) (lf 69825498701855) (lf 3342691)) (node (lf 123705863954589) (lf 581699) (lf 13429788191944845393964) (lf 10201464856))) (node (node (node (lf 22541666164741) (lf 13087801408) (lf 22541666164741) (lf 22541666164741)) (lf 3984766962290204688420) (lf 62128917192781) (lf 69826438225983)) (node (node (lf 1466515) (lf 15033303136) (lf 1466515) (lf 1466515)) (lf 3691405347) (lf 119311374647448) (lf 3244331)) (node (lf 10671579283) (lf 35738356211759) (lf 9371954918371161129118) (lf 1277959)) (node (lf 6644080675) (lf 954875284410613892) (lf 17114718443) (lf 15033663584))) (node (node (node (lf 95117487743109) (lf 14227767363) (lf 95117487743109) (lf 95117487743109)) (lf 1062946280693858444) (lf 5839151123) (lf 141304224555201)) (node (lf 14295670937) (lf 4026966052) (lf 68725987057755) (lf 3227973)) (node (lf 4228128799) (lf 140200686117047) (lf 9445746397716005191840) (lf 1105992)) (node (lf 29140078338053) (lf 876621) (lf 1007715) (lf 15033172008)))) (node (node (node (node (lf 1335443) (lf 100067638165556) (lf 1335443) (lf 1335443)) (lf 819750800901554310) (lf 5436448781) (lf 17114783927)) (node (node (lf 1302663) (lf 983112) (lf 1302663) (lf 1302663)) (lf 35737416622125) (lf 14564368581) (lf 3195149)) (node (lf 84023517546408279848181766) (lf 9076626847213796245654) (lf 139103322218653) (lf 3244381)) (node (lf 53328528793625) (lf 141300197744825) (lf 16040960235) (lf 94568200896536))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (lf 129204227498147) (lf 1695823) (lf 68727664771132)) (node (node (lf 2951695242168969035784) (lf 17047347326) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 91882494582086001678942224) (lf 118211661586583) (lf 3244321)) (node (lf 10805780631) (lf 11946770586) (lf 105784551419033653416149022) (lf 3162479)) (node (lf 88521223381137) (lf 1630403) (lf 16980484301) (lf 1277992))) (node (node (node (lf 40133852274697) (lf 116561118134336) (lf 40133852274697) (lf 40133852274697)) (lf 3984766962290204639244) (lf 62127843385361) (lf 572024230268092478)) (node (node (lf 14161240211) (lf 983152) (lf 14161240211) (lf 14161240211)) (lf 12148170915) (lf 6376104027) (lf 3178813)) (node (lf 10805813403) (lf 69823350956063) (lf 53332690051105) (lf 11543085063)) (node (lf 11208532131) (lf 963883583311200390) (lf 62129856946225) (lf 17046929534))) (node (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 14295916691) (lf 141304291655872)) (node (lf 14295670917) (lf 101167217918116) (lf 68725987057741) (lf 3260743)) (node (lf 4228112407) (lf 12819292319) (lf 1941701) (lf 14227767303)) (node (lf 11611185315) (lf 876635) (lf 811059) (lf 17046683688))))) (node (node (node (node (node (lf 286725) (lf 13087637548) (lf 286725) (lf 286725)) (lf 12148056197) (lf 1925325) (lf 1728691)) (node (node (lf 385041) (lf 1597560) (lf 385041) (lf 385041)) (lf 11879702699) (lf 1744981) (lf 3227907)) (node (lf 1237015) (lf 34638307581975) (lf 123709890978005) (lf 3244363)) (node (lf 12819112095) (lf 1581121) (lf 1630375) (lf 15033491552))) (node (node (node (lf 872488965) (lf 12080242740) (lf 872488965) (lf 872488965)) (lf 216195324652584968) (lf 7315496973) (lf 8389615723)) (node (node (lf 927837191354318982) (lf 14362001487) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605737) (lf 52232641470487) (lf 3244303)) (node (lf 118209782161559) (lf 106115288719513) (lf 9298167940976811344076) (lf 3244383)) (node (lf 53330676293649) (lf 1153027620231119024) (lf 68727060930667) (lf 13087473688))) (node (node (node (lf 581639) (lf 117659958689846) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 1712335) (lf 17181941980)) (node (node (lf 14027202705) (lf 138552693194836) (lf 14027202705) (lf 14027202705)) (lf 97318457409680) (lf 9076798002144061472918) (lf 3195173)) (node (lf 14564139161) (lf 68723570810925) (lf 123710025195679) (lf 3342703)) (node (lf 123708011454621) (lf 46734143692805) (lf 1957999) (lf 1278019))) (node (node (node (lf 79791760605864921497911300) (lf 138551351017536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130303739125925) (lf 123709085556881) (lf 1153061708850118846)) (node (node (lf 14295474323) (lf 139654889193596) (lf 14295474323) (lf 14295474323)) (lf 1466531) (lf 14832853147) (lf 3326269)) (node (lf 121506572230797) (lf 11732696719070564040734) (lf 53332622835744) (lf 12214919222)) (node (lf 1351717) (lf 43985364631620) (lf 508967238280806448) (lf 548904)))) (node (node (node (node (lf 9518817198302440767492) (lf 116559775957036) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724216359) (lf 1925315) (lf 8121147479)) (node (node (lf 647199) (lf 17047249022) (lf 647199) (lf 647199)) (lf 12819226795) (lf 5704925252) (lf 3293443)) (node (lf 30238650343447) (lf 531454995955236886) (lf 121510733455517) (lf 3178833)) (node (lf 14966579355) (lf 35738221944865) (lf 7449976939) (lf 1106040))) (node (node (node (lf 4630814725) (lf 123157382692916) (lf 4630814725) (lf 4630814725)) (lf 26391030824968) (lf 14832738501) (lf 13946306041455445885018)) (node (node (lf 5435957261) (lf 917583) (lf 5435957261) (lf 5435957261)) (lf 62126769446957) (lf 531476438915366934) (lf 3211543)) (node (lf 7895918115861830975622) (lf 105565532881048) (lf 69825498701915) (lf 3195235)) (node (lf 10625756967207516225552) (lf 1153027619828400288) (lf 68727060930605) (lf 116558433779736))) (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (lf 59927477755949) (lf 1712209) (lf 69827243663423)) (node (node (lf 369322658980085779) (lf 14362280022) (lf 369322658980085779) (lf 369322658980085779)) (lf 3691421747) (lf 123709622509721) (lf 3227943)) (node (lf 10671595675) (lf 1423205656064065580) (lf 140202699612375) (lf 3277179)) (node (lf 123708011454609) (lf 14295867589) (lf 69826438324271) (lf 1695900))) (node (node (node (lf 1207006482650996740) (lf 1695811) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1062946280693907620) (lf 6107603027) (lf 141304359002337)) (node (lf 14295474329) (lf 32988906012708) (lf 999920078253867162) (lf 3350935)) (node (lf 1302559) (lf 17114341567) (lf 141302345490641) (lf 1105987)) (node (lf 29140078370853) (lf 43985364615176) (lf 974947) (lf 1695784)))) (node (node (node (node (lf 1597573) (lf 11543707692) (lf 1597573) (lf 1597573)) (lf 11745419427) (lf 5436448837) (lf 7986667575)) (node (node (lf 1302673) (lf 14362001480) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 121510330785989) (lf 3227913)) (node (lf 47832447049751) (lf 7010591510958326464662) (lf 123709890928797) (lf 3342675)) (node (lf 8191210140627843104918) (lf 35738154827808) (lf 8255299691) (lf 17046757502))) (node (node (node (lf 13221601413) (lf 139650057355316) (lf 13221601413) (lf 13221601413)) (lf 96218878664867) (lf 14832738445) (lf 68726792364093)) (node (node (lf 3288604689) (lf 16912449615) (lf 3288604689) (lf 3288604689)) (lf 62125695639569) (lf 122610110881991) (lf 3277083)) (node (lf 1677901832) (lf 12752142506) (lf 69825364451415) (lf 3178861)) (node (lf 106113677910169) (lf 680003) (lf 16980484331) (lf 10201530392))) (node (node (node (lf 40133852209157) (lf 12885491776) (lf 40133852209157) (lf 40133852209157)) (lf 3984712917445207425036) (lf 53331750395921) (lf 572024230805094494)) (node (node (lf 1728659) (lf 15033368672) (lf 1728659) (lf 1728659)) (lf 3691405331) (lf 123159866687640) (lf 3309867)) (node (lf 14698143899) (lf 35738356211743) (lf 9371954918370892693662) (lf 1278087)) (node (lf 2886000675) (lf 1630279) (lf 17114718383) (lf 1278064))) (node (node (node (lf 95118293082253) (lf 14228676692) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 102157552558725185994768402) (lf 141304291885280)) (node (lf 12147990661) (lf 12416622771) (lf 68725718605909) (lf 3342661)) (node (lf 6375612447) (lf 140200686117039) (lf 9445746397716005126304) (lf 1695751)) (node (lf 10773096719422698307588) (lf 745551) (lf 1007699) (lf 917544)))) (node (node (node (node (lf 1597587) (lf 105565196386356) (lf 1597587) (lf 1597587)) (lf 26940786663461) (lf 6241755205) (lf 2023639)) (node (node (lf 1433735) (lf 16912449608) (lf 1433735) (lf 1433735)) (lf 62125695688749) (lf 14832804037) (lf 3244301)) (node (lf 84023517546408279781031942) (lf 9076653869361651826838) (lf 139103053717709) (lf 3277149)) (node (lf 53330676293663) (lf 141300197744817) (lf 15906726059) (lf 98966247473176))) (node (node (node (lf 1105927) (lf 12214403126) (lf 1105927) (lf 1105927)) (lf 15772000427) (lf 663631) (lf 68726725247036)) (node (node (lf 10805715085) (lf 117661971955796) (lf 10805715085) (lf 10805715085)) (lf 91882494649641645491191824) (lf 9076798002144061571270) (lf 3277089)) (node (lf 12416393367) (lf 104465551409306) (lf 105785658228184424664121374) (lf 3211631)) (node (lf 106113677893785) (lf 1728707) (lf 16980484269) (lf 11544002604))) (node (node (node (lf 40134926016521) (lf 117660629778496) (lf 40134926016521) (lf 40134926016521)) (lf 97318390292645) (lf 62128917192721) (lf 572022031244836926)) (node (node (lf 10537345171) (lf 16912449648) (lf 10537345171) (lf 10537345171)) (lf 12148170899) (lf 6241869907) (lf 3195197)) (node (lf 88521223397517) (lf 69823216672815) (lf 53332689952801) (lf 11543830572)) (node (lf 11476967587) (lf 44535120453701) (lf 62129856716849) (lf 11543085096))) (node (node (node (lf 918820095555379332) (lf 15033983072) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228243499) (lf 14698602707) (lf 141304157438144)) (node (lf 810733705035399300) (lf 1499191) (lf 68725718556749) (lf 3293511)) (node (lf 6375596055) (lf 17114325175) (lf 1941669) (lf 14228185172)) (node (lf 12148056227) (lf 12175328519692063703106) (lf 679987) (lf 98967589650476))))) (node (node (node (node (node (lf 548869) (lf 11543314476) (lf 548869) (lf 548869)) (lf 810742502000967812) (lf 1794255) (lf 16510501042)) (node (node (lf 647185) (lf 16912449603) (lf 647185) (lf 647185)) (lf 12819243183) (lf 51132995625029) (lf 3252619)) (node (lf 17044108140563) (lf 279253416822489110) (lf 139103322218715) (lf 3260747)) (node (lf 14966595743) (lf 35738356260913) (lf 16040648871) (lf 917511))) (node (node (node (lf 2483101701) (lf 13893009460) (lf 2483101701) (lf 2483101701)) (lf 26391030841380) (lf 14027432133) (lf 8389615707)) (node (node (lf 1187857) (lf 14362992726) (lf 1187857) (lf 1187857)) (lf 26941055115281) (lf 47834326425623) (lf 3260687)) (node (lf 118209782145171) (lf 106115288703129) (lf 8265136760400524181660) (lf 3277151)) (node (lf 10625612834976808763408) (lf 1153027620231119008) (lf 62129722712109) (lf 10201137176))) (node (node (node (lf 1122439) (lf 123157516910646) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 1695943) (lf 16980476124)) (node (node (lf 7674638256168252833928) (lf 139652204838996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105564995960976) (lf 9076798001593970114710) (lf 3309861)) (node (lf 7969822190145161576584) (lf 1423172670715232300) (lf 140202833862871) (lf 3252619)) (node (lf 106113677861009) (lf 46734412128261) (lf 69826572574827) (lf 1597596))) (node (node (node (lf 84122371432581) (lf 139650862661696) (lf 84122371432581) (lf 84122371432581)) (lf 130303739125901) (lf 123159329751244) (lf 1153061708849987774)) (node (lf 14295670931) (lf 1466515) (lf 14967070931) (lf 3211583)) (node (lf 14832378013) (lf 12953575607) (lf 53332488618016) (lf 12885426183)) (node (lf 24741763391523) (lf 360328107062231048) (lf 62129789599792) (lf 1597480)))) (node (node (node (node (lf 1106053) (lf 117659287601196) (lf 1106053) (lf 1106053)) (lf 10846892702916925472774) (lf 1925339) (lf 8121147447)) (node (node (lf 647215) (lf 647240) (lf 647215) (lf 647215)) (lf 16040452267) (lf 6174711876) (lf 3326211)) (node (lf 47830836387863) (lf 531458844581478422) (lf 139103053766813) (lf 3211601)) (node (lf 12819095703) (lf 35738289143856) (lf 7315742819) (lf 16912449543))) (node (node (node (lf 1122437) (lf 12080513076) (lf 1122437) (lf 1122437)) (lf 1400875) (lf 15906480325) (lf 2072701)) (node (node (lf 2214731785) (lf 1695856) (lf 2214731785) (lf 2214731785)) (lf 62125695672337) (lf 531472590289027094) (lf 3227927)) (node (lf 1253401) (lf 12819194011) (lf 69825498701911) (lf 3228003)) (node (lf 88521357631641) (lf 1597507) (lf 62129722466349) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 59927477723173) (lf 53331750395977) (lf 69826975227967)) (node (node (lf 1237139) (lf 138552827412566) (lf 1237139) (lf 1237139)) (lf 3557187619) (lf 123709622493337) (lf 3309863)) (node (lf 10537361555) (lf 11658900736126696718380) (lf 140202699579551) (lf 10200743943)) (node (lf 1335331) (lf 13758931077) (lf 13503521126143666798638) (lf 14228357204))) (node (node (node (lf 1207006484530044932) (lf 1597519) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1062946280693907596) (lf 5704933395) (lf 141304359002305)) (node (lf 12147957893) (lf 4026966066) (lf 1810525) (lf 3178821)) (node (lf 2214846491) (lf 106115691372719) (lf 9445746397716005191888) (lf 1597575)) (node (lf 24741763391493) (lf 647245) (lf 974931) (lf 14227767336)))) (node (node (node (node (lf 1204359) (lf 138550008840236) (lf 1204359) (lf 1204359)) (lf 12282290339) (lf 6241787981) (lf 2089207)) (node (node (lf 1433745) (lf 15033172040) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 14295916741) (lf 3326217)) (node (lf 84022336846697872777953286) (lf 9076653869361651925158) (lf 139103322218701) (lf 3178845)) (node (lf 1318945) (lf 106115691389105) (lf 7449960491) (lf 10470227992))) (node (node (node (lf 1351813) (lf 105565330604086) (lf 1351813) (lf 1351813)) (lf 11745468587) (lf 15906480269) (lf 68727664902236)) (node (node (lf 5436088337) (lf 16913129596) (lf 5436088337) (lf 5436088337)) (lf 62126769446929) (lf 122609976631495) (lf 3178785)) (node (lf 17593863946248) (lf 12752142490) (lf 69825364451359) (lf 3195245)) (node (lf 123705863954585) (lf 811075) (lf 15906726061) (lf 138548666662936))) (node (node (node (lf 40134925950981) (lf 12885549120) (lf 40134925950981) (lf 40134925950981)) (lf 3984766962290204688396) (lf 62128917192777) (lf 572024230805094462)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 123159866671256) (lf 3178801)) (node (lf 14698111123) (lf 69823350956087) (lf 9371950412022486253726) (lf 327687)) (node (lf 6644097059) (lf 12027628456416746422278) (lf 1144045712696787118) (lf 1278072))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 14430150867) (lf 141304291885248)) (node (lf 14295474309) (lf 12148170917) (lf 53332555767885) (lf 3211591)) (node (lf 2080595991) (lf 140200686117023) (lf 9445746396616225063072) (lf 1105999)) (node (lf 10773132750418740527108) (lf 876623) (lf 1007667) (lf 983080)))) (node (node (node (node (lf 1597603) (lf 12080144436) (lf 1597603) (lf 1597603)) (lf 22542605918217) (lf 7315497029) (lf 2023607)) (node (node (lf 1433759) (lf 17046683720) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 990910679573217476) (lf 3326221)) (node (lf 118207768879251) (lf 9076653868811560468630) (lf 121510330736797) (lf 3342685)) (node (lf 35736342700049) (lf 141300197695665) (lf 16040943787) (lf 100065759117336))) (node (node (node (lf 73735) (lf 12214460470) (lf 73735) (lf 73735)) (lf 11745452195) (lf 647239) (lf 141304224653533)) (node (node (lf 14026940557) (lf 123159530176596) (lf 14026940557) (lf 14026940557)) (lf 106114751783085) (lf 8191327264458147414166) (lf 3293473)) (node (lf 14563877015) (lf 35738221977645) (lf 105785658223678075989245982) (lf 3244399)) (node (lf 123705863938201) (lf 1613893) (lf 15906480301) (lf 12080873524))) (node (node (node (lf 40134926082057) (lf 123158187999296) (lf 40134926082057) (lf 40134926082057)) (lf 97318390292621) (lf 101553310987325458780586000) (lf 141304358953151)) (node (node (lf 12147957907) (lf 17046683760) (lf 12147957907) (lf 12147957907)) (lf 1499315) (lf 4501428942933745877018) (lf 3244349)) (node (lf 121506840682651) (lf 69823216672799) (lf 53332555735073) (lf 12080021511)) (node (lf 12013838499) (lf 40136939708425) (lf 62129722499121) (lf 12080021544))) (node (node (node (lf 918828891648401540) (lf 917571) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 14430134419) (lf 3162371)) (node (lf 954848893111255172) (lf 34638307680295) (lf 12839366271999406669900) (lf 3342663)) (node (lf 6375858207) (lf 17114325167) (lf 15839297700) (lf 14362001415)) (node (lf 99517413499013) (lf 1695949) (lf 549504032302579762) (lf 100067101294636))))) (node (node (node (node (node (lf 286727) (lf 11543371820) (lf 286727) (lf 286727)) (lf 1368103) (lf 1925327) (lf 2023543)) (node (node (lf 253959) (lf 16913031292) (lf 253959) (lf 253959)) (lf 16040468655) (lf 50583239802948) (lf 3260675)) (node (lf 30238247673875) (lf 531458844581576742) (lf 123709890977949) (lf 3293515)) (node (lf 10671579287) (lf 35738356260897) (lf 135255903748262) (lf 1106032))) (node (node (node (lf 4630585349) (lf 116560312827956) (lf 4630585349) (lf 4630585349)) (lf 22542538801160) (lf 14832771277) (lf 8523833451)) (node (node (lf 1140957193) (lf 15033172047) (lf 1140957193) (lf 1140957193)) (lf 62125695672361) (lf 52232641372183) (lf 3293455)) (node (lf 118209782210711) (lf 101717040857240) (lf 1826911) (lf 3318163)) (node (lf 10625756950164884619280) (lf 1153027620231053472) (lf 68726792478765) (lf 10201194520))) (node (node (node (lf 1237127) (lf 12214730806) (lf 1237127) (lf 1237127)) (lf 33538393350181) (lf 1827023) (lf 140754468831452)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 105564995944592) (lf 123709622509781) (lf 3162407)) (node (lf 1269787) (lf 1423205656265465908) (lf 123710025162911) (lf 3187075)) (node (lf 123705863905425) (lf 11953832472922519257092) (lf 62129856929839) (lf 1278024))) (node (node (node (lf 79174032212100) (lf 589891) (lf 79174032212100) (lf 79174032212100)) (lf 130303739076749) (lf 1728595) (lf 1153061708313116862)) (node (lf 10537345157) (lf 1482805) (lf 14967070875) (lf 3244351)) (node (lf 14832345229) (lf 12953575599) (lf 141302345490649) (lf 12886007872)) (node (lf 29139809902627) (lf 40136872591368) (lf 62129655382064) (lf 589864)))) (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (lf 10846928735012479320070) (lf 1053962173398220994) (lf 8523800663)) (node (node (lf 9961593105864873607174) (lf 1695816) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 121510599237843) (lf 3350935)) (node (lf 47832447000599) (lf 105015777091751) (lf 123709890928845) (lf 3244369)) (node (lf 14966579351) (lf 35738289143840) (lf 7315742763) (lf 16912539772))) (node (node (node (lf 11074084997) (lf 12080578612) (lf 11074084997) (lf 11074084997)) (lf 1342097980676988962) (lf 13758931085) (lf 68727732019261)) (node (node (lf 3288473609) (lf 983119) (lf 3288473609) (lf 3288473609)) (lf 35737416572945) (lf 531476438915268630) (lf 3277079)) (node (lf 18143619768329) (lf 12013887643) (lf 53332690001951) (lf 3309923)) (node (lf 106113677910173) (lf 565315) (lf 68726792233005) (lf 123155503644696))) (node (node (node (lf 22541129293829) (lf 12885450816) (lf 22541129293829) (lf 22541129293829)) (lf 2213825486369090469900) (lf 62127843418185) (lf 69826975096895)) (node (node (lf 1269907) (lf 139652339056726) (lf 1269907) (lf 1269907)) (lf 3557187603) (lf 123159866687700) (lf 3326247)) (node (lf 14698127515) (lf 1564735) (lf 8265145767599913156766) (lf 10201653272)) (node (lf 2617548835) (lf 14295801989) (lf 13503584176538449985582) (lf 14362574934))) (node (node (node (lf 86321394720901) (lf 1695939) (lf 86321394720901) (lf 86321394720901)) (lf 1062944631225090188) (lf 6107619411) (lf 141304358772929)) (node (lf 14295441541) (lf 3557179428) (lf 53332555817045) (lf 3195205)) (node (lf 2214846487) (lf 106115691372703) (lf 8302034753247350751392) (lf 589831)) (node (lf 29139809902597) (lf 630851) (lf 974899) (lf 14362001448)))) (node (node (node (node (lf 1335431) (lf 139649520484396) (lf 1335431) (lf 1335431)) (lf 12282355879) (lf 7315529805) (lf 17114783959)) (node (node (lf 1695889) (lf 917576) (lf 1695889) (lf 1695889)) (lf 26941189365801) (lf 14832836821) (lf 3178765)) (node (lf 84023517438318590189256710) (lf 9076653869361651925142) (lf 123709890863261) (lf 3195229)) (node (lf 35736342749209) (lf 106115691389089) (lf 4501501009324950700074) (lf 10200875032))) (node (node (node (lf 1613957) (lf 12214362166) (lf 1613957) (lf 1613957)) (lf 11611234467) (lf 8707854109071898083468) (lf 68727664902204)) (node (node (lf 5436219409) (lf 17046683727) (lf 5436219409) (lf 5436219409)) (lf 91880723694654925561987088) (lf 122609976631447) (lf 3211553)) (node (lf 2147688456) (lf 12752076954) (lf 69825364418591) (lf 3244397)) (node (lf 123708011454623) (lf 1614019) (lf 139104127639725) (lf 139648178307096))) (node (node (node (lf 22541666230281) (lf 13893107776) (lf 22541666230281) (lf 22541666230281)) (lf 3984766960640735870988) (lf 53331750363153) (lf 572024230804963390)) (node (node (lf 12013723795) (lf 139653010145376) (lf 12013723795) (lf 12013723795)) (lf 1482931) (lf 1794139) (lf 3309873)) (node (lf 981871590655615122) (lf 69823350956079) (lf 1843297) (lf 1105960)) (node (lf 3615787041520735256611) (lf 12027664488512300269574) (lf 62129856946257) (lf 16912711804))) (node (node (node (lf 95118293049477) (lf 14362894422) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 14698586323) (lf 1157564759124213952)) (node (lf 14295670941) (lf 12416622757) (lf 68725987057749) (lf 3227975)) (node (lf 6375596059) (lf 12819292335) (lf 1594332548849745954) (lf 1695879)) (node (lf 99517413499043) (lf 745539) (lf 811091) (lf 16912449576)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 7315628109) (lf 16577650871)) (node (node (lf 1695903) (lf 14227767375) (lf 1695903) (lf 1695903)) (lf 62125695688745) (lf 1761367) (lf 3162383)) (node (lf 100615985504407) (lf 106115288719541) (lf 139103053717661) (lf 3162463)) (node (lf 53328528744465) (lf 141300197630113) (lf 130857723322538) (lf 105563317338136))) (node (node (node (lf 188423) (lf 13893025846) (lf 188423) (lf 188423)) (lf 15772016811) (lf 778319) (lf 140754468831452)) (node (node (lf 11879456905) (lf 14227996756) (lf 11879456905) (lf 11879456905)) (lf 106114751766673) (lf 9076798002144061571222) (lf 3326241)) (node (lf 12416458905) (lf 68723839311925) (lf 123710025195735) (lf 3285391)) (node (lf 106113677893777) (lf 46734412161093) (lf 139104127393965) (lf 12215091254))) (node (node (node (lf 79790579942186610048679940) (lf 12885819456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 130304007577771) (lf 101553901283135817486237712) (lf 141304358887615)) (node (node (lf 14295441555) (lf 16912449656) (lf 14295441555) (lf 14295441555)) (lf 12282388643) (lf 14967087323) (lf 3277117)) (node (lf 10537361549) (lf 11732417495893667069982) (lf 53332622934096) (lf 12080701492)) (node (lf 11476983971) (lf 44535120453641) (lf 62129789829200) (lf 12214255656))) (node (node (node (lf 918828892453707908) (lf 1597552) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468967) (lf 14698569875) (lf 3187075)) (node (lf 954862087250788484) (lf 34638307680279) (lf 12839492374438441861196) (lf 3162443)) (node (lf 3468267126628559306774) (lf 17114325151) (lf 1958087) (lf 14362402902)) (node (lf 12148121765) (lf 1679555) (lf 2023635) (lf 105564659515436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc22472c2ab0719 0xd4c473c4ab0bf6 0x7a474c1130a5e 0x76c121840b8816) (w 0x7040d880a291d7 0x23b6196826c8363 0x23be34f87470da9 0x1c0a478c5110c7d)) (q (w 0xfec34188f38e8a 0x146c20748f58016 0xb2c17648f78a12 0x2c342868291f3) (w 0x1a043a486a08d0b 0x181247dc00b011e 0x6841c748fd88fe 0x24061de848a91ff))) (q (q (w 0x240e0db81cb0145 0x1aa2482c1eb05d5 0x1bf4347c08f0d1e 0x241e03982708d53) (w 0x1a42484c4ed0c69 0x23c031869f0e8e 0x71e0e380a29217 0x4a2486c51f0c89)) (q (w 0x1812487c18701aa 0x11e430249118c36 0x24561e7857c9227 0x190a48bc4750981) (w 0x16dc47b49198a3e 0x4aa47bc6410c86 0x63618a8319031a 0xfec35087490e01)))) (q (q (q (w 0x62c0ab491b811e 0x247e335885c923b 0x24863bd88a10145 0x1902439c873003d) (w 0x185c25f49238b76 0x249e234848a924b 0xcd2494c2d905f1 0x180418d492b86d6)) (q (w 0x24b61b480a28637 0x24be1b886190cc5 0x19a2498c2cb05dd 0x17cc31c45858b0a) (w 0x1be639f86f89267 0x18fa49ac4eb081d 0x24e62d0893789da 0x28a49dc1f705f1))) (q (q (w 0xb8c00f493d8516 0xcfc40a493f85ca 0xcfc3da4941867a 0x25161b283169287) (w 0x23da4a3c4f70ac9 0x1f5c3ec87bb0cd6 0x163c11848f78fa2 0xc5a12cc24f04b2)) (q (w 0x60c49e458f86f6 0x195a49ec3350672 0xd9c49649498a5a 0x252e1a78334925b) (w 0x28a4a6c2370671 0x185c332494f8296 0x254e33589518a8a 0x25561be837f0145))))) (q (q (q (q (w 0x203a0c9c14b0325 0xcca4abc8d50682 0x1c041fd495986ee 0x2576336864092b7) (w 0x25624a7c235129d 0xde419a4959846a 0x2564051895f8296 0x258e2fa863892c3)) (q (w 0x21724b2c2cb0fbd 0x195a4b3c1bb037a 0x19624b4c5ef0bea 0x122a32cc65b0bd2) (w 0xf8a32dc2ed0bf6 0x12aa4b5c3e70162 0x139c2a8496d88d2 0x2b41c8496f8316))) (q (q (w 0xedc2be4971815e 0xa44146833292e7 0x18da4bac5990baa 0x139c33449778c42) (w 0x116c2f34979866a 0x1a024bec2b512f7 0x1bfc1fd497f8e92 0x17cc244467f8cfe)) (q (w 0x28a4c0c6350dff 0xe324c1c0c1050e 0x7e400f498586aa 0x1cfc37449878402) (w 0x23c1b189898d4a 0x263616b82f89317 0x138c0ab498f864a 0x166c2074991819e)))) (q (q (q (w 0xd0c17549938862 0xb741b28334932b 0x125624a83d0932f 0x266601f80410615) (w 0x71a4cdc45507d1 0x8ec13741b5836a 0x26761e98586838f 0x9c24cfc05d0265)) (q (w 0x1a2438249a180f2 0x1c1638d868987f6 0x15f24d1c1ed0455 0x16fc32349a58796) (w 0x26a615187f8934f 0xe824d5c42f0af9 0xef42be49ad852a 0x17409b49af83c6))) (q (q (w 0x26ce1de848c9363 0x8aa4dac1a10261 0x1564098404d809a 0x26e609184c0936f) (w 0x21324ddc70307f5 0x11542b249bd8c1a 0x27061518392937f 0x1a7a4e1c4690911)) (q (w 0x2716047870b0e8e 0xe4a4e3c6a1011d 0x23bc04749c98556 0xfa215bc2b711df) (w 0xaf405149cb894e 0x184c18449cd857e 0x81c11449cf821e 0x274e2fd848893a3)))))) (q (q (q (q (q (w 0x16842be49d585de 0x123431a83bd13af 0x276e22a83ea93b3 0x41c47d49dd80ba) (w 0xb2c4ca49df8216 0x276637f89d893c3 0xbe24f1c4f70911 0x36c00f49e58c02)) (q (w 0xfa24f4c0e713cf 0xb2c18549eb88ae 0x27be2d0864493db 0x21924f8c70907f5) (w 0x274c17649f3867e 0x27d6219807a93a7 0x1304261847b0aa1 0x1904270899293ef))) (q (q (w 0x18124c9c3bb0c86 0x1d1434949f98c2a 0x27ee08381328d27 0x17824fec10f0265) (w 0x1d1437849ff84ea 0x1d1c33e800a8de3 0x280e31086569403 0x281623785290951)) (q (w 0x90a503c23704d1 0x149c25f4a098b3a 0x258c1764a0b8206 0x283e3108638941b) (w 0x2412508c5ef05d9 0x179a4b1c34312c6 0x11a42564a1388aa 0x18e42f98486942b)))) (q (q (q (w 0x18ec2d587f2942f 0x286e2d5863a9433 0xbc417681eb12c9 0x2876165890492cb) (w 0xdb61b7836d0145 0x25b250fc2410671 0x17cc31a4a218206 0x289649f83389447)) (q (w 0xe9a513c469090d 0x18344214a2986d6 0x138c19a4a2b8c16 0x28be4a7826c945b) (w 0x26f2518c4310a45 0x168431a49bd8c12 0xacc2f24a3384e2 0x1cfc3524a3588b6))) (q (q (w 0x26264c4808e8d4b 0xa7c159836186c2 0x27a611b89e8946f 0x1b0a51cc0370af9) (w 0x17fc26146c38e92 0x19bc51444bd897a 0x28ee2e886628987 0x28f600d801301fd)) (q (w 0x28fe34f87470d69 0x277a520c08f034a 0x170c2c34a438416 0x291e19383a0948b) (w 0x12f2524c61b0b0d 0x12a2525c77f0a4e 0x23a526c55f07b6 0x17b44f14a3f947e))))) (q (q (q (q (w 0x29462da826e949f 0x1222529c2071491 0x14cc48d4a5588d6 0x11ac47a4a578a6e) (w 0x12240f781e708da 0x186c25f4a5993aa 0x29762d48a5894b7 0x276252fc6150cc9)) (q (w 0x298627689d503c6 0x166c33186010665 0x168c52c4a638b32 0x17cc31a8a658b52) (w 0x188431a4a6793c6 0x29ae11d833294d3 0x17443344a6d85ba 0x29c6534888a94df))) (q (q (w 0x1fac532ca6514d1 0x1dcc43588ad1172 0x1241894a738872 0x12f253ac2dd008e) (w 0xd941d04a778246 0x186418e4a798646 0x29ee02380490f26 0xc5a53ec4df0cc9)) (q (w 0xc5a53fc2dd0c3a 0x2042540c61f024e 0x272c42d4a838b46 0x15c42b984cb0896) (w 0xcb413449cb8a4e 0x78c4984a8582d2 0x2a260398a85150f 0x214c4e5821d1261)))) (q (q (q (w 0x2a244aa88651406 0x215c53083070612 0xd3c165860d0ece 0x13dc4b3885d0fc2) (w 0x162c52e885e9397 0x219431086550c6a 0x1d945308a8912aa 0x1d9c42b8855109e)) (q (w 0x272c3f0834f0c1a 0x15942eb885e9517 0x219431086350caa 0x6544b381b912aa) (w 0x18343b388571516 0x1cea4b3c9cb069e 0xfec2e687010e92 0x2a244aa86748e03))) (q (q (w 0x1d9c42b8a610c5a 0x36c4c349cb92ce 0x20d2545c073150a 0x255433b49cb9396) (w 0x18b44e581bd0372 0x20d44b3876710ae 0x97403b8a248cef 0x259e0c1818902d2)) (q (w 0x272e2de85b5081d 0x24c40f18a2584de 0x3040b4814f065a 0x21444b380a300e6) (w 0x2a36142876710ae 0x2a32547c23903c1 0x19de33b883514c2 0x279a546c3bd090d))))))) (q (q (q (q (q (q (w 0x9c41358077046e 0x7c0f18a0693cf 0x1cc06d80e71262 0x5a44a78268940f) (w 0x2a4649f8332929f 0x253c549c07704ca 0x27a41364a9593ce 0x28bc0b449e980e6)) (q (w 0x1dc1308a90945f 0x279e4f389e9145e 0x24fc4f4c2370665 0x28be06d80e7003e) (w 0x15dc34686eb0e61 0x21445174a978016 0x1dc5484a998ece 0x19dc54c4a9184ba))) (q (q (w 0x2c0f7820c8cef 0x1c8c3a286830d96 0x9fc0e784f30a72 0xcb411d89349533) (w 0x12242d0846704d6 0x13dc54c49358c6a 0x19545018527126a 0x1cc4aa88650c42)) (q (w 0x41c0f18a8500f2 0xc1c18489310216 0x21443b28a61139e 0x1d9c42b8855109e) (w 0x1e7c1a782cb0c1a 0x24c410e87e0926b 0xb2c3068307026e 0xd3c3cf8935032a)))) (q (q (q (w 0x3fc01a8a24926b 0x5a40a7832d029a 0x259c05180730182 0x120c1738935050a) (w 0x1d9c42b885114c2 0x259e0a68334926b 0x8dc03b801f127e 0x31249fc26b04e2)) (q (w 0x103c0168a258852 0x53c0a6859b01fe 0x2a6e4a7816904d2 0x288e27b8a2313c5) (w 0x2a6c11a81b110ba 0x24fc2d08a9304d2 0x120c173893103c6 0x1d9c42b885114c2))) (q (q (w 0x16a452c87e0953b 0x278c2f986350b46 0x2154427876509ee 0x21444e54a9f90be) (w 0x2a8e0a78aa190ae 0x103c552c0c3086d 0x9bc11a823b0146 0x3fc01a80371546)) (q (w 0x5a40a5814f029a 0x1d9c42b885105ce 0x272e0a789ca954f 0x215c428825f066e) (w 0x9bc11a82c49553 0x2a4449881e31552 0x2a9c06088510ece 0x120c49a8a9d1522))))) (q (q (q (q (w 0x19dc3b3885114c2 0x5a233bc7c1106a 0x24d64f38a931396 0xddc1bc8a8b0145) (w 0x1d9c42b885114c2 0x214453089350cee 0x24d63e0876710ae 0x1d9c42b81b912c1)) (q (w 0x24d433b87c105ba 0x16162c2831c926b 0x7cc33e87470d81 0x53407f467d8016) (w 0x2a144e5c169006a 0xde40518a8b80e6 0x298424182e706ee 0x24d433b876710ae))) (q (q (w 0x24fc5498a9a953b 0x103c0a78330927f 0x24fc4e5807904c2 0x2a74130c2dd14da) (w 0x298424182e70f82 0x19dc3b3885710a2 0x78c5194331926a 0x2ec42e84f713aa)) (q (w 0x219405181b10c42 0x1d9c42b837b06ee 0xcc40c187c10cee 0xcc40ac83348307) (w 0x19dc3e0818305ba 0x15cc54f885c8307 0x19d40618a030a4e 0xde443280a30c12)))) (q (q (q (w 0x215c530862d06f6 0xa141a786770ece 0x214451782858306 0x2a8c55243318ece) (w 0x53c20782dd12c2 0x3fc01b867714da 0x5a40a684830662 0xa140c18a9105ce)) (q (w 0x298442888570ece 0xcc616e8960850b 0x1f0249ac25f0665 0x215c1984285850a) (w 0xa1406086770ece 0x2752060c7c10306 0x20e44c3418389ee 0x36c0398a851512))) (q (q (w 0x50c2b84285925a 0x24fe16583068cef 0xa1653082850181 0xa4a4b0c1e312e5) (w 0xc1c32a82070b86 0x261e27b863492e7 0x288a4e5c5270cd1 0x28bc43d8a338b42)) (q (w 0x21ec4b08182950b 0xa145308a8513ce 0x1cc0a080c4950b 0x2a4627b89c29513) (w 0x1cb2549c23904d5 0xfec2bb87030e8a 0x11a42e285fd1537 0x18c425e88770bbe)))))) (q (q (q (q (q (w 0x21fc44587e503ce 0xbb41d683b910da 0x13cc1658a071262 0x20e44458a6909f6) (w 0x4ec225856b145e 0x16844de8a890286 0x281e5438a948ad7 0x12b435181110d09)) (q (w 0x2a2622c83db011e 0x179c2e282b31235 0x2a244934a958bbe 0x132c434887708d2) (w 0x1302544c86d075a 0x81c30d830b0206 0x155432985c30526 0x112c544856f0a4e))) (q (q (w 0x9cc4b9835d152a 0x99419b814b0146 0x78c0f781e7129e 0xb2c4cc85a11262) (w 0x10241dc83ad0776 0x1884503888b10da 0x281c43f888b0fca 0x28ba149c4fb09e6)) (q (w 0xa4c538494f9072 0x26f42b5894f140e 0x258449842938b42 0xa4e14989e71072) (w 0xd74184817b1405 0x253e1da85fc8ad7 0xe84542866f0525 0x3045308285074e)))) (q (q (q (w 0xa4e30e8604850b 0xa160608a790509 0x280c524852d1149 0xdac18388b9040e) (w 0x28bc2228449069e 0xb2c306886f1152 0x25ce27d83fa92c3 0x1cb43a287031386)) (q (w 0x82429985c50aee 0x10e41838a030caa 0x18842fe88ad10d6 0x1fac23482cb0c1a) (w 0xd3c0a183a093cf 0x132c45c88a513ce 0x25842b9856f0cde 0x20fa4b0c443088e))) (q (q (w 0x2984142896114f2 0x2a2c49642858182 0x298424182e7148e 0x2a4b0c2850182) (w 0x275c4c349e78d02 0x278c24685f3077a 0x78c517c4f7140f 0x19540838a98948f)) (q (w 0x273c18383091406 0xc9c53983a1069e 0x19bc45c86210ad6 0x24c452388a90ae6) (w 0x20fc3d4860d0596 0x110c21c877310d6 0x29841738961088e 0x9824b0c2850182))))) (q (q (q (q (w 0x120c1738365147a 0x258414280c114c2 0x26264c4835e84c3 0x194c2f0817d0566) (w 0x291e23685fc947b 0x7bc0f3800b0aee 0x29c6396868305de 0x83c028802b044d)) (q (w 0xb3c166848b0016 0x1a0c3658a710bf6 0x25ce27989728d07 0x123431a841d14b1) (w 0x1a0c3a2870312e6 0x1a0e31085c50b92 0x19542f0829f1479 0xb340f78684947b))) (q (q (w 0xbc43818a59859e 0x1c0e319897305da 0x1a0c51e85a314ba 0x2a1630c866894bb) (w 0x1a0c51e85a30e05 0x188430488ad14e6 0xd943f58a851172 0x11244b082fb0182)) (q (w 0x21ac3b98439088e 0x98614282610f52 0x19a2142c4f714cd 0xa143dc46838b86) (w 0x1f64514866f0fa2 0x1d443e187c90fa6 0x1efa381c2610182 0x25fc35549618c1a)))) (q (q (q (w 0x1a94047497f8016 0x29c447989728d4b 0x188432a88f38b8a 0xacc2f04a678596) (w 0x1a844b9808f0b8a 0x1a0437587490e12 0x4443e746818d1a 0x86c2b7830b0996)) (q (w 0x23cc32985e10a4e 0x2a5422586810016 0x13ec3198a6706b6 0x1f0c3a8862109e6) (w 0x79c0f782cb0f92 0xbb449887d114ca 0x1f243e18751050a 0x1f4c3dc82cb0ad6))) (q (q (w 0x298438189610f7e 0x15ae0608a7904c2 0x1a06234810f0955 0xc1c18480a51485) (w 0x7bc0f3834f125a 0x24c419387b90742 0x1f0c3e487950596 0x30417387bf0ea2)) (q (w 0x1a8613089610ad6 0x19bc3e882850fa5 0x1c0e3e487c30ea2 0x1d4417d8a5d0fa5) (w 0x18843ca87c90f86 0x1ee438187d90c12 0xd941d3856b04c2 0x9843e586a10182)))))))) (q (q (q (q (q (q (q (w 0x19bc2a285708183 0x15ae023890e84c3 0x2642350c44712dd 0xa34504470382c2) (w 0x1a602280688e13 0x154a1ecc3b907b1 0x111c2a74553888e 0x155622385548a9f)) (q (w 0x12022eac4490ba9 0x111c2a844818776 0x86602482188aa3 0x4aa094c0470251) (w 0x110c232412b808e 0x19e022806688cb 0x24ea1e8c3b707a1 0x11244c148f385b2))) (q (q (w 0x24ee1bd8a84921f 0x46208bc03f022d 0xfc08d4119807e 0x118621d84608237) (w 0xf5222ec43b08b9 0x10c1eb43d58086 0x17e01e805e87af 0x18a030c03d00c1)) (q (w 0xebc1e44063807a 0x14ee21f853a8793 0x14f229cc43f0a71 0x11042e7453d887e) (w 0x173622085cc8b9f 0x117a1e3c3af078d 0xed42bb445f8876 0x11ce1d98472876b)))) (q (q (q (w 0x452106c0410419 0x1041074115807e 0x15de16e8958841f 0x12520e3c5b7038d) (w 0xf44854495876e 0x256622489749217 0x23a2380c4410e01 0x1f1447b48e98c26)) (q (w 0x258601f89de91ef 0x2a4b7c2b1146d 0x1a1c005468d8d1a 0x2e345800a8d0f) (w 0x23a345c6a3011d 0x1a9c047469f8d3e 0xfee38383fa811f 0xed2239c71308e5))) (q (q (w 0x1cc41da46a38e56 0x1c1e39683b48d4f 0x18aa1dac72f0769 0x1d1c38f462b8e96) (w 0x1ac63a386b08e27 0x1ce2363c7470d8d 0x1d1c34f471f8e8e 0x1a663a486988d3f)) (q (w 0x1bba36dc7490db5 0x1d2438b46ef8e92 0x1cae3a487348e2f 0x256a396c74913cd) (w 0x1d24351472f8e92 0x1bde3a286f68d47 0x1b2a356c7450d59 0x1d1438346cb8e8a))))) (q (q (q (q (w 0x1a1e39f86868e0f 0x1af237dc7270df5 0x1c9c00546bd8e4e 0x23e393808e8017) (w 0x1a521fdc72707f5 0x1bac34e46958dd6 0x1afe37586be8d3b 0x1b8a367c6eb0d9d)) (q (w 0x1bac34646e38dd6 0xede1db801e8d1b 0x7a1ffc3ff003d 0xeb400f43bb8776) (w 0xee61dc801e875b 0x7a204c409003d 0x21b400f46eb8ed2 0x1cc6437801e8e4f))) (q (q (w 0x7a39ac869003d 0x1f9400f47399006 0x1d16445801e8e7f 0x7a3a3c7c5003d) (w 0x207c00f474990ee 0x1da6428801e8e97 0x7a3e2c839003d 0x1e8c00f47e59106)) (q (w 0x200e443801e8f47 0x7a40fc87b003d 0x6c207401f90fe 0x4e009840e8037) (w 0x103a00ec01d081d 0xec41ea440f8eda 0xf5e1d883d687ab 0xf5a1eac43d07a9)))) (q (q (q (w 0x1ddc39843d7887a 0xf6622283d88e63 0xee21d6c76b0759 0xec37543b98096) (w 0x1c9e3ba87268dd7 0x1252207c777081d 0x1dc439a4495806e 0x1ce63ad87388e6b)) (q (w 0x1d1239fc7570e7d 0x1d4c3a347458f26 0x1d263bf87488e8f 0x1d2a3a9c77b10e5) (w 0x1d9c3b4474b8ebe 0x1da63b187c48eb7 0x1e8a3b6c78b0fc9 0x1e3c401477b8e9e))) (q (q (w 0x1f163c1881e8f47 0x1a0200fc787003d 0x1f2c47b46818c26 0x8ec00d875a8fcb) (w 0x8ec0098857046e 0xcc03d480390ae 0x8dc39880a280f7 0x14b4501481f846a)) (q (w 0x20e61a7836b1172 0x4c428c01b0ea5 0x21a645082370476 0xc22436c1550811) (w 0xb8c19c486f8596 0x28c0a5833690e7 0x180419a4877925a 0xaf415f887690f7)))))) (q (q (q (q (q (w 0xb741bd833290ff 0x21b643683349107 0x221e16682cf0d09 0x1022445c14f132d) (w 0x13aa47bc2e505c6 0x9b24adc1550a7e 0x12724b9c32d0736 0xb944b3497588f2)) (q (w 0xb94535801a92cf 0x264608f8a7e9307 0xd9419183a1139a 0xeb439388fa93bf) (w 0x28262e8859e93cf 0x246a51bc68f0e51 0x23ea521c2a10b46 0x297643c88a70f02))) (q (q (w 0xb0a532c611060d 0x1aa41eb4a678126 0x79411346a9887a 0xa9c2f34a718412) (w 0x29e61e1848c94e7 0x1db2544c20912c1 0x14e2545c01d0036 0x82c5444a998e4a)) (q (w 0x214600e88509513 0x1d1a54ec05d1335 0x179a54fc01d0036 0x7439c4aa38b42) (w 0x741dd4aa58036 0x12fc025847b08fa 0x114448d4aa7897a 0x23c3a085cc9553)))) (q (q (q (w 0x3cc070876c9557 0x6c009875a955b 0x4c3a54aaf803a 0x1222558c01d0036) (w 0x4c5524ab388da 0x11b408380ca954b 0x4c402b8960956b 0x1741154ab7826e)) (q (w 0x15c0cf81369573 0x14ac298891a9577 0x2a2e0098a8a957b 0x19b43214abf8b72) (w 0x1a2c37b83d49583 0x252630789489587 0x2af2562c5c50e5d 0x15ca563c457089a))) (q (q (w 0x170c2f04ac98896 0x13bc27a89f09597 0x6400880fc959b 0x2b3e0d0839081fb) (w 0x6c3b44ad18562 0x2b4e41f801d0026 0x2ac256ac1a10fa1 0x16e42d98ab1904a)) (q (w 0xd5c1ac868a95af 0x2b6e298811a95b3 0x4ca56ec1eb1571 0x2a7a56fc03f007a) (w 0x215c5574a9f8026 0x81c081831c955f 0xe941b789cc95c3 0x7ac1784ae38756))))) (q (q (q (q (w 0xd3c2e1866295cb 0x2146009885095cf 0x1912574c22d04a9 0x183c4654aeb8b66) (w 0x2bbe0ff82f895db 0x2bce16a8af1863e 0xe4a57ac0d30c09 0x156c32c4af78562)) (q (w 0xe6418e4af98bca 0x13bc2444afb8632 0x40c0984afd88d6 0x158c2ed865895ff) (w 0x2c0e365820e9603 0xe4a582c01101fd 0x2c261588b078342 0x4c00e801b0e7d))) (q (q (w 0x29161038a449617 0x1352585c7eb1615 0x172432a4b0d8aae 0x17842288ac4961f) (w 0xecc4a74ac58bce 0x110421f8652929f 0x2c4e10782289623 0x195a58aca3f0355)) (q (w 0xf1a58bc17102e6 0x11b4244848b0836 0x1a7c4e386ed0e5a 0x11b44bf811a9633) (w 0x14ac26e497f88d2 0x19e226ec46b09de 0x2c763248b1b8aae 0x2c7e23584d90911)))) (q (q (q (w 0x2c860cb817b0261 0x2c8e157819d0721 0x2c961c882b11059 0x205c593c5bb0c89) (w 0x2cae59387fe9653 0x217c596c66d11b9 0xecc1d7848a965f 0x14410782269663)) (q (w 0x2cd658f85389667 0x7fc4074b378cae 0x2cee33888d09673 0x249c244841b09fd) (w 0x1c54392853908d2 0x1c5658f869f0d4a 0x2cf6344871b09fd 0x2cfe244841b0915))) (q (q (w 0x2d0622884f50abd 0x2d0e45b866d10a9 0x2d162f28455078d 0x2d1e028802b0455) (w 0x17925a4c9ef0bc1 0x17422a822904fe 0x10742464b4b853e 0x10ec21f8562969b)) (q (w 0x2d4600586e0969f 0x2d3a5a9c3bb0c09 0xac41c84b558342 0x2d662dd881096af) (w 0xf1a5adc051026d 0x104c2464b5d8de6 0x11042f24b5f882a 0x19ac4684b618876))))))) (q (q (q (q (q (q (w 0x21925b2c8dd16c7 0x19c446b491f923e 0x67409b4b678cda 0x2dae3a185ce96d3) (w 0x2db601f803d0269 0x89a5b7c4ef0ac1 0x9e432a4b7180ba 0x2dd655c885296e7)) (q (w 0x2dde07080f30ef5 0x2de611280250451 0x122459ecb3f1679 0x116c4e34b7b963e) (w 0x15f2562c5e7158a 0x15c5b44b7d8b76 0x2dfe0f18ab896d3 0xb3c0f7868515b1))) (q (q (w 0x5e40984b81859a 0xb5418f82f89707 0x2e1e44389ba970b 0x2e261ae835b138d) (w 0x2e2e15382b10ffd 0xe9a5c6c60d1031 0x15c1154b8f852a 0x25b6305896c9723)) (q (w 0x74009801b003d 0x2e562dc8b93915a 0x21425cbc5bf1725 0x149c32b48519142) (w 0x4c00d87a29733 0x11725cdc8b5003a 0xdc418a49c5938a 0x8a25cec2d5063e)))) (q (q (q (w 0x78c1154ae195c2 0x171e2e385e0973f 0x2e8611581cf0451 0x93c211c42300d5) (w 0x2b8409a4ba384a2 0x2e9e0ce868a974b 0x226a5d4c6c103e9 0x2a241844bab80ba)) (q (w 0x8241124bad860e 0x1444d14baf83ca 0x2ec65d786851347 0x18125d9cb3f11e9) (w 0x7ec39f4bb588f6 0x2ee61b88950976f 0x201c3ac88011235 0x2b7c598891a9777))) (q (q (w 0x2efe23680ca977b 0x18cc5e0c9b30af9 0x11042ef4bc38b42 0x1441e34bc58876) (w 0x2f1e4d88137091a 0xf1a4ccc9990ec1 0xebc2434bc9968e 0x10fc2af4bcb8766)) (q (w 0x3843dd4bcd8876 0x80c0ff81fb0e72 0xb545e8c2f9179f 0x2d42f34bd3863e) (w 0x11725ebc2b317ab 0x16a431a4bd980ba 0x1f125eec4fb17b7 0x2f7e3e880e101e6))))) (q (q (q (q (w 0x2732382c70509f9 0x19525f0c3a11502 0x82c1144be38b8a 0x16743344be5853e) (w 0x1741f34be78a4e 0x664085813497d3 0x2fb60ce839297d7 0x21e448d4bef855e)) (q (w 0x21f448d4bf18f02 0x222448d4bf38f0a 0x172c32a4bf58f22 0x2fe6235848697ef) (w 0x246a5fdc6d70575 0x13ec0cb8bfd8502 0xe4c1c686230c4a 0x2ffe5f786370c76))) (q (q (w 0x300614e83570719 0x300e23682d30bf9 0x4c2602c4f714d1 0x246a603cb170216) (w 0x2c3e3978b89161e 0x283a604c3030451 0x1f0c48d4c0b89ee 0x3cc3934c0d8ea2)) (q (w 0x1b341074c0f81c2 0x81c18a4c11811e 0xa7c2e34c13844a 0x2ea65008ba88b8f) (w 0x30564cf816f1361 0x7d436086c7041d 0x305e13c87008d8f 0x89260cc03307a1)))) (q (q (q (w 0x1d4a60dc27f04f2 0x4da60ec0f301c2 0x158260fc05717ae 0x280a610c16f02f6) (w 0x11b42454c238a4e 0xac45ff85e0984b 0x2fc64538bf097ff 0x1812613c4f70c71)) (q (w 0x17f2614c47f05b6 0x67c4a34c2b8b22 0xb643b64c2d88b6 0x3cc3b44c2f85b6) (w 0x80c39c4c318f7e 0x30d62d586369867 0x246a61bc4f30c71 0x30e62468afd077e))) (q (q (w 0x30ee307852d0ca5 0x30f616882d30e59 0x426086810911f5 0x30fe16f82e1076d) (w 0x23d2620c24103c1 0x1952621c46f08e2 0x6040944c458bea 0x251616e89448303)) (q (w 0x311e16583550611 0x27a2624c1df0485 0x259c3d189e985c6 0x3136015848a9897) (w 0x45a624c2891891 0x66c1c74c4f8d5e 0xfaa629c35318a3 0x8042054c5580ba)))))) (q (q (q (q (q (w 0xac455c4c5783f2 0x316e1538ab898b3 0x30ea5a8cb510691 0x14243214c5d8be6) (w 0x318622a85e498bf 0x2eb2631c68d0de5 0x12aa632c5fb0bda 0x319e08789cf0bf6)) (q (w 0x194a554c45b1551 0x18a448d4c698c52 0x31b623a849c98d7 0x31be1ab82a10721) (w 0x31aa638c4690951 0x1a5c0354c6b8c4e 0x6445404c738d3e 0x12f426089f70c06))) (q (q (w 0x31de0f5822a98eb 0x2b14554841f0abd 0x17242e286291236 0x19644a4819b0346) (w 0x189c32a4c798722 0x179263dc5db1552 0x3340944c7d8ab6 0x31fe26084bb031e)) (q (w 0xc72640c4550ac5 0xb7c30e8c83842a 0x321e1a0838c990b 0x32261148ba11605) (w 0xbb2645c1e318b1 0x246a52cc2f114b2 0x18da646c5c90b8a 0x290c48d8c8f8c46)))) (q (q (q (w 0x168c6474a438542 0xd5c1ac891a991f 0x79c167872c9923 0x262a649c9c703de) (w 0xe4c1c6827d032e 0x199264ac22917de 0x221c1764185830a 0xc7264cc68b192f)) (q (w 0x14a448d4c9b8256 0x68c1c9452f8a5e 0x68c48d4c9d855e 0xc1c10d82ea993f) (w 0x107c27889ba9943 0x18e2651c6390c6e 0xe32652c4f10c4a 0x4d2650c2cb1942))) (q (q (w 0x17ec2564c099812 0x32a661e89c6994f 0x684655c4f70ac1 0x63e0c78128995b) (w 0x23ea657c21d0265 0x273a658c20b0412 0x24cc4f14cb38596 0x169c31b493389ee)) (q (w 0x2b42b14cb58c46 0x9c1e44cb78162 0xe8c0c2890e9973 0x6161b88619074a) (w 0x243e05780b10bcd 0x12aa65dc1af0145 0xf4c6384cbd8be6 0x32ee0df8cba997f))))) (q (q (q (q (w 0x198a660c0af1315 0x18da661c5d306e6 0x18546614cc58bea 0x187c26489169987) (w 0x11542af4cc78246 0x11b45a882ec9993 0x32bc1854ccb8bf6 0x333616582ea995f)) (q (w 0x1ff4667c1eb0fbd 0x11fc06784ea99a3 0x12ec265812888ff 0x1d242a28617098a) (w 0x6c00e83bb0772 0x7ec4944cd3881e 0x26ae21a89aa9253 0x257266ac6171769))) (q (q (w 0xa3c0f04cd78b76 0x2e64275428f8516 0x2afa5ccc4670be6 0x86255fc8b10b66) (w 0xd5432b4cd98c3a 0xc6c1894cdb8c12 0xc6e158838c8627 0x1f2c54f4cdd867e)) (q (w 0x2a7e16b83348f97 0x51266fc2df0771 0x19c0a24ce1805a 0xb7c10a831899c7) (w 0x339e2a0866499cb 0x26c20c3c1870255 0x176c2cb4ce98342 0x111c33045979552)))) (q (q (q (w 0x14c432b45db8892 0x18445c489c719d7 0x33be2cd824299db 0xe82678c28b0485) (w 0xaac4054cf39976 0x13b43214cf590b2 0x35606a818699ef 0x1a120c3c5ab12ed)) (q (w 0x12418c4cf983d2 0x12043024cfb808e 0x33fe1bd866299fb 0x1e7a680c6210ca5) (w 0x340e3da879b067e 0xfaa682c03707a1 0x68c2b24d0788ae 0x4942624d0988ae))) (q (q (w 0x180c25d4d0b88fa 0x265c06a83169a1b 0x12c1ec4d0f85ba 0x63667d818c87b3) (w 0x1902687c3651a1d 0x38c3a54d118b66 0x187c06a4d1381ea 0x345e16e83149a2b)) (q (w 0x3d43b64d1986ca 0x3476170876c9a37 0x347e05a80b30bc5 0x10344368cf10671) (w 0x5541728019001e 0xce40ed824282ab 0x5740ab486d86ce 0x98c19a80c5086e))))))))) (q (q (q (q (q (q (q (q (w 0x3c01c802f04b6 0x16dc323402f80e2 0x230423a88ca8073 0x13dc19f8a0c84c7) (w 0x165e2ee859699e3 0x22e400e801b0e89 0x1a3c394853a9a43 0x349622a83e29a47)) (q (w 0x32a2693c23b0671 0x238a654c05700a2 0x2ca619f833d1652 0x348645c80131a41) (w 0x1ea549c1f91525 0x22c4545407b885e 0x2a964048aa49517 0x2e5248fcb67123d))) (q (q (w 0x16dc5cb4b678b66 0x2dde0748b76972f 0x342a60ec0f71839 0x2e5c4084d0b8c3e) (w 0x256e23e895a9a53 0x1372354c0430d51 0xb8c62044dd8c52 0x26e630f89b89883)) (q (w 0x2ad2549c5b51525 0x189461b4ab585a6 0x30363e48c0c986f 0x2fd25f9c8ab17e5) (w 0xfc4bf4bf5916e 0x310e1d98c4292ff 0x279a55ec43f1579 0x10fc52b49e78dd6)))) (q (q (q (w 0x42601f810894af 0x3192633c61318cd 0x1046584c658766 0x239e30988e69963) (w 0x2aa2297c43f0a5d 0x11046464aa98876 0x2b1e21f8ac6991b 0x32a25ccc5ed1731)) (q (w 0x10fc5bd4ca9807a 0x1c5621f871496f7 0x165a61ccbcb1871 0x2f1454a45978876) (w 0x2c3e5888b0e952b 0x290a58ccb311631 0x2c4451e4a43856a 0x31e62968c78947b))) (q (q (w 0xb061608095058d 0x25fa0aac01502a9 0x1644f542c78766 0x2dee5988b7a92ff) (w 0x31ea587c611161d 0x53c2754c7b8876 0x311e3088c469a57 0x15c251fca3f034d)) (q (w 0x1a12696c5450996 0x4d2697c1ef03ce 0x1abc08d4d3180ba 0x166c1994d338d4a) (w 0x34de0a783349a6b 0x4d269cc23504d1 0x194a69dc19f00ae 0x5a269ec6570502))))) (q (q (q (q (w 0x9044394d3f829e 0xbe416c8c309a83 0x351623384889a87 0xcda6a3c5190c85) (w 0xdac1994d4986ce 0x3844948c309a97 0x1cb4364820e9a9b 0x19142dc8ad29a9f)) (q (w 0x175c2af4d5195d6 0x354e314852b0ca6 0x15942af819f1579 0x25326aac5d70b92) (w 0x27aa4a6c14f11ee 0x10c432149eb80b6 0x16f400e4d578c82 0xa44133859e9ab3))) (q (q (w 0x6241988381051e 0x74496895510e6 0x2534171807900e6 0x99e11b80170022) (w 0x1e6a147c10f1a61 0x21ce0d0838d1286 0xe426acc5b51ab1 0x18844a4487390e6)) (q (w 0x1fc415888d09ab7 0x7e42de89a49abb 0x20b415887dc934b 0x358615888da9abf) (w 0x358e0fc8d5904dd 0x27a26b2c33f12ed 0xcfc41a426784ce 0x35a61eb89ea9acf)))) (q (q (q (w 0x358a026c04d0189 0x444a6823704ce 0x2c0c56c4267802e 0x2be657c8390929b) (w 0x234a505ca0b0cad 0xc52581c82b0182 0x187410a8c850276 0x35b60b7891a9ad7)) (q (w 0x32346b7cb3110e1 0x35c632b8b1709b2 0xc1618685ef0609 0x4400c813b01fd) (w 0x20b467888d0861b 0xd546594d73917e 0x147c24488a09aeb 0x19b43334d7789da))) (q (q (w 0x143400e466786d6 0x18542ed4d798a42 0x53407987308bb7 0x41c1854d7b82d2) (w 0x70c2b94d7d85a6 0x24ec41f4d7f8f96 0x360e1a786689b03 0x2996165835514c9)) (q (w 0xff44c38d7f1151 0x10142038443088e 0xa3c3d44d7f89da 0x131c2668195114a) (w 0x110c223856d0ae6 0x7ac404428f8a22 0x7dc0fe87308adb 0x112452983069b0b)))))) (q (q (q (q (q (w 0x32a40994d87888a 0xc2c182835b06ba 0x223a6c4c86b0872 0x81c2c34d8b80ba) (w 0x363e0d1868e9b1b 0x12f40818a530609 0x111422384490996 0x342e68588a494a7)) (q (w 0xcd26c8c0550455 0x364e16b809f0e06 0x365607480f10a49 0x9ac1388077103d) (w 0x8040fc87309b2f 0x366e28c86469b33 0x20946cec0e90f95 0x101c1fe8809067a))) (q (q (w 0xce26cfc857080a 0x11246c14da1903e 0x273c4524d83888e 0x77c10c4da39b0e) (w 0x369e10c85869b4b 0x1114050844905c6 0xb5416c8da69b53 0x180422280a10892)) (q (w 0x36ae69789ba9b4f 0x32026d6c4670955 0x18542c34daf8342 0x11241838db1840e) (w 0x22c43068db3888a 0x18546c14db58596 0x22926dacdb51b07 0x22e41aa8d8718f2)))) (q (q (q (w 0x21ac3b984391b6a 0x22b430682cb0562 0x39c3984db59162 0x1f2c4f489671b6f) (w 0x368c19e87a91012 0x19241aa89850702 0x28404f840707fa 0xbec1588383080a)) (q (w 0x22c4456860d0596 0x22e433585da9b73 0x22d46da88a91b72 0xbe46ce83288bb7) (w 0xff416482fb0706 0x176c4128407080a 0x78c6d882249b3b 0xac422284491b3a))) (q (q (w 0x22c43068db3115a 0x14643e54d9d9b06 0x36c6202840707fa 0x223c645cc8b05f1) (w 0x361c3d483290592 0xbec1c188ad14a6 0x1912529c8b10c1a 0x18a46b6457b8af6)) (q (w 0x171452b8cdb12da 0x178405a844f0b92 0x21ac3b984390bce 0x27bc45888ad0562) (w 0x36c452988a5111e 0xd5445682b10722 0x15ec6d382f894a7 0x14442b784cd0652))))) (q (q (q (q (w 0xe440ca8a531142 0xac41c18443088e 0x15ee1aa82fb115a 0x101c1fe89190f95) (w 0xf1455e4a53880a 0x17ec4b48c3d090e 0x190c4e38d8709da 0x31e42e485c5114a)) (q (w 0x2d5c0d1819b15f2 0x1dcc21c8a531142 0x183445682b110d6 0x19e445483551162) (w 0x20946ce88b90af6 0xf161c188b50bb6 0x29fa2bdcd930c85 0x15ec2edc32b15fe))) (q (q (w 0x2b3c1a783830cf2 0xac445487a90342 0x2b3c1a78a85115a 0xac422384490f52) (w 0x2a12529c8ad1152 0x190253fc4470892 0x13745628a858b42 0x10e43e589191142)) (q (w 0x22a4158886b0ee6 0xd5c1c188ad0cf2 0xb7419a814706b2 0xff41a78a7f1172) (w 0x248a26ec407080a 0x24ec6cf8af98cf2 0x294c1c184470892 0x22b415884dd071a)))) (q (q (q (w 0x11142238a7689bb 0x14444e188a094a7 0x294c2b788a509da 0x294e0ca8443088e) (w 0x2c9c57fc4ed1385 0x132c45088a51adb 0xe346cf8a53099a 0x22b4158838316ae)) (q (w 0x17246084a5389ba 0x1742f082291742 0x10e4322888f0b42 0x1f2c28c88ad0ee6) (w 0x2d5c0cb819d1823 0x24ec45c8a530f52 0x101c22383fd0892 0x137445682b1080a))) (q (q (w 0x294e45a83c5107e 0x28fa6cecd2f05e1 0xd641ab87730872 0x81c30e85869b4f) (w 0xe4c6d380ad0452 0x22b415884450892 0x29fc45c84dd0aae 0x39c40f4da7869e)) (q (w 0x1ddc04f809712ce 0x101c1fe8d9f0f96 0xb741998383080a 0x367e1a787a91b4e) (w 0x111422481df0b0d 0x90c1328d7a9b4f 0x101c322861d1b4e 0x2fbc6084d7b8142))))))) (q (q (q (q (q (q (w 0x22e41ac84dd0562 0x10141fe834f14fe 0x22b441f8d9f080e 0xe0c17385da89bb) (w 0x3cc40f45db825a 0x1f2c0ac8d7a94ff 0xe1c2ed88251b26 0xcd41998d9f09ba)) (q (w 0x20fc529834f05ba 0x101420383fd078a 0x207c12143c5916a 0x2e140ed80cf006a) (w 0x28404f8097080e 0xb7419983350eee 0x5343e544dd86ca 0xcd4202840707fa))) (q (q (w 0xf1442b82dd06ca 0x294e59388b48bb7 0x22844ea81e71995 0x294c276851f1aee) (w 0xf1445a886b0ee6 0x55c40f8021048a 0x101404f80970bb6 0xb7419983350eee)) (q (w 0x215c26e882506ca 0x6ec1d044dd878a 0x345418945db8646 0x18746d34a53862a) (w 0xb7419984dd0486 0x215c050840706ca 0x7ec39844dd878a 0x16ec2b64c11806a)))) (q (q (q (w 0x20fc45a86411262 0x13b44f7456d89ba 0x11542af85e71997 0x2924452852d111e) (w 0xa9c0f58225040e 0x111c33388b9088a 0x19c445488ad0892 0x22d41e288570ada)) (q (w 0xd3c4f482189a2b 0x14b44528d871492 0x28444784550abe 0x22e4165860d088a) (w 0x22b422484470cce 0x22a445884dd107e 0xf1442b856d0ce2 0x34544048b2709da))) (q (q (w 0xa3c447456d916a 0x215c33884dd107e 0x361a147c8b5078a 0x22946c985fb069e) (w 0x20fc30689c30912 0x190c27688b109ba 0x215c338828f1142 0x22d42b68825078a)) (q (w 0x10141fe8d94851f 0xa9c49188089a2b 0x14c429585c9158a 0x368c2fa89690caa) (w 0x183443587730872 0x137441f88ad1152 0x111c33388b91162 0x1ea432085a10892))))) (q (q (q (q (w 0x22d414786431a2a 0xf1442b856d104a 0x34541a7857a9a2b 0x15ee2b68825116a) (w 0x183417e82ff1b11 0x22e445884dd107e 0x22d422484470cce 0x292217ec3c510ae)) (q (w 0x229468ac4450892 0x267c1ea4d77821e 0x229437b852d095e 0xc0c69d8d150d16) (w 0x22a430687730872 0xd6c1ae88b1051e 0x112422386671172 0x369441f83c510ae))) (q (q (w 0x22d41a780a10666 0x13742b6882505ae 0x35ec6bb830a9af7 0x22c441f860d05fa) (w 0xb5c1a783331b4a 0x28426e856d104a 0x374074815685fb 0xd3c19a82fd0f52)) (q (w 0x209420282d7013e 0x21b419a42fd8ada 0x26340ab8d851aef 0x101c19280dd01d2) (w 0x35ee16b8405013e 0xccc6c4c3991319 0x345410c8da503b2 0x368c2fa8949114a)))) (q (q (q (w 0x15ec17e8d7b0f52 0x22a433382d71172 0x18342b68825051e 0xf1442b84dd107e) (w 0x2842238449116a 0xacc6b841d99162 0x32a41148489026e 0xc14450810b17ba)) (q (w 0x3454262820708ea 0x111421c84470c36 0x368c2fd886b0ee6 0x188432a85c9107e) (w 0x15ca147c8ad03b2 0x22946ad88a90e06 0x111c1cc8397051e 0xd3c0ec809f0886))) (q (q (w 0x26340678c10851f 0xdac4de88b9051e 0xd942b588b106ca 0x57c134428f8f52) (w 0x20243e5814d1b0a 0x101420383fd190e 0xb1445682b103b2 0xd3c196828f10ae)) (q (w 0x29fa147c0a1012e 0xbf63bb809f012e 0x2ffc20c86250e09 0x179c31d8637160e) (w 0x16ac1a08cb504aa 0x27c0ab82fd1012 0x21ac3b98439080a 0x22b4158822d03b2)))))) (q (q (q (q (q (w 0x3614121432d90ae 0x259c196439783b6 0x101420383fd0f96 0xe5a196c2d70666) (w 0x23d21cbc0a1080e 0x22e42e289a316be 0x20fc4548ab50cde 0x260418f84f709e6)) (q (w 0xe9c1d085e10bce 0x202416182a70b56 0x564398881f039a 0x259c07b88a101e6) (w 0x10e4050809f012e 0x76443587770ee6 0xb5c1998147115a 0x33c0ab432d865a))) (q (q (w 0x101404f832d078b 0x30d2147c7a9051e 0x278441f432d8686 0xd0c4bb88b91276) (w 0x764223844903d6 0xd3c30a86688833 0x20fc30682cb1b46 0x22c422384491276)) (q (w 0xe840ca813489bb 0x12aa10fc295043e 0x171432884151886 0x82410f85e10bce) (w 0x3454452810f0616 0x27a410c87310042 0xc9c1658da3069e 0x1dcc21c80a1107e)))) (q (q (q (w 0x29a420c88090c12 0x1f2c0a68d6510ae 0x22b43d484dd1172 0xa3c41281d91162) (w 0x87e1fe8405080e 0x18122b6cd8b044d 0xba42fe857b88ce 0x11242c382070ada)) (q (w 0x414065456d888a 0x1a9c60f868d0d1e 0x21ac3b9843903ce 0xbbc2fb85f9115a) (w 0x8430e856d0bf2 0x27a42e485c50e62 0xbec1b282dd147a 0x215c3e5814d043e))) (q (q (w 0x10644048d6512ee 0x1dcc202840707fa 0x22e43108609028e 0x22b4147882509ba) (w 0x41645881d90f52 0xfa40be8a570d51 0x17642ee86550ca6 0x17411482b3053e)) (q (w 0x11242c38207111e 0x18244358773088a 0x16a445888b90c42 0x87e0ec88ad0b46) (w 0x223c2b6c10f133d 0x187430d883f114a 0x87e32487a9043e 0x1ea410f84dd1171))))) (q (q (q (q (w 0x416082828f104a 0x360445c421f81d2 0x111c22486090c1a 0xc5410a8db6851f) (w 0x53408283230c3a 0x36646cb44dd85ba 0x35942d085ab1012 0x27c04b8857058a)) (q (w 0x76445687770142 0x17e41b284dc8bf3 0x111c224893b1172 0x137610f8825029a) (w 0x41407389e90e61 0x16ac20c45f9829a 0x202220cc1d9115a 0x87c41284190bf2))) (q (q (w 0x3041cd85728bf3 0x22a407588a114c2 0x215c45281bb1072 0x17e41a78cdd1b0e) (w 0x20fc16584191012 0x111c10f882509ba 0x22b40ec87770886 0xf14458828f020a)) (q (w 0x342a082c405013e 0x111c306883f0c16 0xc6c42b421f888a 0xb9419a892b069e) (w 0x22b408289771172 0xb9419a428f83b2 0xac41c6834f020a 0x36744dd43c5915a)))) (q (q (q (w 0x1dcc21c865709b2 0x16a464780c710d6 0x22e45078621051e 0x215c08282e51256) (w 0x764456821f078a 0x414172894b1162 0xa3e07087ca843f 0x101c1fe821f104a)) (q (w 0xff4147421f880a 0xa3e4128405080e 0x168c697846b1375 0x10e453489d50912) (w 0x22b40ec886b0ee6 0xe6c12e8336878b 0x22a40e180c102d2 0xf1431984f71afe))) (q (q (w 0x38c4508a6117ba 0x22c445680c70eee 0x18841a188090f96 0xcfc42b892b1172) (w 0x87c14782e5020a 0x764203840507fa 0xa3e1e8857c843f 0x265a17ec2fd0671)) (q (w 0xd3c66e43c5820a 0x252c66e44438cd2 0x215c0ec810505ba 0x2a7a223c8ad078a) (w 0xac4082838d069e 0x209445683c510ae 0xb5c17e4447888e 0x1f2c404882505fb)))))))) (q (q (q (q (q (q (q (w 0x215c2238341067e 0x101420383fd078a 0xf1610f810503b2 0x41419a887b1b51) (w 0x1dcc54b4447878a 0xf1441f820910d6 0x843008da089bb 0x17f426e82070b0e)) (q (w 0x195408884a30b8a 0x22e445286210cae 0xdac1838d8710de 0x10644048447069e) (w 0x111404f80970892 0x183410f81050eee 0xb2c0ec88b1115a 0xce220cc3c5107e))) (q (q (w 0x106441282d7020a 0xff407987ca888b 0x27c40f8405080e 0x20942228777012e) (w 0x279204bc21f0832 0x369c6bf83350732 0x111407b82431142 0x16ac3e586350142)) (q (w 0xb5c49588b90c42 0x22b40828419104a 0x101c04b880903b2 0xcda04fc3fd080a) (w 0x25c04f839710da 0x101c20c882505ae 0x246a04bc21f020a 0xd4c20a80b50c4a)))) (q (q (q (w 0xe4c647863706a2 0xd04643863b0bce 0x21ac3b984390b56 0xac40ec83c5107e) (w 0x27e456809710ae 0x101c1fe82fd0f95 0x202410f8105080a 0x360c45c409f813e)) (q (w 0x209419f8cdd130a 0x25c42b82b1013e 0x22b40ec83c5107e 0x27e2d4863a812f) (w 0x283204bc0970fd5 0x4a426240a189ee 0x76615a8392820b 0xcf4472421f8346))) (q (q (w 0xe5e16e831885fb 0x1f2a1e2c6791231 0xff628f85090a36 0x1f5c28e850b1735) (w 0x182446c44059186 0x10542b144078562 0x147c46f44198ac2 0x203221cc8c10faa)) (q (w 0x2c9c40544458b76 0x210428f87be888f 0x2d6446d44499096 0x36bc327839089bb) (w 0x68430488d91132 0x14242024407880e 0x182446945f9881a 0x18243ea4407880e))))) (q (q (q (q (w 0x182420388df0a32 0x193e5938812880f 0x17bc1768667867a 0x1812203c609080e) (w 0xb84302473185be 0x182420388de8ee7 0x1dde19f8a10880f 0x3141984407880e)) (q (w 0xd401682710852 0x5a4067876d001a 0x1e413381c30a2e 0xd94536888b1516) (w 0x278c46947a9812e 0x184442485ed0f52 0x2b8409947a98c12 0x1db400689cc8fd7))) (q (q (w 0x5a4067814b1013 0x1e413381c30a2e 0x293c469481f812e 0x29b454587a9103e) (w 0x1f5440983651116 0x101c4308a110686 0x1ea630886091092 0x202604b82671011)) (q (w 0x90c68c830d0639 0x259c0a588091892 0xb741998283132e 0xb9c30387d506ca) (w 0x1824424840710c2 0x7ac177430d8c22 0x29b4412c813103f 0x21842f78365061a)))) (q (q (q (w 0x18243088849080e 0x101e2f782ee861b 0xce01989ab07a1 0x78c2dd857d04e2) (w 0x23043d488df080e 0x17bc412830d0c12 0x11ec695430d8c12 0x19123d4c507080f)) (q (w 0x7ac4ca482589da 0x20fe16e86049073 0x184442488578c0e 0x183c186848304c6) (w 0xb8c3b4430d8c12 0x17b4244486b81a2 0x142428d8a8a90db 0x228601b849c911f))) (q (q (w 0x16fc545853f080d 0x1f5428c86450b6e 0x1fd2452c33d1026 0x1eea186c609061a) (w 0x22a628f83fd0476 0x6c009840f16a5 0x238a456c097145a 0xcfc3e048b193e6)) (q (w 0xd0c3ff48b58fae 0x1f3a45cc94110c6 0x9a24a5c7bf0c26 0x238a4f2c079006a) (w 0x27e24f9c8170686 0x8d41c04a7f85c6 0x14342db8d208703 0x2b866b3884a952f)))))) (q (q (q (q (q (w 0x28a0d8c0970361 0x25c49640a3812e 0xcc604b8330925b 0x240a49ec0971279) (w 0x25c0da4903812e 0x264e04b8992836b 0x25524fbc09713ed 0x25c1b64955812e)) (q (w 0x277e04b89de86db 0x21da00ec0970039 0x25c43f4877812e 0x2a9e04b8aa690ff) (w 0x260a4e6c0971399 0x25c00d4983812e 0x4e04b80128037 0x2f82571c09715c5))) (q (q (w 0x25c65d4be1812e 0x304604b8c7497ff 0x33ca60fc09719a5 0x25c1334c35812e) (w 0x31d604b8d6284cf 0x35e265dc0971ab1 0x7c464c4097812e 0x159426c853c99a7)) (q (w 0x63e0c784ba99e7 0x1d1a25dc4930af9 0x7ac2224d0b879e 0x345628d8aae888b) (w 0x356646189231015 0x272a583c2ab160d 0x9dc64c4d63869e 0x226c49188049acf)))) (q (q (q (w 0x35e628688509ae3 0x35ee46b85190fb1 0x35fe45e85190f99 0x3606186886d1189) (w 0x13020c2c185125d 0x22726c1c0470096 0xc3443288d719d2 0x2ca66bd8b289b0b)) (q (w 0xc342f78d8785da 0x364e45882ec9b17 0x1fe46c285571b16 0x361618685ef10ca) (w 0x10e631684390ccd 0x120c21c8b0911b1 0x224a21cc86111a6 0x284c4024d8b99d2))) (q (q (w 0x36563228b270b42 0x13b428f89bf0f8d 0xac41c9833d1b2a 0x33a444b4d978342) (w 0x11d441f4d979b2e 0x367642d88351b33 0x183430586071b2e 0x3d43e84d978872)) (q (w 0x181416f82e10f8a 0x367e42288c708ea 0x183430586071b2e 0x215c3ef44398872) (w 0x182c3f784750c1a 0x10e621c88578fea 0x2c226cbc1e30af9 0x34726d0c8d9067e))))) (q (q (q (q (w 0x36844304d1d85be 0x368621c88d311be 0x15f26d1c83f15c1 0x7439a4da789ba) (w 0x11d46d18a109b53 0x183430586071b16 0x183430586071b3a 0x182c21c86071b3e)) (q (w 0x4d221ccda10c1a 0xb741bd83170206 0xcfc570889b00ba 0x215a6c5c60d0c0e) (w 0x8ec50444398872 0x14342dd8a8b1413 0x199c3ea88130a42 0x199e2f782ed067a))) (q (q (w 0x234c4608cf111be 0x367621c8d8510c2 0x68459389b11009 0x143443488829b43) (w 0x21043e6880b0a42 0x368427684891b5f 0xbb430685ed067a 0x367421c8d850bde)) (q (w 0xb9c1958d8a9b43 0x28446ce8d85025a 0x2c2a6c5cda10342 0xdec290850d14da) (w 0xcf43dc87db164e 0x18343ef8da185da 0x1fb467887f70bde 0x367421c8d851b16)))) (q (q (q (w 0x7ac2768b2a9b17 0x17b42f782ef0912 0x36c64f188629657 0x362c42c87e11656) (w 0x22b221cc4390bda 0xb741bd852114da 0x203c5938b2b84ce 0xbb46c5c33d0fa2)) (q (w 0x183442285ef0c0e 0x36d619f82ec9b67 0x10e442e8db311aa 0x10e66c285ef1b3a) (w 0x36766c2866710c1 0x237a0c6c2150319 0x21846ce8db38eee 0x11d46d182ec9b3b))) (q (q (w 0x17bc30388c3119a 0x23c26d1c60d0c16 0x224c45d8ab9088a 0x356448c87e4888b) (w 0x11144a8834f05fa 0x155c1868da30cd6 0x10e46c282b10c16 0x11162f78db51b3a)) (q (w 0x190a3f2c66b11b5 0x236c45f88f18a22 0x111421c8d850fca 0xfe42d844458eee) (w 0x1cdc22e84ff0bce 0x1bbc378870d0e32 0x2c9c3fe47379792 0x81c1cb8ae10eef))))))) (q (q (q (q (q (q (w 0x1744cf82290206 0x122c59f84ed0e6e 0xcfc19e8b690912 0x17bc30382b105da) (w 0x254239bc60d0bda 0x18344238da386f6 0x361430588c90fca 0x155c6ce84450e6e)) (q (w 0x4b4173832b0872 0x163a222c5ef1b6a 0x267c081858f85ba 0x214c30688350c0e) (w 0x4b4173832b088a 0x368a222cd9d1b0a 0x1f7c3fb87378cd6 0x361430587ef0c1a))) (q (q (w 0x36d46ce84450872 0x10e62f784450fc2 0x111613389671a35 0x1f5225dc4bb0c09) (w 0xc34470866d1232 0x204c1b584449b0b 0x238450883430faa 0x23046c288df061a)) (q (w 0x14343ea44458872 0x19b4321895d157e 0x36144f188de9b0b 0x17b447088d3088a) (w 0x2c9a222c439061a 0x36644674d9d8a3e 0x368e30389bd0c16 0x2aec4d881990d51)))) (q (q (q (w 0x182c5a5cb4b153a 0x36e633689189b6f 0x18fa6ddc5d1125d 0x36644494dbd8b72) (w 0x36fe30586071696 0x18346df8db71075 0xb744234db7888a 0x181c46484750c0a)) (q (w 0x36fe222860d0c16 0x103c00d801d076d 0x36fa1e5c3cf0796 0x182c3038d9f1b6e) (w 0x157a6cfc4450c1a 0x2d2c4484db788be 0x367c45e88bf0c16 0x4c1024d9f888a))) (q (q (w 0x2cbe5a58b2e9b7f 0x2cbc32184ed1b01 0x182c21c8383113a 0xc3446b84450906) (w 0x2cbe18688e31b3e 0x1cd46c0c1eb18b5 0x4c00e8aa5172a 0x355c2d9850d0036)) (q (w 0x19b4491895d0c86 0x226c5a588da9b83 0x111430584391b82 0x13b44364b4b965e) (w 0x2354436c66d0c86 0x2cbc6cf84391696 0x17b44f188d69697 0x27345814dc1861a))))) (q (q (q (q (w 0x265c0ca8a7b0296 0xd0c40789b105ba 0x211444a837105da 0xc3417385ef149e) (w 0x2d2c6e0860d0706 0x111621c84451b3e 0x1f5a581c4ed0911 0x11146cf843910da)) (q (w 0x743e2486d965e 0x1f42597c01b0026 0x367c222886d13c6 0x361447044458bda) (w 0x2d2e46f830d10db 0x7ac11582a711b9 0x227402e8923102e 0x367e18688e30ce2))) (q (q (w 0x4c00d801d0e91 0x212c5dc88cc9b83 0x36f628a8dbc9773 0x24bc67385d11b81) (w 0x182c3038a2b06e2 0xdac4a84dc38cde 0x2ee43378dbd1b86 0x367c337860d0c16)) (q (w 0x2d2e22284391696 0x2ee61868da311c1 0x70c06082bf0661 0x231417687d913e6) (w 0x18b41c185ef1772 0xc3447089bd0f26 0x2ee62228b4b0872 0x118c3018a7b0145)))) (q (q (q (w 0x367e2878575093a 0x124430280f51a39 0xf2c3ea81c31b3e 0x19942e885491516) (w 0x2304186892f1986 0x184c424837119ce 0x1812248c66f0c0e 0xdc41ba812901ae)) (q (w 0x1514492866f12a2 0x12444658263098e 0x35e09686071182 0x145c23184d10ae9) (w 0x1f5448180a31516 0x198c2a48cc30ba2 0x181c4a88ce70cca 0x35c241866f025a))) (q (q (w 0x11145dc836b0f16 0x273440640d78872 0xb741a183a714f6 0x1f3c2a481c305da) (w 0x181c4a886651456 0x182c337830d0bde 0x10e42228bb901ae 0x10e45dc836b1696)) (q (w 0x152c6ab8b0a81af 0x1fbc30383710cca 0x1fdc3368dbb0c16 0x1fe43fa860d0fbe) (w 0x4a606b8439061a 0x215a222c3d707c5 0x293c094449181ae 0x1fb2094c0d70fe2)))))) (q (q (q (q (q (w 0x4a606b81290922 0x4a4248c66f12a1 0x18343f787df06e2 0x35c3fa87f90c16) (w 0x337a06bc30d0872 0x11f4302412985c2 0x10e62a58d2a861b 0x215e24183fd0809)) (q (w 0x293e1bd82dd0639 0x16fc2db843915a5 0x1efc22487fd0c8a 0x10e623a84831096) (w 0x15f25a5c51b165d 0x14845454bb98b66 0x14845694cdf8a1a 0xcfc4614d1d8a1a))) (q (q (w 0x19b40c24d9f90b2 0x36f62e885869b47 0x198268dc0e31a35 0x162448d4dc38cd6) (w 0x70c28982609b8b 0x152c3324261898e 0x250e4a1879e9b8f 0x19043ec8a97102d)) (q (w 0xcf454bc6431aae 0x372e06d875a9b93 0x373619e89231025 0x2264630864d0635) (w 0x236415888e111a6 0x218433c87f51b9a 0x373607587d48c9b 0x1936430864d1b65)))) (q (q (q (w 0x22b26e7c5ef05d5 0x321453686450a2a 0x16ec18d834f05ba 0x22946e781eb1026) (w 0x183c46581230c0e 0x238446c80d70f66 0x21843fa864d1b66 0x22962c58c168c9b)) (q (w 0x193447086111091 0x305e1588c608c9b 0x1db26e8c6830bc5 0x23026e9c0db04ce) (w 0x19ea6eac4f71b9a 0x199c6d94dd78aae 0x305a326c64d10c2 0x17a461346678b86))) (q (q (w 0x307e0098c1e9b67 0xe326ecc1b90145 0x1dea6edc3510542 0x16d45454ddd8036) (w 0x15fc2214ddf8b7a 0x378666f87d48887 0x28a6f1c1231289 0x378a6f2c1c50366)) (q (w 0x21244658de78646 0x181c47086110c1e 0x37a606b87b30c9a 0x15f2196c5e90659) (w 0x37b61e78deb8402 0x39c06b8dd30f65 0x1ecc46c832d1026 0x19b446f87d501ae))))) (q (q (q (q (w 0x19a2196c64d1bd2 0x20243ea4dd38a96 0x20261a183a11026 0x259c404854d0325) (w 0x17a431c87d506d6 0x21220c9c4f70c9a 0x181c32686111bce 0xc4a404c60f1196)) (q (w 0x36143264def8b02 0x20243d94d859bd2 0xd0c50d480981ae 0x1e2c4e6881311b2) (w 0xcb46ea83a71bd3 0x234c2a68d8511be 0x181c13184bf0a8a 0x184c465880911c2))) (q (q (w 0x35c3d983231092 0x35c3d9813b0c9a 0x193440488e106d6 0x27342a6866484c7) (w 0x37563c583431026 0x153446984f71bd1 0xcb4303866512a2 0x20244708d8511be)) (q (w 0xc8c42486131196 0xe9c32680d70f66 0x98e19682630c9a 0x98a6eacdd5074d) (w 0x193440488e106d6 0x181c6ea863884c7 0x2024470832d0bd2 0x237c26588d309ee)))) (q (q (q (w 0x98c26488c11b0a 0xc8c42486131196 0xdac06b87b30c9a 0x98e326880911c2) (w 0x212419683710749 0x238413188cb0c26 0x19a2f4c64d1012 0xea40a28ce1017e)) (q (w 0x204c48287f480cf 0x17bc0338121139a 0xea406b87b30f16 0x361446f8dd504c6) (w 0x202447085e90c9a 0x37a2033c607065a 0x234c27b81930242 0x19c26484cb1182))) (w 0x361446f80d70f66 0xea42f4880911c2 0xdac131864d065a 0x19e40488e10c9a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,89070240825456),(23,296760788041313187719861354584475723505797),(25,116561454334093),(28,1153060608600146093),(38,515036254982392440543783493668),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(51,87968984260661),(52,10201669764),(61,108312365498509),(71,14942214005766452543494),(75,1139539363417579677),(79,563012082002927676),(80,563003285440004149),(81,95668115996806),(96,3570132465858263811203232050970677),(106,117658147291287),(107,7986389017),(126,116559172567192),(130,4990022472863264961743147561582738),(132,1764762774112797123438590556241924),(138,10256632915856673923090),(139,10256777031044749778962),(140,10256777044239291973655),(141,10256777044239291965458),(148,109413689352324),(149,963857191877664914),(170,14698250387),(192,819743653069250706),(193,563003285439946788),(194,9445881489759491514502),(195,572025879736582189),(198,609131183648982553635614556306),(199,4990007617582793537179848369430674),(216,1013405584475791494),(218,1013405584475758726),(227,1139539909952176268),(236,508942496047562769),(262,1324083581899038754),(263,1324087980348203042),(268,100067236438178),(271,508960088569380881),(300,737830399072475484677902450700),(304,9408852905719825440925),(307,11611168925),(322,2535581004224924722399880098947078),(327,1062966073983533188),(329,14094360754),(347,1582186420220897410657437207363590),(352,12886352044),(355,25692736069540179337207812),(382,508942496181952557),(386,34088551759894),(390,135254360080531),(393,855785096552431766),(397,508942496182009897),(406,141295298207797),(408,824253850101874822),(432,311984466314865308045613858822),(438,869299743725060230),(448,76773873955540853058789534),(459,1107986675685179542),(470,89070240825411),(474,222108463161378),(475,887298196832829572),(476,109412279795844),(477,950348591616016516),(482,9372085523309775028381),(483,1459208065542299652),(484,1459212463857246212),(485,128657491927237),(488,116561924366468),(490,21878079559),(491,21878194247),(492,1753287),(509,14942340130748496445506),(510,139103926198485),(511,923326993851793540),(514,1135035763789889620),(515,999920078253908125),(516,986377388634980484),(517,1058434982672908420),(519,128657491853447),(524,53332622811168),(529,1207024624592855044),(540,77076954059751089504698412),(545,5172623582533229720967135235579945),(546,1468220762892083268),(547,1139531666231558188),(548,995395581529194550),(558,12396644407632368042000),(559,12396716465226405969936),(560,12396716473473078755344),(562,15034097868),(569,15052948535398095282194),(575,122060556427411),(576,981902380739747986),(584,1148541614467588286),(586,14161641669),(605,9076861055287489347748),(606,999917878962077846),(609,1148541612991053984),(622,130300450308140),(663,2150175607069896720337866078683142),(668,12913153249393756520478),(669,12913288357932669026334),(670,12913288357382577635358),(679,1008928926708973726),(680,1144037465621479582),(681,1144037465621446814),(682,1144036915530088606),(693,100065961246871),(694,391853303446970393),(699,12282355885),(701,16510238803),(706,631423777164700929411572449430),(711,1148553157259223190),(715,1360499281025226840769628169463433708523732998),(739,508966138701799465),(742,1648379043718709294),(743,1648386740300103726),(746,139654017663150),(749,7121298996998213705881),(764,995415928467325012),(789,14757962780698666156122),(806,105561170305077),(807,139102985846828),(812,69826371108926),(813,46733808074805),(819,8818052627322271965225),(827,77379554490089512451178649),(830,163421384845592134983488684036),(831,14352044320389790793794),(832,423386199433338905),(833,1148553159809417327),(834,14647012050793696116740),(835,14794586003383372529668),(836,14794766178158820032578),(837,14610172612439680614406),(838,15089733908562725355524),(839,15089787958356128956422),(841,3252489),(842,3350793),(844,3219725),(846,3350797),(847,14351918195407746891782),(848,139653010940059),(849,216061149208610),(850,14794640053176776130566),(851,224307486416930),(852,387348603703902224),(854,3252503),(856,3186971),(862,3318049),(863,3350817),(865,3219749),(867,133713241975774694476219695108),(869,3252519),(871,3350823),(877,3219773),(881,3350845),(885,89070240825351),(887,3219781),(888,3252549),(891,3252551),(892,3285319),(893,3318087),(895,8255144021),(896,33854018603825024037568558),(897,14832353435),(898,262472305979671137239970709570),(899,218260172464162),(900,131403183644834),(905,3187039),(906,307038147467709264539097890822),(907,3219805),(911,3187055),(915,89070240825423),(917,3219821),(918,14499438098204019703812),(919,14499618272979467206722),(920,135254024577187),(922,89070240825416),(923,1148557008301646007),(924,774708206148550700),(927,89070240825384),(930,1144003375592931454),(931,89070912028804),(932,963859390498111574),(933,810737003167514676),(937,954852191243370580),(941,864780198695960640),(948,819744202422255670),(950,89070240825464),(953,135254024577171),(955,1139531664218046508),(957,729666712316706840),(977,1134996176338190460),(980,1013431976647647389),(994,1008895386771816544),(997,128657491853468),(1010,1157565307067269232),(1013,609123930057148788238566236168),(1025,8043699256026075586624),(1028,69827042402357),(1039,29140413947945),(1042,16980475997),(1052,562979093835259945),(1055,16510501047),(1064,1053962173800874068),(1067,128657693253756),(1076,8043735291420164317268),(1077,100067571695670),(1078,139101173956728),(1079,531458844581601302),(1081,76168968148188647481917488),(1083,7121226932256075022470),(1085,16577446042),(1087,7121240444705097097350),(1089,17114259626),(1091,14647012061241271173124),(1093,120409476751517),(1095,1139539363417989240),(1104,990910679573217413),(1106,33854018617335822919680049),(1108,1139532216055193644),(1110,74357571977933870901641378),(1112,9372081002112122069045),(1114,1135012669683114037),(1116,1135012670756855861),(1138,508942496182009901),(1139,423386197889835030),(1140,436896996973273119),(1141,52594619603403980974112900),(1142,8707723487088370475148),(1143,11252865191024542220294),(1144,140754468741333),(1145,101167217877155),(1146,2150158270771006118228631549427716),(1147,120408536825988),(1148,4026982453),(1149,1582191371073917402547305542893572),(1150,135254628515987),(1151,436884902144081945),(1152,13221142610),(1153,1013416030708703366),(1154,270245118056177705),(1155,8707655931444088512657),(1156,121504424476780),(1157,193140408490553001469529890820),(1158,139104060350621),(1159,62129654865929),(1160,14430126258),(1161,135254225862803),(1162,129756667609221),(1163,9076770979996407218326),(1164,140754468642973),(1165,2150158270771006118235229424582662),(1166,1004422574141300882),(1167,1157564200911634496),(1168,954858789118541908),(1169,17181941933),(1170,9408839395470833500310),(1171,5839167556),(1172,12349513891),(1173,140200686010522),(1174,106115691053190),(1175,1153061708312879287),(1176,3691421732),(1177,68725986992188),(1178,1067457577238274221),(1179,140754468831325),(1180,140754467790941),(1181,140203706269879),(1182,801729254693929094),(1183,531458844581601318),(1184,1135001668459929653),(1185,9298023787845046935576),(1186,1107991623554752662),(1187,563003285440167968),(1188,572024229395619902),(1189,117659959263351),(1190,21103076621985871993854918100187742214),(1191,67078128689202),(1192,1153061707440644286),(1193,1148557008301646014),(1194,140200551514246),(1195,9298167914030587977789),(1196,139654017687730),(1197,1013430877136019603),(1198,140204713017537),(1199,100617260621981),(1200,1582191373794443236556237485244420),(1201,563000534513328169),(1202,100059585093677),(1203,12751970451),(1204,69825297104947),(1205,40136872591377),(1206,544987237797502998),(1207,311995044932295771764765736966),(1208,35738288791561),(1209,77682191642742458437296268),(1210,990910679573102739),(1211,69827377856572),(1212,9408947493956786569394),(1213,508966138030718993),(1214,508966138030858257),(1215,436889300727177233),(1216,68726725247061),(1217,981896881704902803),(1218,571992890830938160),(1219,563017030879158357),(1220,193137991266166129909121024006),(1221,311984466277931287501548421126),(1222,12349513892),(1223,106115020128409),(1224,855785096552374425),(1225,140754468626603),(1226,562979093835259940),(1227,12953510042),(1228,100063477383175),(1229,508960089106333704),(1230,135255903486023),(1231,40134926082070),(1232,8707786537483153735837),(1233,216197523877076997),(1234,117111747092643),(1235,1153060607593390253),(1236,1143983578947133485),(1237,13758660749),(1238,869299194036486193),(1239,15838257189),(1240,40134926139417),(1241,13221199957),(1242,53330676228118),(1243,436901396898586646),(1244,7969961829224420925593),(1245,14610298737421724516418),(1246,139650191532151),(1247,508960090381426720),(1248,292766964148150304),(1249,6174728277),(1250,1947311891813782304172406491709446),(1251,14462598659850004201478),(1252,508942496047669280),(1253,1148553160883159135),(1254,869292046472691846),(1255,391847256133091353),(1256,91812442480648),(1257,50583239622709),(1258,50583239565348),(1259,13154680941),(1260,90168342839381),(1261,508960089106317320),(1262,4169401049958951755801),(1263,7121267466302190198918),(1264,562980193548214308),(1265,68725986992210),(1266,7563957798874498965637),(1267,3286111874179291240596150509764612),(1268,12752101539),(1269,436889300727308305),(1270,531454996156563478),(1271,16980344941),(1272,15053020595190753755202),(1273,9372080991117005791285),(1274,995381289220677764),(1275,628947897159993720095179522198),(1276,17114480818),(1277,30238247641096),(1278,47832447000584),(1279,508967238280536103),(1280,14351864145614343290884),(1281,572025880072405054),(1282,531478088451285062),(1283,738659064875810901),(1284,140203572158637),(1285,4990007617582793217391287194861591),(1286,68725651243061),(1287,69827377725500),(1288,7986446389),(1289,508966138030923824),(1290,531472590490353686),(1291,563000536661000252),(1292,563000534983090216),(1293,563012082002788397),(1294,270246217769132073),(1295,129204562976922),(1296,680108421227929685),(1297,68726725288021),(1298,71636418769958504596865160),(1299,50583374045252),(1300,1153061705292841120),(1301,117659958976631),(1302,121510733267122),(1303,90168342880341),(1304,9298226489421435977940),(1305,130300517294165),(1306,508967237542289425),(1307,12949965645805820968966),(1308,15839035525),(1309,1153061708850094270),(1310,21103969179245190470663636960839802886),(1311,237708063293524588112805756934),(1312,193137990638882247014325813254),(1313,170159960631519699615196763131395841441798),(1314,135253218680871),(1315,4501537032622934736915),(1316,130856313733286),(1317,7969885235041178214486),(1318,292183169190877664491053064261),(1319,1148553157191975062),(1320,1058441031597719692),(1321,57430765657770610398552216),(1322,6174761045),(1323,2576128491667288936085706539925510),(1324,14647012065089696374790),(1325,999917878962176150),(1326,554626153516774707917492453380),(1327,140754602934462),(1328,121504424173621),(1329,1153061708246114494),(1330,571992890495377446),(1331,97318457409695),(1332,69827377856604),(1333,129205368406189),(1334,129205368447149),(1335,1148553160682094782),(1336,247722721268752392),(1337,508966136889843753),(1338,104465954168967),(1339,8191327264457341984921),(1340,50583239729157),(1341,855784546460819582),(1342,9445881518899032973502),(1343,17114480803),(1344,7932955736791659724959),(1345,774687862700204076),(1346,17181941869),(1347,11073413173),(1348,1582191373794258791633498526580740),(1349,128657491853432),(1350,108308070047826),(1351,8670771450496058425507),(1352,68725987008597),(1353,129204428841123),(1354,172882219932000291958871435740503964106758),(1355,1153061159563149356),(1356,14757827656764711682078),(1357,32040187080481120138575906),(1358,4169401049959085973529),(1359,12752167066),(1360,1067472971340554304),(1361,130299711848496),(1362,1053962173263740972),(1363,609137229680181815514833797252),(1364,2292174757820739162940200003551238),(1365,277332120402480537225142599686),(1366,99516675235960),(1367,1053962173263904832),(1368,1053962173263806516),(1369,6174711827),(1370,382836206641291283),(1371,1582191373794443268086383283216388),(1372,328789163828871193),(1373,53329065615377),(1374,2576128492272046993798200480104454),(1375,139104127500408),(1376,140204712886465),(1377,23576710133412747406344198),(1378,172882219932017626141809767078320173989894),(1379,2576128492272047016320048250077190),(1380,9445746397716004733009),(1381,131399223705648),(1382,123314344747336099095494722),(1383,436884902143983641),(1384,4169401045560502591513),(1385,1053962173263822902),(1386,1008892082800304153),(1387,1139541012483833908),(1388,119688341966159519812812806),(1389,688333048816540436867087261714),(1390,2693463351933144473625),(1391,204807),(1392,9298023804337721360437),(1393,77378373727311667429376134),(1394,32988905971753),(1395,1153061708849078335),(1396,6309272894956993093644),(1397,16980467932),(1398,117656267980919),(1399,101167217918125),(1400,869295345544609965),(1401,106115154485421),(1402,16510238867),(1403,508942496047636512),(1404,1144053408606978221),(1405,77682560577619534917451926),(1406,6510305365),(1407,14831771733),(1408,38387564173825979718180896),(1409,14831755346),(1410,954862087989035154),(1411,4169401045560368406553),(1412,4169401045560368373785),(1413,128657491853352),(1414,119311239938145),(1415,172883715414947215111058485853499808677894),(1416,69827176611919),(1417,88858040206233278605443080),(1418,237708063957665923211175526406),(1419,572024230804463647),(1420,1724197956718882512015388124954628),(1421,141304291393633),(1422,141300130111585),(1423,6376087637),(1424,52231164649497),(1425,292768063391211537),(1426,6641120634599568121888),(1427,16980345005),(1428,76776124165536583596351541),(1429,77078356160940923570987165),(1430,1157564205408174192),(1431,1053965472738410592),(1432,696387),(1433,727925065295653521294035722245),(1434,12913153249393488076830),(1435,7099157834924654497211796542701598),(1436,1008905833407053868),(1437,1157564205408059488),(1438,2515281263158786803707249154441282),(1439,5704925261),(1440,508960090515742797),(1441,1157564200911495232),(1442,802219301670051118574847000580),(1443,310774765319299077),(1444,1139531659587993648),(1445,76473192175779618567659616),(1446,59929558425677),(1447,6510207008),(1448,2515182218283056617553881714442244),(1449,9076599814069012185220),(1450,53331616079897),(1451,508942496181854240),(1452,139104126631980),(1453,22542136057861),(1454,1837510434241421316),(1455,5704917069),(1456,7583948848),(1457,1157565308946219104),(1458,1157564200911765600),(1459,139104127500400),(1460,35736879570961),(1461,1837537924649664558),(1462,2147688455),(1463,436900847009046560),(1464,328785315336847385),(1465,4686022498752112500783),(1466,7083837981071650357273),(1467,99516675235864),(1468,26391030841349),(1469,4575269964623404245074),(1470,139101375668388),(1471,743134073912107033),(1472,172876403707595627457809703618777637322758),(1473,34636764012569),(1474,106115154485412),(1475,2150158270771006118239079124484100),(1476,118479416146543790589607942),(1477,864785694038827049),(1478,819754096349077556),(1479,1153027620230922289),(1480,216195324518277137),(1481,128657491853424),(1482,1139541013557887088),(1483,1139541012483776624),(1484,8117553765421515694142),(1485,1135035763589218428),(1486,9408947469215358951590),(1487,90712930852872),(1488,26391030816776),(1489,663553996715348162935060037636),(1490,4989943235028162873250335076589576),(1491,980472087565787576298069237766),(1492,163423802844805316831514509316),(1493,1134975278569955337),(1494,19607695129203419520865495694713159684),(1495,247724370804678691),(1496,8052280037359399938320097612021766),(1497,17614096571489056502119677199265087492),(1498,135254628819122),(1499,815242252062326824),(1500,139103993102500),(1501,425883413369146834369548369936),(1502,2150158272886700134573121592303632),(1503,382833457862197267),(1504,129753378685013),(1505,738659065681059901),(1506,7584186447),(1507,97926385972542278228770841),(1508,97925795618181276546441241),(1509,6174711875),(1510,6510313551),(1511,12148056108),(1512,101167217917996),(1513,106115154485292),(1514,508966134742261777),(1515,508966134272499729),(1516,831924723608161131886698168329),(1517,563017031214661709),(1518,563017031214604365),(1519,123157450342496),(1520,4361195967071038955705380956799110),(1521,4686022498755535527998),(1522,508936997617082376),(1523,9408947492305572814943),(1524,328801260268757017),(1525,436879402505281544),(1526,292766964349345809),(1527,292766963879583761),(1528,554629177676250378731163729936),(1529,33853834064318994309169168),(1530,628911625031406149845175746576),(1531,4686022498755132506159),(1532,50583642480708),(1533,122105640140007374858846224),(1534,18445188599786478742658567536663199750),(1535,869290396399935622),(1536,571992890830872617),(1537,4501537032622934777875),(1538,572025879401341013),(1539,4686022498751642591257),(1540,19042611016973841802141704),(1541,572025878663045180),(1542,47152018080079915230937104),(1543,99516675235919),(1544,5152341173534668555019712390946966),(1545,609123930094064865852847890468),(1546,40134926131225),(1547,4169459609948582846505),(1548,116561924366477),(1549,61026049794084),(1550,99516675235924),(1551,631420150498008126055739801686),(1552,53332488216599),(1553,1004372544281559102),(1554,5704810515),(1555,563017030140862524),(1556,135254628540563),(1557,4501537039771236974642),(1558,4612194978517299175441),(1559,99517815881848),(1560,819754648856576054),(1561,6678496064539347533868),(1562,58337681387912967446831238),(1563,68725584339004),(1564,17614238565688349308204211445759606790),(1565,572024230268117079),(1566,14499438109751106387972),(1567,887309743919513732),(1568,129203757678755),(1569,262469585527588075253608267780),(1570,572022031244574771),(1571,571992890495377430),(1572,128654404575399),(1573,9298014792197107384444),(1574,46734747410437),(1575,14757782585029880373266),(1576,436884902144081951),(1577,436884902009823263),(1578,360328106927792153),(1579,1058441031262027910),(1580,4169292959168036372505),(1581,4169292948172920094745),(1582,572017632325853267),(1583,140754468692181),(1584,508967237542551600),(1585,11990680904179520684036),(1586,205521622862499596563317391364),(1587,423386197889835033),(1588,572022031244836955),(1589,2576170576490284032236265043787782),(1590,990910679707459780),(1591,572019279445483552),(1592,531476438915391558),(1593,193141617416327572405648146436),(1594,981879837932413068),(1595,238717171549937672),(1596,21103786585557416757035583448711299078),(1597,1416257952161194309489453994390389930370252806),(1598,4169459609950059102241),(1599,74356907868128918665347224),(1600,508960090515644448),(1601,9076653868811560444054),(1602,104465886896278),(1603,562985691710357549),(1604,14646958015296628400136),(1605,455616644917907340268063236121),(1606,2576145827663652890332513010057222),(1607,68727060914236),(1608,21103644591356310488466182758950109190),(1609,12961311729173830436795617726582358022),(1610,20936923122511850815386239543933992966),(1611,14647012065089696088068),(1612,1582191375305858819537499725021188),(1613,4990002658265853808806547877462162),(1614,436884902009708561),(1615,144295842289536806560234485344763241545734),(1616,35665710034617308832768041),(1617,980486294547367123758996799548),(1618,68725987041340),(1619,531472589483565078),(1620,1582191373794627758048966672064521),(1621,563003286044188704),(1622,4612122919273994133529),(1623,35665341045682192544636950),(1624,1582191373794258791636246970105860),(1625,391847256133115929),(1626,68726657876013),(1627,53332622319625),(1628,1459212463857246217),(1629,130306759041187),(1630,554007631661555734),(1631,896281203341713493),(1632,2555776747748813120732280580546566),(1633,140754602696879),(1634,68726724984883),(1635,968391031162069145),(1636,508960090515800137),(1637,16979435613),(1638,32989040255012),(1639,819684822552518693),(1640,819749693805731877),(1641,12961311746505595449718763288266932230),(1642,140202431144114),(1643,140204712665261),(1644,135801364340898),(1645,4686022500403527557175),(1646,4612194960923569856553),(1647,1139539363417530488),(1648,7969822190145161576581),(1649,65288783381669163635441796),(1650,1107986675685154966),(1651,9445881518899301408958),(1652,436889300391763993),(1653,4686022498754461417503),(1654,7951019038277249810684646955024390),(1655,1067448780742549666),(1656,563003285440045109),(1657,866596112242180292797012377630),(1658,7822284272946888998961),(1659,17181941853),(1660,982944340424173133789904551940),(1661,1107986675685277831),(1662,9076779986645838872722),(1663,1153061708850118839),(1664,572025880072536158),(1665,9298023803244316696600),(1666,14228750533),(1667,436889300592893960),(1668,436899746289295377),(1669,959375033398165650),(1670,9076798002144061472947),(1671,9076761960700578291864),(1672,17181941995),(1673,959365687549337652),(1674,76473192162267170082390080),(1675,1107989974287311014),(1676,1107991623554752678),(1677,117108861280376),(1678,9335106465118087782454),(1679,508967238280421393),(1680,1144042962843959422),(1681,2555821323262962247516906628186118),(1682,508960089106333764),(1683,129204563058842),(1684,1139541012483276844),(1685,999920078253867165),(1686,77380661308244735919653017),(1687,119988322805682997972582406),(1688,328785314934104086),(1689,1744480360882367976155257424183302),(1690,130307900031154),(1691,120409275383965),(1692,792729753295814796),(1693,436871705521209361),(1694,572024230804963375),(1695,990912325283455116),(1696,15771918490),(1697,6789221573774105788470),(1698,14160724053),(1699,140754468741277),(1700,106114617524378),(1701,140200686010538),(1702,828762399142289462),(1703,163424407381511107640194809860),(1704,1139531666635014198),(1705,38387748713332559537995867),(1706,172882219992894570350111999319061985173510),(1707,17181941965),(1708,1153038061161578540),(1709,572025878663061566),(1710,123151745294385),(1711,98960409002033),(1712,1134975280180764713),(1713,1148553160882380863),(1714,572025879401078837),(1715,12961311753935351563887798119930314756),(1716,12027714032506381869073),(1717,855784546461048985),(1718,139099831459925),(1719,1736771),(1720,140745810444332),(1721,8265096207107317694529),(1722,4685864843627626668057),(1723,8633945519092231610522),(1724,76473192162263870943240276),(1725,1144053408405110880),(1726,531454995149824019),(1727,1139532215987470420),(1728,4169292952571235082265),(1729,1108004270019068039),(1731,76776124165536583596286002),(1732,1157531219925573796),(1733,5172640920948257232381876887855157),(1734,135255903748135),(1735,1012664271464551554390421651462),(1736,328789163828871173),(1737,9372081002112122003506),(1738,9335043355343971549228),(1739,15839297573),(1740,135254360367287),(1741,1153060608667295901),(1742,139102516519069),(1743,9298113881829370470453),(1744,77078355877128376414519336),(1745,9408978994412817670278),(1746,100067236470951),(1747,882795695240511532),(1748,8634058123374821933128),(1749,17614096554156082120614530692296097798),(1750,950324398870159382),(1751,77078356048345978439647276),(1752,9298023757610088022080),(1753,563015380873420860),(1754,68723839246386),(1755,831929559901816493596364832784),(1756,1148557007496159389),(1757,1153061708111552695),(1758,1148553160681898150),(1759,70730204146705235658973346),(1760,1053962173935091798),(1761,9408979023553500029150),(1762,4766589109642071602924424840478726),(1763,9445881518898898723006),(1764,77380624540805690953277493),(1765,7084279393766033358912),(1766,14295441528),(1767,65424968818724),(1768,631423777164660354678694477872),(1769,9408947493956786774206),(1771,141304157175905),(1772,6420192104062886551686),(1773,508942496047751215),(1774,70730204146695338711875608),(1775,130306759041144),(1776,139103926198392),(1777,9076766464300205662361),(1778,869290396399902854),(1779,1108003718786637977),(1781,129755526832261),(1782,129756667682949),(1783,1076464776895717526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373421,get4 s2373421 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373421 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23840338cc31bc9 0x1ecc3c5864d1012 0x2c9a033c32d01ae 0x361a05fc8171af6) (w 0x17bc33c86750aae 0x64e033860910ca 0x179a131c905152d 0x182444e8455150a)) (q (w 0x17bc6c980670562 0x64c033860910ca 0x17bc5948262865b 0xcb46c980670c12) (w 0x182443285ef0326 0x19c30487f900ce 0x64e033860911ba 0x181c0c983231289))) (q (q (w 0x182c46789bd0246 0x19c30480d70f6e 0x30c38184368327 0x4c2de83cd1342) (w 0x1e645368335029e 0x1dec0f181eb00de 0x85c10a82250146 0xc545408125040e)) (q (w 0xdec16e858f14f6 0x182430382b10f2a 0x1e7430587ad0326 0x1ec403380d70c1a) (w 0xb9c195879f01ae 0x3674406406f81ae 0xcfc19e88cd0f9e 0x7ac28f8d94824b)))) (q (q (q (w 0x182c4638dcf0f9e 0x3182131c0670562 0x19ec4498cdd15ce 0x231c1588263119a) (w 0x19c3058193024a 0x182c45d88c90c0e 0xb7421c412580ce 0x11d419f833d0c0a)) (q (w 0x331c094860484c7 0x2842196c47501de 0x19c306860704c6 0x36bc22342638326) (w 0x98c508833d1b3e 0x19c0c9860d024a 0x20d41968858824b 0x182c303812510b6))) (q (q (w 0x49603780670c1a 0x29b451685211b81 0x2034593837b05ba 0xcfc19e88cd0f9e) (w 0x305c449426390b6 0x68c18d898b0502 0x18343048af70336 0x19c30588a30efa)) (q (w 0x98c033860b1192 0x182c515885b118e 0x3652131c0670326 0xcf42f682b11606) (w 0x1f4c59588108753 0x362c1d484dd0c8a 0xcf419f81930c0e 0xdec0738c4a8753))))) (q (q (q (q (w 0xea421cc8b51172 0x1bc0928193067e 0x282468e43a99422 0x1efc3fe85bb164e) (w 0x2a322f4c33d15c2 0x16ec593857d09da 0x17bc17581e319a2 0x1936033860d0bda)) (q (w 0x17a43268db31095 0x64c30683a9108a 0x179a1d4c12500ce 0x17a62d085bb1716) (w 0x11542f48b030c89 0x17b46d8885f0bda 0x4941d4885d10a6 0xea62908012824b))) (q (q (w 0x370221cc33f0871 0xdec6cd8ce70b7e 0x1f3c40685190072 0x19ac30586071456) (w 0x34740da85708073 0x174c39b87630f7e 0x17b62a286610ba2 0x1834303833d0072)) (q (w 0x19360c9866b00ce 0x373c0f589231019 0x64c33580670c16 0x193603781250c9a) (w 0x34b428a8013154d 0x12f423d804b036a 0x6d62a2866b124a 0x181c33585ed0c99)))) (q (q (q (w 0x1bc0c980670c1a 0x10e457045ed824a 0x180c1bd85848873 0x48c2c2c925097a) (w 0x10e4508464d8a8a 0x18340c9806f0bda 0x17440da443980ce 0x20d20dac5451b86)) (q (w 0x49421c885b0c9a 0x1834305860700de 0x2332037c0670326 0x182c19f833d0072) (w 0x216c13182ed00ce 0x19c0c9860b0bde 0x98e2768b268073 0x305c647819b17f9))) (q (q (w 0x10e657b831b043e 0x1e7439b894305d9 0x1bc01c81250996 0x64c30680d70bde) (w 0x29d40c2403980ce 0x28ac3d683710646 0x19b4033860b01ae 0x3772037c1930072)) (q (w 0x355c092c013003a 0x1e741b88dbb1b8e 0x19c30680d70c0e 0x1bc0c980390cda) (w 0xc8c53a8da280df 0x34743df418586e2 0x61432086430b66 0x19b4033860d00de)))))) (q (q (q (q (q (w 0x1e92037c1930072 0x48c6f7418598c2 0x30407a87aa8bdb 0x52c3bd8bff139a) (w 0x99c4b3857714f6 0x1e543cc82dd132e 0x28441b883830686 0x18343ce806f0f6a)) (q (w 0x19c30481930072 0x6ec4ef464d81ae 0x23341a187cf101a 0x19843038de28cc3) (w 0x1bc1b8832314ea 0x64c033864d0c16 0x8a2330ca110072 0x39c3b44737935a))) (q (q (w 0xdac13389671013 0x18341a187bf0ffa 0x284403380390326 0x183432686611096) (w 0x49201cc06f00ce 0x35c3cb406f8a36 0x182c3f7464d8072 0x3682330c03900ce)) (q (w 0x1f8401c81930bde 0x3bc1dc45ef8072 0x17b43f74925998e 0x19b41b8892f0646) (w 0x19c305864d0bde 0x18343ef81930072 0x1fb22f6c03900ce 0xcfc303832d1b66)))) (q (q (q (w 0xcb601c80d70f2e 0x1fc41968de70fc1 0x35c30387970fee 0x1f7c33085ed0072) (w 0xcb601c80670c1a 0x48c2a284cb0b09 0x35c30387970fde 0xe40c980670c16)) (q (w 0x183401c87df065a 0x2bb4470403980ce 0x35e00c818c80cf 0x1d120c6c9590c81) (w 0xa8c40b81f703fa 0xe320c9c1e30456 0xc72196c33d0546 0x161630e821706ee))) (q (q (w 0x17b62c2895f0145 0x17be27b833f141d 0x34aa247c48f0c09 0x39c3a9464d88ee) (w 0x39c3a4466181b6 0x39c3d149a181b6 0x1c0432949ad81b6 0x3b43b649bd9a7a)) (q (w 0x66c2b04a1181ba 0x2a0633c86409457 0x19e40c64a8d8b66 0xcfc3fb418d9492) (w 0xd043fd4a978fba 0x2d4a553c9411062 0xb741cb8cfb042a 0x18746724ae78c3a))))) (q (q (q (q (w 0x36c0738ae695db 0x120c26781230286 0x190422a85e89657 0x199e33388be8bd3) (w 0x2bb45fec0eb0cc1 0x48c1e284ce9897 0x2b92625c1431896 0x2cac6254cc7867a)) (q (w 0x33960758d9e9897 0x26f2696c2670cc1 0x202c65a89c10ab2 0x13c427c84391a5a) (w 0x22444618621141e 0x3ac44f88710ef2 0x3ac4624ce599ca 0x1fb2672cce51a5b))) (q (q (w 0x312c5958ce501d6 0x312c07588269897 0x68c4a64b2b9656 0x30041c68225059a) (w 0xa8c0f589051382 0x1f2457c87bb067a 0x190a4a6c7b90ea2 0x33962768c4b8cf2)) (q (w 0x1f62247c48f1895 0xa741c8494d929a 0x1ef26c2c68b15b2 0x253659582fb129a) (w 0x1c026c3cc0b0fad 0x13c427c858b0872 0x283c6b287cf1876 0x1f243eb84c90c42)))) (q (q (q (w 0x1f343e387c30ea2 0x1f646c387b91802 0x2cac4a687bd116a 0x10c50a877c8873) (w 0x10f4561494d807e 0x2cae2968c709587 0x32608a80c905d9 0x1cba628c35918a1)) (q (w 0x361e2b0841909de 0x69c35a87131669 0x5400687c49b17 0x18a459f867e9b27) (w 0x195c35a85f30c4e 0x23d26c5cd8b034e 0x7bc0f38b3f0196 0x17cc313862905de))) (q (q (w 0x5b40b78b1712d2 0x4b41c38d8b02e6 0x2943c08879114e 0x203c1338d930bda) (w 0x5b63e882dd067a 0x17b616e8143062d 0x17b41a78d5d0721 0x133c24f812302da)) (q (w 0x20ac24187f10c3a 0x25a4176416d91ae 0x1b326c5c35902e6 0x1bee10783d70df6) (w 0x2d45d0822907d2 0x362c51f82af00b6 0xd3c2f64d8b9802 0x48c44a8d8b071e))))))) (q (q (q (q (q (q (w 0x229c17d812d093e 0x133c41587f10f02 0x235c0b684830c3a 0x235416e848e82db) (w 0xfaa247c61d067e 0x16c05a822b135e 0x2c5c2d08a3f055e 0xf1446a86211aca)) (q (w 0x300444a8781114e 0x35741c945ed91ae 0x17b63f8812d0bda 0x1f424d7c2cf05d9) (w 0x5b445e848f0bda 0x217a0b6c4391056 0xa5c21ccc1b18c2 0x123e316834903d6))) (q (q (w 0x9f42368d2f0449 0x163432a85fd04ee 0xefc44389f10b96 0x156c1f483e300aa) (w 0x18844c38d3d0a56 0x1a941eb848f10c6 0x1aec35f86f70db6 0x127c0d286b90d6e)) (q (w 0x17b6427876510aa 0x218c33c85e910bd 0x17b429881711406 0x214c4328483099e) (w 0x1bec11445e990ba 0x2cc02d89eb1742 0x214c24f85e90106 0x120c42e82fb099e)))) (q (q (q (w 0x52406545e9825a 0x32e1748d2f15fa 0x32c21c829f10bd 0x119c35686b10232) (w 0x123c30286dd0db2 0x1d9424184cf093e 0x32e42e8853109e 0x218c27b89bf10bd)) (q (w 0x17a417d812d0196 0x187416e885d10a6 0x46607383ba8197 0x12c40c68049042a) (w 0x187416e860508fa 0x15942c58ac6831b 0x13dc4c38a030caa 0xd7c0c688630c42))) (q (q (w 0xbec06586a50dd2 0x215424184cf0bd2 0x206c432884f0eca 0x5b442e87e110a6) (w 0x13dc0c688628197 0x120c26785310ac2 0xd7e0b6885d10ca 0x13b427b8c4b10c5)) (q (w 0x32c22b85650873 0x17a442e885306be 0x32e0b6881b0fc2 0x2cc02d8d8d0451) (w 0x14041fc85cc86bf 0x2162247c71d0e86 0x32e0b680cb01d6 0x1f02258caf90ffd))))) (q (q (q (q (w 0x133a065c16d0196 0x302c4318483031a 0x5b442e80cb10ca 0x17a62fa82ec831b) (w 0x31846d345ed9a7a 0x78c0f583bd1a02 0xd7c11583eb0b86 0xd7e059805b08ae)) (q (w 0x2c5a2f6c5ed1481 0xd7c2f6816f197a 0xd7e296876510aa 0x219431083c510c5) (w 0x1ac62fd82ec8bdb 0x34f431086290a01 0x1aac35787170d4a 0x17b44a440c98192))) (q (q (w 0x1ac425580c902f2 0x158420c856308ae 0x216c429852d06be 0x63442c84c907b2) (w 0x215430e82fb025a 0x21943f0881b0eca 0x1f04065816d10ba 0x39c3a540c982da)) (q (w 0x3740768b528197 0xc8416a8cfb02db 0xc8430e8aed031b 0x326064813d06bf) (w 0x17b63de832d0f75 0x202a357c6ad15b1 0xac463c46b1998e 0x20a4196880c8dd3)))) (q (q (q (w 0x1ac635888268df7 0xccc12080971895 0x106414e87008e3b 0x10c2574c798722) (w 0x14846904cbd807e 0x35760568a3e99f7 0x270460083590456 0xcf4151832d03d6)) (q (w 0xea628683a89b17 0x327e65a8c9f1381 0xecc43a852d0951 0x32dc1154d8d8762) (w 0x36561c385609b27 0x2d45204d9d9406 0x15842af8b171b43 0x8ec2cf4da39a7a))) (q (q (w 0x302c27b8d9c9b4f 0x36be2ac838e9b3b 0x1d2a6d8c0e90fb1 0x36ce4d680e70bde) (w 0x1f5a0d6c1ad1bb1 0x23326ddc7bd0bde 0x1f126e7c8290bde 0x36726eac0e701b6)) (q (w 0xcf44e04d9d8a5a 0xa8c0f582229bb3 0x180c09489b88447 0x26e62958b6e8253) (w 0x17cc5b7cce50911 0x20545538ae49bbb 0x1bee1a786fa9bc7 0x37a64188aa71815)))))) (q (q (q (q (q (w 0xcf432b8daf13a5 0x37be3ed8ddd069e 0x1f5a6f8c3fd0f99 0x2dc2b14df39406) (w 0x2e5e5cb86449beb 0x2e5a6fbc4750c09 0xce41a788a90dd2 0x2be43dd4b97866a)) (q (w 0x366630e8d989bf3 0x37ee2968ce50ac1 0x2dba64fcc9f1015 0x195c29384bf08ce) (w 0xee438e834f1bba 0x39c06d895f13ee 0xb74091861f0192 0x37fe19e8df89bfb))) (q (q (w 0xbb46288c9305e1 0x1f246ff8c01193a 0x2cc46fe87bd0ea2 0x198413386b09927) (w 0x324e64987cd0d63 0x3bc23a81290c09 0x4a6064861f1926 0x268413386fb1ad5)) (q (w 0x11a45b746fb85ba 0x1ac635886fb1343 0x1ac43e689a10f9d 0x55c5cb46b18252) (w 0x18142f6832d08ee 0x1d1c6b5834f06f2 0x3bc07582dd0f92 0x32f46c6861d01be)))) (q (q (q (w 0x1ef407587cf0a5a 0x4a609486b101d6 0x17bc6d982671bc5 0x13c464f437981b6) (w 0x99c6008c51083e 0x19846cf8977141e 0x1de4438889f1186 0x99c6f4437986f2)) (q (w 0x36c1bc88270e96 0x36ec3e6437981ce 0x36bc6f9437986f2 0xcfc5078d6b069e) (w 0x37c3eb87bd0e8e 0xb741bc80eb01de 0x14b46d641298252 0x40c09187cf0c0a))) (q (q (w 0xc8416a861d15ce 0x304457683b88cc3 0x1982358c61d0246 0x4a406e80e901da) (w 0x99c6f78d6a8253 0x39c06d82dd0e7e 0x198609487dd0f72 0x1bee3f680eb0f71)) (q (w 0x1bea330c1290cc2 0x1f7433087f70bde 0x3a43dc46618252 0x4a609486610df7) (w 0xce4240c4e90901 0x440ed86b10c0a 0x18740c682f90032 0x27520c6c32105aa))))) (q (q (q (q (w 0x7ac625866189da 0x36c1dc82670ffe 0x187409189f701ce 0xb744af881b0fc2) (w 0xd3c6ee89488d63 0x39c06d875b1ad6 0x4a406486b110b6 0x1ac609487c105ba)) (q (w 0x48c25f847d0231 0x149c296826710b6 0x13dc6d188b51172 0x1ac443186211816) (w 0x1d9442a80c9025a 0x4a440d861d0ece 0x12fe65b82288233 0x466094811910b1))) (q (q (w 0x1f02358c1790955 0x466094811901d6 0x2bb406e80ed0771 0xc8430e81231822) (w 0x12ac081835e9343 0x34521afc4690a5a 0x3c442c4ae78a12 0x4644d0885b06be)) (q (w 0x362a08cc0c90252 0x21743f88781114e 0xd7e1338dd48253 0x1f4409489a1901e) (w 0x46608c882b025a 0x632094c0eb0fa1 0x326064811901e2 0x466293834f0cad)))) (q (q (q (w 0x16cc56b833d1549 0x190c6ab86410a1a 0x2dbe00983d0831b 0x2e5e0238049072d) (w 0x190c3208d3519bd 0x324e073875a9823 0x1d1264fcdcf1175 0x331c40b80e704ce)) (q (w 0x1f6406d88650ff2 0x36c44194cdf8192 0x3260648cdf1a2b 0x337e1338cc7102d) (w 0x2eda6b5c2030ed1 0x302c4254bb78406 0x11045554da39082 0x25a432c86271332))) (q (q (w 0x30f41834aab99b6 0x36c60598df49b5b 0x28fa6d9c2d70c09 0x2a345974a3f816a) (w 0x36ee62585210a1a 0x121a6e7c2a3190d 0x2be43fe4ddd8826 0x20642f7832d1096)) (q (w 0x63657c818c9bc7 0xe326f4cca10cf2 0x37a433c8d5f031a 0x37a60648de3031b) (w 0x37be3108bdd1919 0x32826f4cde906f1 0x6346cf4df3867e 0x37a442088271942)))))))) (q (q (q (q (q (q (q (w 0x7ac4984de98192 0x2902258c4b11beb 0x29242b283d313d6 0x30842c585c3158e) (w 0x13dc4c38a030caa 0x214c25888630c42 0x1d944278855099e 0x82c103886f10b2)) (q (w 0x37a441a881b127e 0x336a6f4c0c9025a 0x3a46f44dfd8c42 0x312c5468d1c9bd3) (w 0xd5442085ef1096 0x2062700c0c91bff 0x37a41aa8e0101d2 0x2a345574de98192))) (q (q (w 0x380662585210a1a 0x372e13380e71b95 0x218c6058e039172 0x157a702c8591c02) (w 0x206a6d0c5611b42 0x37a47028e0781d2 0x14345468b0a9bd3 0x1cfa702cc4b0a42)) (q (w 0x3812704c0e701b6 0x3a43ee4e0b9bd2 0x1fb470587f70bde 0x203a6f4cde90fc2) (w 0xd541968e0b95f2 0x20ac42e80c9108a 0x38366f487f101d2 0x23546f980e91055)))) (q (q (q (w 0x21143f883551c1a 0x37a66f4885d0192 0x82c55581a318f1 0x31e60fd8d6a9557) (w 0x37a26b5c52d1bf9 0x3243df4de981d6 0xd5457c85ec9bfb 0x355a6fecdfd0bdb)) (q (w 0x36cc23d85250cf2 0x37f4706c61b1896 0xfc02083049bfb 0x37a46fe84ce9c1f) (w 0x34246f787d29bfb 0x195429585310f8e 0x384631084f71406 0x1f0c3e687d706aa))) (q (q (w 0x3246fe87bf0ea2 0x66c6c74dfd9bd2 0x37a46fe87b89b1f 0x12242368d2e9bfb) (w 0x1f0270ac9d51c27 0x1f426fecde91bfa 0x5b26fecdfd1bd2 0x2aac183416d85ae)) (q (w 0x25a432c86270c52 0x14b437488e91292 0x1f0c3e783550dd3 0x1f543dc87510f92) (w 0x13246f480c90f7e 0x13266f487c11bfa 0x2d2a540c5b71501 0x13243e84aab8a12))))) (q (q (q (q (w 0x378c42044c99bd2 0x34325a5c0c90fbe 0x3a45a54d0d8c02 0x3246ff88189697) (w 0x3243df8b4b01d2 0x2d2c1aa818c9697 0xde61bc818d9c0a 0x1fb43ee85ef0fed)) (q (w 0xc1a0c6c18d06f2 0x2de4030437984fe 0x80c3b640618452 0x363c4f84de383f6) (w 0x157c2b084870826 0xc1c625827f09da 0x19642f986270c52 0x37a61aa865712d2))) (q (q (w 0x37a20c6c0e90319 0xd5470786590882 0x1ee470685ec9bd3 0x37a22f6c18d1696) (w 0x2d2c2f687cf0a5a 0x17b60c687cd0f86 0x1f342f68e110fad 0xd540c687510f86)) (q (w 0xef45be418d9696 0x1b5c15c45ed891a 0x1b5e05b808f18f6 0x36825a5cc45060d) (w 0x82c62584ed1842 0x25a443183070612 0x31ee3b288551406 0x47623e811d14b5)))) (q (q (q (w 0x32441a84b11c0d 0x22e41338c928963 0x324e70388631816 0x14b442d811d0962) (w 0x20d40968c7b0a4e 0x12c63e088590192 0x216c08e8e011925 0x10e46d085270a5a)) (q (w 0x21643b28855025a 0x12c41ad835d0f82 0x32441a84c90fc2 0x71c009411d831a) (w 0x148403b8201031b 0x6a258cb270a1a 0x1326172814d1a4e 0x1d1a63dc3551be5))) (q (q (w 0x76c3b44c9383ee 0x6260c481569b43 0x1814199833908f6 0xb5c0b682f903b6) (w 0x11a423681169bd3 0x323463586549be7 0x37a400c816c9bfb 0xd541968df89bd3)) (q (w 0x47406480eb0f7e 0x37e608e80eb0f72 0x32826ffc0eb0f7d 0x37fc1aa80eb116a) (w 0x283c6d78cda9943 0x23e266dc62106aa 0x37e465087df152e 0x328606482e7023a)))))) (q (q (q (q (q (w 0x36be30d82d71bed 0x47465080eb0f7a 0x37fe07888189bf3 0x37fa6b0cd610719) (w 0x3806650811d0192 0x207441186e91051 0x47407883550eba 0x3247008df91942)) (q (w 0x1d0c229868e8dd3 0x114e55485cd0e02 0x47437483c50fa9 0x1ba41e287b88dd3) (w 0x35ac41443c5823a 0x1ba66ff80f11062 0x237c46583551ab5 0x37e41e286e91092))) (q (q (w 0xf1608e80c91942 0x2a92374c2e30c09 0x62419c474395d6 0x16fc3e541898666) (w 0x624454823b0c8a 0x3286301847708f2 0x253e4428621129d 0x99c23c80f50775)) (q (w 0x476075811c9ad7 0x1f026fcc61b0dd1 0x21ba08ec11d078a 0x14b466443c59416) (w 0x4746dd87d09417 0x20ac07487d09b77 0x1fc446a8c7b1bff 0x217406488451b76)))) (q (q (q (w 0xcf4482411d823a 0x36ee2d588d098f7 0x3806220843f0cb1 0x68c1c880b70ac9) (w 0x159413c86d69c0b 0x14c451546d78722 0x381e0e7820c9457 0x302a706c05f07d5)) (q (w 0x3743e24e118682 0x68c15483929c2f 0x38660f4872d138e 0x1f6270dc05b1961) (w 0x355c2d98d210a1a 0x19e470ec6430c82 0x22c44e94e1f823a 0x231468a88e309ee))) (q (q (w 0x345608e88d71c3e 0x213470f88b111f1 0x20ca064c11d0192 0x47468a80c901e2) (w 0x122451582c68193 0x27540f781e7136a 0xb1a08ec7991016 0x26d424481ef03ce)) (q (w 0x13243bd875313aa 0x12c462585210a1a 0xe146094d1584ce 0x365432b4c13869e) (w 0x1d326cac6290a56 0x47270fc03f136a 0x202a08ec33d1a2a 0x1a2c57c8d6f1c2a))))) (q (q (q (q (w 0xd545328e050416 0x2f3419e8e1f023a 0x34bc6c2411d9456 0x339408e4a6593aa) (w 0x2acc532411d8192 0x15c67281a11456 0x1f343e481a1026e 0x35bc70f811d0f2a)) (q (w 0xcf43ed411d8192 0xbc4834a6595f2 0xccc42887530b7e 0x24841338a6d12ce) (w 0x2be616e895f0aee 0x2b6a08ec11d14c9 0xf841ee85631656 0x280435586ed078e))) (q (q (w 0xb3c24580270e5a 0x274a532c5fb059a 0x334c1784adb823a 0xcd40a78af91016) (w 0x2dc225884105ba 0xd3c1aa8357052a 0x68447f83930aca 0x4746288adb0f56)) (q (w 0x3246b78e1f179a 0x2b6c4e987cc95b7 0xd54532411d823a 0x4dc47f82ed136a) (w 0x339408e4adb8342 0x2be619e8e0a823b 0x2dea628c4d90cad 0x274a5bdc5f30c4e)))) (q (q (q (w 0x47445e8af919ca 0x1b5e36b8654823b 0x275417784f514c9 0x68409b89b51262) (w 0x21cc1108a9694cb 0x2be60d0813705ce 0x15c02e81e71631 0xd5c54b8cd3804a)) (q (w 0x29941738af906b2 0xcfc442878d1166 0xcfc46a81a1026e 0x299608e80c91286) (w 0x274a2f7c5ef0f69 0x22143c68adb09ea 0x2b622f7c5ef19e2 0x162c0f9865517de))) (q (q (w 0x28044dd86c1196a 0x122c6b2802b110e 0xb3c27984fb05e2 0x188450685fb059a) (w 0x21e43c088d505da 0x29942f787af114e 0x24822f7c11d0192 0x9ac483823512be)) (q (w 0x168412481e31016 0xa5416e8d6505e2 0x336c1c987cd1b46 0x367c46088c30342) (w 0x4742f787ab117a 0x16fc322411d8192 0x492483c5210bdf 0x3232532c5210a1a))))))) (q (q (q (q (q (q (w 0x14c45804adb8a62 0x2be663783911bfa 0x114627a84510ac9 0x149215cc8ef0571) (w 0x143469f48ef945a 0x16dc11d826a9603 0x71c03b840a99b7 0x99c3c18b2f0992)) (q (w 0x190c6ab88ee9a2b 0xbb42798b8691df 0x10641e34b87941a 0x2408d852d124e) (w 0x13cc5f84d3f9632 0x382e65a8b869b47 0x195a70fccb70269 0x214a56dc65515b6))) (q (q (w 0x114c2b2819f1872 0x195429885c90b8a 0x215424485f30cae 0x388657e8765109e) (w 0x117c03186950e21 0x4dc0588b5f07c2 0x191234ac48d0aca 0x275442c4e238b72)) (q (w 0x10e442e4e25823a 0x10e608e88591c4a 0x1f840f589230ffd 0x10e608e84390cf2) (w 0x389629881711955 0x1a3c55e87111b6d 0x21740c188629b6f 0x2bf45598daa9c4f)))) (q (q (q (w 0x217c27b8e209c53 0x9dc5a24e2190c6 0x26ec015891b0de2 0x354c2468c2d1c4a) (w 0x261c2d185a91aaa 0x18843b2884f10aa 0x389c710886309ee 0x1e7c42e88590872)) (q (w 0x47442f811d0192 0x2b6c1df87a4823b 0x2bf4244848d0be6 0x10e63a687a11c0a) (w 0x355c2718d350249 0xb7454f86410c86 0x138e1a783550f3a 0x19e42718cf70871))) (q (q (w 0x47406487af0f36 0x138e2c587008873 0x11a43d6861f1b65 0x1ec256dc48908ce) (w 0x345a21cc0c90872 0x89440c82070c3e 0x357c1c8834f06aa 0x6842b0852d1052)) (q (w 0xd642d08ac4968b 0x19e41c88c6f0c8e 0x2d142768d5f105a 0xcac411881d0eba) (w 0x10e40d089b90192 0x101a323c11d1056 0xad457c44078a1a 0x46c0984af98722))))) (q (q (q (q (w 0x14b422d8ad90d5a 0x6842b085651566 0x1f725a2c35906aa 0x2fda323c11d0c8e) (w 0x1c2c397869f0c4e 0x27c25fbc45f0e1a 0x189c314834b0dc6 0x30b45b982b8985b)) (q (w 0x195413c845296e7 0xfc420984870be6 0x26e47008bcb17ee 0x6841c885651456) (w 0x37746164bf79c0a 0xd2a637cbcb0be6 0x9e468bc9c70db6 0x38041c78c6f0caa))) (q (q (w 0x15945158e050722 0x2e543204c6f8342 0x2fdc56384070b12 0x31bc15582991192) (w 0x15842b285270a5a 0x6841c8862d1796 0x19e40d08b6d19ee 0x1f4a33cc439023a)) (q (w 0x380427a87c315f2 0xaac3e94ac79372 0x2db41c88ac718de 0x10e40d0862d023a) (w 0x2c435746798cf2 0x14b409881370236 0x2acc5a785610aca 0x19e41ac83550342)))) (q (q (q (w 0x339421c81a116da 0x19e616b83328163 0x34fa011c02318e5 0x30f45d646af80a2) (w 0x384079873e958f 0x2fde3dc87db04ce 0x2dca639c0f3003d 0x9d415c4b739c02)) (q (w 0x35560708c7299ef 0x1f446eec26717bd 0x389660d87149c43 0x2c44078e210c8d) (w 0x18a459e86fe9c4f 0x195c59ec5f30c4e 0x2dec71286549c57 0xe440ce81971c56))) (q (q (w 0x229c31687f10546 0x2f7a712c78110f2 0xd3c3e882d50e3a 0x7ec5ef471d9c4a) (w 0xca4712c2d705f2 0x3243238e270e3a 0x32a2058c0b10872 0x8941158bad0416)) (q (w 0x191e2908e228873 0x2d5c32a88a510e5 0x304a38ec565082e 0xd5440c82dd0c3e) (w 0x20743ee832b0e3a 0x6844188d950c42 0x28ac36b471d8f36 0x2a4438e8c9e8daf)))))) (q (q (q (q (q (w 0x188427b8c0b130e 0x99c5bb471d9062 0x1e541a088738f32 0x327e3da8c0b1827) (w 0x195c2d4852b15f1 0x1f8c3f48621130e 0x6845b68ad10fee 0x31bc27a8c2c9c47)) (q (w 0x1592637c621110a 0x261c2c58abd082e 0xa7415781a116da 0x13dc32b8655159e) (w 0x1a9436f834b10fa 0x380463786570a62 0xabc47f81a116da 0xabe7118acf053a))) (q (q (w 0x13dc32b852b0dad 0x1fdc3f187e90c42 0x6845b682af18df 0x388e1a088fe855f) (w 0x388c3fb82a3159d 0x2c438e8c9f055e 0x1e52157c0c9023a 0x33a444d487390e6)) (q (w 0x389e2d18aa899d3 0x1c4408d8d3108bd 0xd5456c868f0d5a 0xc7222fc35706b2) (w 0x2e4422f47118c3a 0x26e42b284171c4e 0x2c445488ab31796 0xd646058987070a)))) (q (q (q (w 0x13dc31081a106ae 0x117e0d08b6d19d2 0x33a637886ad1a7d 0x4da22fc45f17ed) (w 0x22cc0d089b50d5e 0xd6456c86f10d5a 0x2e441aa88b306ae 0xa8c0d08b6d1572)) (q (w 0x38443fb46af9c22 0xabc64f845f0d5e 0x32408e80b10e3a 0x10fc5e586d6855f) (w 0x1e8a22fc6570a56 0x99c55646af81e6 0x1c7601f8d328daf 0x38401a81f70f45))) (q (q (w 0x120c1574b9185f2 0x2b3a157c6490706 0x1b5c3ea4d318442 0x32464f46d79026) (w 0x327e31686490706 0x26d45598b110e39 0x13dc3108d9d1576 0x2fdc1ac835706aa)) (q (w 0x34ce64f8c0b0682 0x4da556caad0fa9 0x2af2698c1a11a62 0x15942c5829d082e) (w 0x19545678e051796 0x18840d0865714d2 0x34c46374d3f89ee 0x6845b68d331c46))))) (q (q (q (q (w 0x31be31682af193e 0x1d741ab8e271ae5 0x34fc22f4c9f903a 0x28ac6ca8565193e) (w 0x18845078a690682 0x1e6c0d0875d09ee 0x324241811d18de 0x2b6a515c3830c92)) (q (w 0x3243da879d19ca 0x33a456c4adb8706 0xd544d889b51576 0x6845ad835906ae) (w 0x2db4637c1a1169e 0x28ac1aa8adb0342 0x2d1434a4c9f8c92 0x4dc0128ce50342))) (q (q (w 0xabc32483830fd2 0x327c3fb81a116da 0x1924515835515b6 0x1abe35787d68d2b) (w 0x25a56dc02b0919 0x1ed46258161143e 0x28ac3ca8b7705b2 0x287e1c186490192)) (q (w 0x2d1615786951a62 0x2dca22fc6ff08bd 0x30b457c86570a62 0x4dc4b8845f09ea) (w 0x117e0d089b90722 0x68447f82470721 0x2be4598845e95f3 0x2db40d0838f1c02)))) (q (q (q (w 0x1a5450f8b450342 0x120c08e82af1456 0x2f22157c6490706 0x1d74637445f8de2) (w 0x47415780c90f36 0x1a5632483830906 0x68434a8d5f0721 0x120c08e82af0f36)) (q (w 0x1f741c186490192 0x19241c18483023a 0x13ec6d142af855e 0x203c5078bef196a) (w 0x23541ac835712ae 0x20ac3e88ddd0d2b 0x2c406487af023a 0xabc32483830906))) (q (q (w 0x474710882a8163 0xe0c32482af0906 0x2da45598a5c943f 0x7b40f28c4b09da) (w 0x1ebc50f880f0d2a 0xabc1ac83570192 0x2c605886490706 0x4744158e21101d)) (q (w 0xe0c32482af0906 0x287e0b08d408d2b 0x1f445ef8c4b012e 0x20ac34a8dcf11aa) (w 0x19241578483023a 0x271a058c0b10706 0x67438a411d833a 0xabc05887f08d2b))))))))) (q (q (q (q (q (q (q (q (w 0x7f40fb873e8163 0x16ac3e941f78fb6 0x1cfc0ed833283fb 0x34c01a83ba9457) (w 0x7a57ccdb3131a 0x1cba5a2c1fb0406 0xd040c34b7389f6 0x31be2748338985b)) (q (w 0x327e2b7850519f9 0x33962c383d30959 0x7a065c0db0195 0x323c5c34ce9806a) (w 0x3844948ce8970f 0x30c2674c2d705f2 0x34ce3df8d3181c2 0x34fe28385170991))) (q (q (w 0x271602b805d1389 0x2fbc1768b8105e1 0x350601588869703 0x8a26cac05d0451) (w 0x27126cec03d0082 0x5a25afc03d16be 0x74c1064da38362 0x38461338d549c0b)) (q (w 0x1abe3eb80e10d5d 0x2e9a589cba11625 0x31bc3024ba7832e 0x1ff41338d3298df) (w 0x1a12711c7bf1a67 0x5a2713c1ed03ca 0x1940624e2d829a 0x300452c8ba680cb)))) (q (q (q (w 0x14143e54e2f871e 0x19043218d570b66 0x269e28a89a69c63 0x36a600d80131b51) (w 0x2a92718cd471c61 0x2e9c0ec4e338b72 0x47264cc8871932 0x16d4558411d832e)) (q (w 0x141c6954e358b7a 0x1d2c47b88fc9c6f 0x324c3dd48fd8ebe 0x3a406e82f901da) (w 0xb541a08c131927 0x38e419088729c73 0x38e636b882e90e7 0xd0471dce111021))) (q (q (w 0x179c2768ac89c7b 0xf46ae4ac994d2 0x1cbc00281f49abb 0x2e8410786c90d86) (w 0x13cc6ae82290456 0xac41c98a0f191e 0xd543108bdd185a 0x388a002c35906ae)) (q (w 0x99c06541f590e6 0x1e6c361c7fb0f7a 0xd5400281f510e7 0x2f0a002cc2d0aae) (w 0x2b2411581f583c6 0x149c0ca8b171aba 0x195c1c683910b92 0xac458880050caa))))) (q (q (q (q (w 0xe0c33a80b10aae 0x2fda002c6210c92 0x1471fc7dd185a 0x39066168e38800b) (w 0x390e5f784f31779 0x18845ee8a0f191e 0x37ba722c35906ae 0x2f245e5848708d6)) (q (w 0x179c2f286f10c66 0x15c02e89c51b0a 0x2f263108bdd0562 0x8a41158ba10d8d) (w 0xe1c5b68b5b1792 0xd541ab83591c8a 0x37ba363cc2d0562 0x36740ce8197163e))) (q (q (w 0x149c56486331796 0x195432b838d032a 0xac458886c716ae 0xe0c33a80b10aae) (w 0x38fc00286210c92 0x1ec407487d2800b 0x32442d38e3a8d8f 0x2b2643e88ab0f0a)) (q (w 0x13cc56484e30ca9 0x283c600897709f6 0x1b1c3e98e3d17de 0x143f9887d105a) (w 0x3a43eb40058c42 0x1441884e38f6a 0x1b2c5d58b129593 0x22cc3c68bef15b2)))) (q (q (q (w 0x2f261aa83570562 0xe1c648cbab1749 0x212c16b861d1792 0xac4418834f06aa) (w 0x155c38a8e2a9793 0xe440ce81970162 0x22144598bc90562 0x8aa6c2c7f70f1a)) (q (w 0x2dec32c4d9d849a 0x2f246c285c90caa 0x143fb88db1592 0x219a002c0b10aae) (w 0x1b2439783af07d6 0x8a40208a3f1626 0xe4c5078d5d09e6 0x25dc58885a30b52))) (q (q (w 0xcfc31080b10aae 0xac41ac835706aa 0x16a47218a0c9593 0x2b244bb8b110b46) (w 0xd641ab833f0c42 0x2dee1338e089593 0x13ec5c38c4d05e1 0x1fa41768a0d0bf6)) (q (w 0xcfc56487550fc6 0xe3c58b8a429593 0x283c5ee84f3071a 0x1f8c3f4833f0c42) (w 0x2b265648cdd0eaa 0x99c07380db003d 0x1e146c588111793 0x155c3d887d31156)))))) (q (q (q (q (q (w 0x1456487f30162 0x1fcc19f8b811b0b 0x2b2443e88ab0f0a 0x38bc6c24e09800a) (w 0x1e14455887d1c12 0x1419f8ac90fe6 0x205413389ac9593 0x155c3da8d8b1b0b)) (q (w 0x38263eb88b30f1a 0x4dc4438cd305dd 0x2da41c38ad916b6 0xd647048b811c57) (w 0x1e34459888506ae 0x99c4d687b49c13 0x2c4704831b1282 0x1c524a0c7f70fae))) (q (q (w 0x26b632a86570b92 0x25040cb819d167a 0x236c1588e090722 0x1fdc3c688851166) (w 0x2c42ab80051592 0x250630e8314800b 0x20045dd8a4317d9 0xe42564cc8f0eb2)) (q (w 0x14e2704c19d056a 0x3743d14e2f942a 0x38fe61e83089c7b 0xbb417880251931) (w 0x390e0988133070e 0xbc42fd8c4d1931 0x2c844d64c4d85da 0x26440ab4b218cae)))) (q (q (q (w 0x263407681db0812 0xc8419980dd14ea 0x11724c8c2dd153e 0x32662f085e5082e) (w 0x1043aa82b10451 0x28fc2f34e45807a 0x391e32285a10726 0x1e543cb85190562)) (q (w 0x2642724c5570f4e 0x27bc2f3499181d2 0x14644118a3f1c97 0x26446af87bd0726) (w 0x1405885571c92 0x39261ac8357069e 0x1cb439583ef0b61 0x171410781ef0d92))) (q (q (w 0x179c5d082290456 0x362c51f8d5d0bca 0x83e1588b610726 0x2c2a1f7c7e91c8d) (w 0xaac3ed8a6d120e 0x146419a814f07de 0x18b42ab820f0f72 0xd5472489af05ba)) (q (w 0xd3c722835906ae 0x492107c0b1000a 0x191469a83ef8b72 0x1cae3ca85191a6e) (w 0x34dc6c5cad70c89 0x26443de85191c8f 0x1cae1a782dd0e56 0x1eea4c8c519164d))))) (q (q (q (q (w 0x191c3a14e49964e 0x392469b8b271c9b 0x393e19e82dd069e 0x14143dd8a6d0f95) (w 0xcf472785190a2a 0x2c439580b1069e 0x1912107c005041e 0x14646a8472b8a32)) (q (w 0x20226a8c7bf1a6e 0x259c3ce8d5105c6 0xd3c1aa820f0f7e 0x2632107c0050162) (w 0x2ed409248099bc6 0x25b43d6864715d6 0x28fc0b9816f0c3a 0x16842f085e70b92))) (q (q (w 0x1e543d3874d0c8a 0x1e5c28c82b10722 0x2c42ab87b30f2a 0x24a43a34d5185ba) (w 0xc84727c0dd01da 0x11ec1ec4e5181d2 0x394e30e82930b0e 0x2564065833903be)) (q (w 0x19246c58645029e 0x1ef428c87bd05ba 0x31247294e559ca2 0x53c1bb83390baa) (w 0x1464726840d1a6e 0xbf416e86490f76 0x141078d511caa 0x36414943778162)))) (q (q (q (w 0x1f2c11d83390312 0xb7472485150a0a 0x395417e83771322 0x1410780b11aa2) (w 0x35461448da486ef 0x17e2435c2dd10d5 0x18546de45f98906 0x28ee30a8a3a9b4b)) (q (w 0x293a2c7c6190b1d 0x185c6e94a4f8c32 0x161616e85849b7b 0x32a555c5111555) (w 0xe449f40cb81d2 0x21be01c886e927f 0x20fa6e9c50d164d 0xb744af4e538c32))) (q (q (w 0x2b0e0218ac292bf 0x2caa06bc2df01ad 0xb7c6414b2b8c1e 0x8e05380229907) (w 0x2f82053c43b147d 0x132c0da4a3f94ea 0x271601e89c4836b 0x114a53acb4f1b0d)) (q (w 0x188459e44538882 0xbe049802e967b 0x334a1e2c0390789 0x182c6724be1807a) (w 0x33967008dfc99a7 0x38626c3cbcd1b6d 0x18244d64db7867a 0x379e30f8de6935b))))))) (q (q (q (q (q (q (w 0x2bba5bec1f916f9 0x187406b4aef85ae 0x8e01e802281af 0x27120dac61b0369) (w 0x100401749c58876 0x37f61a18e0a805f 0x17926dbc1f11b6d 0x23e43ef4e0b814e)) (q (w 0x2ba62d08ae89c33 0x5dc0ba89690611 0x186c1868de282eb 0x17241058b4a82ef) (w 0x206417e87769697 0x1efc3ce851901d2 0x141bb820f0162 0x35746ce85e686ef))) (q (q (w 0x17d41844d9d814e 0x1eea72ac16f162e 0x369c3e54e578e56 0x395c72485150a0a) (w 0x170c2d08e571322 0x29c6ce85e50bce 0x38041c683911caa 0x141bb8b4b1c1e)) (q (w 0xac40588557041e 0x367605385e69323 0x26443cb4da79caa 0x39664c887b89caf) (w 0x27bc6d385c90bc1 0x369e70782ab0722 0x155c6d38b7b0fb5 0x395c1bb820f1322)))) (q (q (q (w 0x1472c80b10a32 0x83c30487b2841f 0x3a46f4806686ef 0x181c3248321172e) (w 0x21241bb820f0c12 0x20bc10786090c22 0x83e10780390c12 0x182446f80391c81)) (q (w 0x2bac5454377800a 0x181e28c8d370c8e 0x122c59f845f15b1 0x745a9445f96d2) (w 0x36424049918026 0x2e9a5bdc6050903 0xbec5d28b130d96 0x36cc233845e972f))) (q (q (w 0x39145b08b9700ba 0xd3c16a820f0562 0x2ee222fc61d06ae 0x14fc2034b97806e) (w 0x14643228abf1b4f 0xf642c34de98faa 0x195472bc5c31c83 0x2e9c5af8c889cb3)) (q (w 0xac42f385e10b92 0x1812644c20f032e 0xddc32284ed1a8a 0x32242d0861d05aa) (w 0x117c5ab8e011c8a 0x322617d80b10aae 0x19240338de906ed 0x234a033cc890c12))))) (q (q (q (q (w 0x182422f806715a2 0x2022033c20f1912 0x4b41c1832901c2 0x117e10780670faa) (w 0xccc01a80cf1b41 0xd5454f82d7131a 0x2cf44d64809869e 0xe4470481971662)) (q (w 0x155c7228b611012 0x117c30483290162 0x4b41c182b100ce 0x19e1bb862d041e) (w 0x31144e7445f8fea 0x12046d948098c22 0x31163238b0a935b 0x146469b86451a6a))) (q (q (w 0x19c1a782d70f72 0xddc22f86090162 0x18b459e8b209913 0x3804058855706ee) (w 0x2c8610786091c12 0x322403387550fc6 0x2cc4590406788be 0x204a590c20f15be)) (q (w 0x322641787f51bb2 0x181a6d0cb570fb9 0x2c43ea884905ba 0x181e1aa834f06ee) (w 0x181c6ecc039105d 0xcb4327460780ce 0x19c41786070fea 0xddc05887d50a32)))) (q (q (q (w 0x391a196c0671bb2 0xd3c1aa881905ba 0x182405887bd0a32 0xdde196806706ee) (w 0x390c098838916c1 0x77c66c83170206 0xccc19a8a530512 0x120c6b7834f05ba)) (q (w 0x3132303cadf025a 0x181c41e87df1c56 0xd5403383830656 0x120c6b7835706b2) (w 0x83c1bb8adf025a 0x2364033c32d1642 0x3e4072877a865b 0x181e07888c086ef))) (q (q (w 0x193e07180f50ef5 0x2302590c0551c35 0x1ecc6e6832d865a 0x376623784aa9b9b) (w 0x37a607c80e5003d 0x127445080e3076d 0x386e07c87469c03 0x1f12653cca7139d)) (q (w 0xfa2715c0e301ea 0x3072721c043007a 0xcfc5c04e4784ce 0x396e1a087fc9703) (w 0x2962653c10f194d 0xd0436b4e5d867e 0x398603c8da29cbf 0x20ba731c0f70fa9)))))) (q (q (q (q (q (w 0x22041968e631702 0x1fd446f88af0f12 0xd0471c48af9b9a 0x204c1338d1a9703) (w 0x22bc19687d51b9e 0x37f2457c7f511be 0x2e0268dc65b0786 0x3943b64b81867e)) (q (w 0xca45774dfd81f2 0x399609683831c73 0x283c20f84d91149 0x15ac27548a592ee) (w 0x399e2cd833889d7 0x236422f8e631181 0x398e16e829288bf 0x2afc23b83551092))) (q (q (w 0x19c46085110c8a 0x204c17e88af11b2 0x19c4608511164e 0x22bc22f882f11b2) (w 0x234c0d08dfa9cd3 0x192445783831cd2 0x3ea6fdcdcd1196 0x2afc29f895b080e)) (q (w 0x144426386451142 0x91464440fb88ea 0xcb407d88d30342 0x4b44578dfb08be) (w 0x2a04447453f9b9a 0x3ec29f88131896 0x373409686490706 0x22bc196845f1bf6)))) (q (q (q (w 0xcb6166872c81f7 0x1ff413384c90ed1 0x14fe2968c6688bf 0xe0c06480b10f55) (w 0x223e07d86090c92 0x1dea457c0e7003d 0x26524adc015001a 0x2a06342888703d2)) (q (w 0x2a04633c1f105e1 0x1ed46098d029913 0x19c3d84c138706 0x373613387fc9a07) (w 0x121e6c3cd0f95 0x1fca6fdc0fb0c12 0x369c5b34e6980ce 0x1912735c5190c8a))) (q (q (w 0x31dc4164e6d96b2 0xe341ac80e91aba 0x22ac2ab82a31382 0x14647368c010fa6) (w 0x19c4478e690fa6 0x30621accdfb1a06 0xc442c3488f885e 0x2d9c4ac8d37061e)) (q (w 0x33a432283d90652 0xe0c09682d71cd6 0x2c428c80670c92 0x19c3e980fb0c12) (w 0x1f4c5ac872a861f 0xc3c416472b867a 0x182405880670e56 0x3ec304800501f6))))) (q (q (q (q (w 0x1dc1458da28e57 0x17fc47e8d370672 0x53c133875f0c06 0x306616e8d3691fb) (w 0x274a63bc07704dd 0x1cac033882d04c6 0x2b943f94263861e 0x98c416881119d3)) (q (w 0x143958067061e 0x22ca002c0fb0c12 0xbc2131cb110c42 0x13ec04f430f9a82) (w 0xae4395ca43013f 0x4dc5988c37015e 0x204215cc39316da 0x4b417d832915de))) (q (q (w 0x262c15c8af70706 0xae457b8b690f0a 0x2ef215ccb83000a 0xe4a6a0cc8f013e) (w 0x1fca15cc2b904ee 0xe4c15c82ab0546 0x17ac0ea830a8573 0x368e2d7863a8bd7)) (q (w 0x285439083b10e5d 0xd4c340810f0a76 0xa042f04e69800a 0x32d45b9863a9cd7) (w 0x23642d58881186e 0xae41a88789023a 0x944014806a96e7 0x19fc34b802984aa)))) (q (q (q (w 0x27c440827b04ab 0x1e244c58c37196a 0x145b988d90b56 0xae41c4819d032e) (w 0x34dc4b38cfc96e7 0x259c07987449cdf 0x39c640b87d913d2 0x2ef25b9cb730dad)) (q (w 0x19a42ce8c1f0822 0x368a739c6170a8a 0x1df448d4da389f6 0x52c7394e7590ea) (w 0x39d469b83350666 0x368c5f88c0d17ea 0xbec1a88c37196a 0x65c16b834f000a))) (q (q (w 0x2fc615c81a1033a 0x225c3f983bd18a9 0x16842d5843708c2 0x27c4386869d0052) (w 0x2cc461b8cb50e5e 0x104428b807508c6 0x1c2400b801d0146 0x1514334828d0b3a)) (q (w 0x34dc199822d048a 0x185c16b83350296 0x1a746dd802888c3 0x30dc65a8da313e2) (w 0xccc116846110f2 0x1d225fac2d7069e 0x18646418c5581e6 0x259c5fa884301aa)))))))) (q (q (q (q (q (q (w 0xb5c1a78335025a 0x368c2d5825497eb 0x1f0c3e98c37196a 0xe240d0819d17ea) (w 0xccc1168bf10572 0x237212ac2d7069e 0x27c434e80290b56 0x30dc65a8da317e3)) (q (w 0xccc11682551112 0x67416b834f000a 0x211a12ac2b90712 0x27c434e80290b56) (w 0x368c65a8c37106e 0x90c079840a97eb 0x2fd453d86191906 0x127c06a8333048a))) (q (q (w 0xb5c19a8967025a 0x1a740fe802897eb 0x145fa87c313e2 0x368c65a8c37033a) (w 0x1a744448bf08d3b 0x32d461b819d000a 0x262c139827b1b46 0x30dc65a8da31cd2)) (q (w 0x95424f860b129a 0x6740cb834f000a 0x2dcc15c83890342 0x204404f8ac884ab) (w 0x323c6aa469d986e 0x2b264f48c37177a 0x2b242088c1f165d 0x8ec19a8d370296)))) (q (q (q (w 0x1f4a564c2d70666 0x65c34e8ac91a82 0x1a7661b81a1033a 0x127c340894d1a45) (w 0xd443068c370d3a 0x65c1a7800505f6 0x2dcc15c81a1033a 0x3cc375469d84aa)) (q (w 0x1d643a889e912ce 0x2dce03480c49593 0x4423180750582 0x28c2ce8709154a) (w 0x185c2a28a7b0cd2 0xb5c407880d0ffa 0x3cc5a94bbd8296 0x30c453d861917e3))) (q (q (w 0xb5c4b38bf593d2 0xccc19a8d37177a 0x17464c4c1f85ae 0x1ee43868d23992a) (w 0x30dc647809f0e5e 0x4b460f87c30fa6 0x14564819d0706 0x1ce260fc1950342)) (q (w 0x18646418d4181e6 0x2fd46ddc9670ffa 0x2472739c2d712ce 0x25e630c893b12f2) (w 0x1efa3f5c12f0fd5 0x3542408e731ca6 0x9cc1408c1f093e 0x4b434e8ac91316))))) (q (q (q (q (w 0xe240ce81970906 0x1415c8255066a 0x95473882d7069e 0x201212ac34f000a) (w 0x1a2c342813700a6 0x5c0e680a3014a 0x1514334828d0e12 0x255c400880d0c2e)) (q (w 0x18cc2f0427396da 0x170c26284670912 0x3cc33483b9003e 0x2f7c62a86170a8a) (w 0x18b455a827313d2 0x15ac0a383330682 0x52c4b3812d05f6 0x4c2139c2d7066a))) (q (q (w 0x18942fe42b9821e 0x1a1461e853b0bd6 0x1a9434589c70e4a 0xe1415c82728ad7) (w 0x9541c3835106a6 0x5c0d84273869e 0x1514334828d0e12 0x17ae4ab880d0c2e)) (q (w 0x1f4c2f081ff1785 0x185c2a286690b86 0x4d402c87c68d3b 0x844b68ab50ad6) (w 0xe1c00287470dae 0x1f0c1a98351028e 0x11a44a589e90ea2 0x1f4434e87cf021e)))) (q (q (q (w 0xcd417d83410f76 0x9cc1a782d7070a 0xd3c19a80cf04aa 0xa3449d427385ae) (w 0x17ac4068bbd0a8a 0x34dc19983350706 0x36ea2b5c7fd05ae 0xcd42b5849f01aa)) (q (w 0x170c49d456b85ae 0x4b45fa856a8bd7 0xb5c1a0862d000a 0x27a45ef456b92ce) (w 0x15ae1a0856b101e 0x1a765d2805d0f8d 0x1efc30c82d70f72 0xe1c1c282730ad6))) (q (q (w 0x14738834f04aa 0x9ce12a8341069e 0x1d222b5c67b0cc9 0x2fc233dc0f31386) (w 0x252e16b8c3114f6 0x32ac564c5270ad5 0x155c1c3862d0706 0x185412a8273069e)) (q (w 0x23744df889c974b 0x9541c38005174a 0x247212ac27309ee 0x182c638427389ce) (w 0xaac2d585e2923b 0x1f244f48c0e8bc7 0x10ec45585e31776 0x23404580850882)))))) (q (q (q (q (q (w 0x2161fa83f307da 0x212045cb55114d 0x246a042c255069e 0x30dc6478a4317da) (w 0x2b246564255813e 0x10f463888a287db 0xfd657b87ee87e7 0x9522f1cddf1025)) (q (w 0x2b2672287e90fc6 0x20ba5aac33f105d 0x2d54424808511f2 0x9544164ba5810a) (w 0x23e4411875d103a 0x956042835106a6 0x196c0158b87108d 0x1d8450684fb05e2))) (q (q (w 0x95440c883d106e 0xb141384255810a 0x1dc100826f046a 0x2a5c3798bc69777) (w 0x18cc5dd80a50d1e 0x19a42e185e10b42 0x1d7441183830a8a 0x99c4b3874b105a)) (q (w 0xcfc3de862d154e 0x2eee15c88288de7 0xcfc4168bdd0de6 0x151434185e08de7) (w 0x149c2098dd08d07 0x20a4087896d1cd2 0x18bc31884870d06 0x1bcc2f986230c4a)))) (q (q (q (w 0xd444118387070a 0x20b42ab860d06a6 0x2141a78ba51032 0x2eea317c255067e) (w 0x20641c3862f0c2e 0x18be0428255067e 0x32ac29386150ad5 0xe1c19f862f1056)) (q (w 0x18b41a7838304aa 0x2144174255810a 0x18be0428d5e8ad7 0x140418d230fb9) (w 0x1cbc386875d05f6 0x208c40e809f191e 0x1cbc08e8085186e 0xe4c61b8c8f013e))) (q (q (w 0x151433485c30c5e 0x95430c834f1052 0x20743ae88230aae 0x25b2317c085105a) (w 0x163a341c17902fa 0x2e9608186f38656 0x1a0c29d8bbb92da 0x323c04f872f0e42)) (q (w 0x4b4416862f186e 0x155c12a80050706 0x15ac042881d1046 0x10dc12f80c48a77) (w 0x145c2318037005a 0x34dc0d88ab10e96 0x29b4133807312ce 0x1ef416e85770662))))) (q (q (q (w 0x1d7c3168aa71106 0x2141a7853b0ad7 0x5c45c1453b84aa 0x1ac60be86b08c5f) (w 0xfca5c1c49f1299 0x36540f943f3887e 0x23413e82771a36 0x1b143768363078e)) (q (w 0x1cb40058a010dca 0x2b7c6b7865b0056 0xb3c27d82f10c5e 0x120c1768a0d059a) (w 0xcfc12a82fb000a 0xcac18b400b8a76 0xfb229dc103011b 0x1864316834f0706))) (q (q (w 0x214005882b04aa 0xac5c38d7284ab 0x283427d82f10cb6 0x21e4453833f0906) (w 0x2c12a8cf10f02 0x139c2a7400b810a 0x2e1c46e42558316 0x13ec178865b0056)) (q (w 0x222445b8791141a 0x1431683831162 0x1400580851066 0x2162828dc08017) (w 0xfb63f289511191 0x1b163c081a116d9 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,69824693149721),(5,562996687028084761),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,89070240825456),(17,2878034374361151021065),(20,663568504858268763906441035792),(23,4219248810406198705895618160763013),(25,116561454334093),(28,974901),(38,515036254982392440543783493668),(47,9740061028098951421956),(48,79791760641907464358526992),(49,9740205152083120300036),(50,62870636594534725597626501),(51,69826572361793),(52,10201669764),(55,76473192162267170082062360),(61,108312365498509),(66,76473192180283217926520918),(69,123150604443673),(70,609124534778335603160186552470),(71,14942214005766452543494),(75,1139539363417579677),(79,563012081533165628),(80,563003285440004149),(81,95668115996806),(83,29017208250474767954673670),(88,1008876143438897217),(95,1144053402029522988),(96,3570132465858263811203232050970677),(100,1144037463540572278),(101,89070979194932),(106,117658147291287),(107,963871487609299096),(125,8523808833),(126,116559172567192),(130,4990022472863264961743147561582738),(132,1764762774112797123438590556241924),(138,10256632915856673923090),(139,10256777031044749778962),(140,1004407728787898486),(141,10256777044239291965458),(142,118477608307068424572575750),(146,1053962173263577112),(148,123159597752416),(149,963857191877664914),(170,14698250387),(182,1107985025008345222),(186,4686004453566807531547),(187,968373437633699960),(192,819743653069250706),(193,563003285439946788),(194,5608319165645246038040),(195,572025879736582189),(196,981882586711425170),(198,76472601789870875411054725),(199,4990007617582793537179848369430674),(201,628928249938393880762253647880),(214,783714856385847430),(216,1013405584475791494),(218,77078356066362032257179798),(227,1139539909952176268),(236,508942496047562769),(250,563009882509778981),(251,815242252061605928),(254,85770296467501),(262,1324083581899038754),(263,572019280787808280),(268,100067236438178),(271,508960088569380881),(273,2398315445104255746056),(298,123160269340827),(300,737830399072475484677902450700),(304,9408852905719825440925),(305,138546988892239),(307,11611168925),(313,122606016749714),(322,2535581004224924722399880098947078),(327,1062966073983533188),(329,14094360754),(343,8264713367052251471937),(347,1582186420220897410657437207363590),(348,47832447057945),(352,12886352044),(355,25692736069540179337207812),(382,508942496181952557),(386,34088551759894),(390,135254360080531),(391,119988433544704681820184582),(393,855785096552431766),(397,508942496182009897),(406,118779396986073865080848388),(408,824253850101874822),(428,7821991491139132686360),(431,1008901434824138848),(432,311984466314865308045613858822),(438,869299743725060230),(443,959366237305110552),(444,4353931535042644164655),(448,76773873955540853058789534),(459,1107986675685179542),(468,1139539363417530501),(470,89070240825411),(474,222108463161378),(475,887298196832829572),(476,109412279795844),(477,950348591616016516),(482,4990007617582793217391283436707893),(483,1459208065542299652),(484,1459212463857246212),(485,128657491927237),(486,1053962172793847941),(488,116561924366468),(490,21878079559),(491,21878194247),(492,1753287),(502,9408852891969956741206),(503,9335119983066211352600),(505,117655663714383),(506,7895715417588943519776),(509,14942340130748496445506),(510,139103926198485),(511,923326993851793540),(514,1135035763789889620),(515,1139532766214021277),(516,986377388634980484),(517,1058434982672908420),(519,128657491853447),(524,53332622811168),(529,1207024624592855044),(540,1315850145779174708960103250008830931548372996),(545,5172623582533229720967135235579945),(546,1468220762892083268),(547,1139531666231558188),(548,995395581529194550),(552,508960089911697440),(553,2251609938613435822092305500979206),(558,12396644407632368042000),(559,65893984260320816221569068),(560,1563313836312874224360081690462142273998111068108710158352),(562,15034097868),(569,15052948535398095282194),(575,122060556427411),(576,117661972979867),(583,1010196552889848981024607404078),(584,1148541614467588286),(586,14161641669),(600,139099832033413),(605,9076861055287489347748),(606,999917878962077846),(607,3579091715055656681489),(609,1148541612991053984),(612,981896880563921043),(622,130300450308140),(625,138550612819992),(629,67103500542408130729017495),(663,2150175607069896720337866078683142),(668,12913153249393756520478),(669,609124534778335603160186552343),(670,12913288357382577635358),(671,4685909891718998056985),(679,1008928926708973726),(680,1144037465621479582),(681,1144037465621446814),(682,1144036915530088606),(693,5172571579379583129972773944270900),(694,391853303446970393),(699,12282355885),(701,16510238803),(706,12282355862),(711,140200082071702),(715,1360499281025226840769628169463433708523732998),(739,508966138701799465),(742,1648379043718709294),(743,1648386740300103726),(746,139654017663150),(749,7121298996998213705881),(753,130306758606892),(756,8254881845),(757,140202632208495),(758,1139505824487145557),(759,139102986543277),(764,121510733455484),(771,99516070953044),(789,14757962780698666156122),(791,4228112409),(803,16980222109),(806,999920078253891741),(807,959355791609102360),(812,69826371108926),(813,46733808074805),(816,121501739556900),(819,72241139578356694281363497),(827,77379554490089512451178649),(828,12752167082),(829,64684209800406804799914069),(830,163421384845592134983488684036),(831,14352044320389790793794),(832,423386199433338905),(833,544983389372407839),(834,14647012050793696116740),(835,14794586003383372529668),(836,14794766178158820032578),(837,14610172612439680614406),(838,15089733908562725355524),(839,15089787958356128956422),(841,3252489),(842,20604981281222446126542684780320989190),(844,3219725),(846,4989943235028163359642943727337497),(847,14351918195407746891782),(848,139653010940059),(849,216061149208610),(850,14794640053176776130566),(851,224307486416930),(852,387348603703902224),(854,3252503),(855,138550613131388),(856,531472590288969759),(862,3318049),(863,3350817),(865,98966314582060),(866,123149664591879),(867,12147621912),(869,3252519),(871,3350823),(875,12147687468),(877,3219773),(881,3350845),(884,16510501027),(885,89070240825351),(887,3219781),(888,3252549),(889,9408704269337721241750),(891,3252551),(892,3285319),(893,12147957800),(895,8255144021),(896,33854018603825024037568558),(897,14832353435),(898,262472305979671137239970709570),(899,218260172464162),(900,131403183644834),(904,855784546461073558),(905,3187039),(906,307038147467709264539097890822),(907,3219805),(910,212949262803023434589264822288),(911,3187055),(915,89070240825423),(917,170159960631537031380209668262559016534022),(918,14499438098204019703812),(919,14499618272979467206722),(920,135254024577187),(922,89070240825416),(923,58337681387904162427355144),(924,774708206148550700),(927,89070240825384),(929,9335043413075513671724),(930,1144003375592931454),(931,89070912028804),(932,963859390498111574),(933,810737003167514676),(937,954852191243370580),(941,864780198695960640),(948,819744202422255670),(950,89070240825464),(953,135254024577171),(955,1139531664218046508),(957,729666712316706840),(977,1134996176338190460),(980,1013431976647647389),(994,1008895386771816544),(997,128657491853468),(1010,1157565307067269232),(1013,4989943235028162873250335143698455),(1025,8043699256026075586624),(1028,4685968438514153873433),(1039,29140413947945),(1042,16980475997),(1052,562979093835259945),(1055,16510501047),(1064,1053962173800874068),(1067,128657693253756),(1076,8043735291420164317268),(1077,12013568054),(1078,139101173956728),(1079,34088551882774),(1081,98959536521240),(1083,7121226932256075022470),(1085,16577446042),(1087,7121240444705097097350),(1089,17114259626),(1091,14647012061241271173124),(1093,120409476751517),(1095,14228693133),(1104,990910679573217413),(1106,314474553042920171286896803889),(1108,1139532216055193644),(1110,74357571977933870901641378),(1111,729669461565653104),(1112,9372081002112122069045),(1114,1135012669683114037),(1116,1135012670756855861),(1138,508942496182009901),(1139,423386197889835030),(1140,436896996973273119),(1141,52594619603403980974112900),(1142,8707723487088370475148),(1143,77380587516760441729990812),(1144,140754468741333),(1145,101167217877155),(1146,2150158270771006118228631549427716),(1147,120408536825988),(1148,4026982453),(1149,1582191371073917402547305542893572),(1150,557139516679124191083031142452),(1151,436884902144081945),(1152,13221142610),(1153,1013416030708703366),(1154,270245118056177705),(1155,139101979648157),(1156,121504424476780),(1157,193140408490553001469529890820),(1158,139104060350621),(1159,62129654865929),(1160,14430126258),(1161,135254225862803),(1162,129756667609221),(1163,9076770979996407218326),(1164,140754468642973),(1165,2150158270771006118235229424582662),(1166,544987237797503046),(1167,1157564200911634496),(1168,954858789118541908),(1169,17181941933),(1170,7933059319031923941522),(1171,5839167556),(1172,12349513891),(1173,140200686010522),(1174,106115691053190),(1175,1153061708312879287),(1176,3691421732),(1177,68725986992188),(1178,1067457577238274221),(1179,140754468831325),(1180,140754467790941),(1181,140203706269879),(1182,801729254693929094),(1183,34088551882790),(1184,855785096552530086),(1185,9298023787845046935576),(1186,1107991623554752662),(1187,563003285440167968),(1188,572024229395619902),(1189,609123929983289814280121073718),(1190,117655663714311),(1191,1134976933005123634),(1192,1153061707440644286),(1193,1148557008301646014),(1194,140200551514246),(1195,9298167914030587977789),(1196,139654017687730),(1197,89070643503128),(1198,140204713017537),(1199,12282224797),(1200,1582191373794443236556237485244420),(1201,563000534513328169),(1202,100059585093677),(1203,12751970451),(1204,69825297104947),(1205,40136872591377),(1206,544987237797502998),(1207,311995044932295771764765736966),(1208,35738288791561),(1209,77682191642742458437296268),(1210,990910679573102739),(1211,69827377856572),(1212,631421358132398015242891911314),(1213,508966138030718993),(1214,508966138030858257),(1215,436889300727177233),(1216,68726725247061),(1217,981896881704902803),(1218,571992890830938160),(1219,563017030879158357),(1220,193137991266166129909121024006),(1221,311984466277931287501548421126),(1222,12349513892),(1223,106115020128409),(1224,74357571964423071213961350),(1225,140754468626603),(1226,562979093835259940),(1227,12953510042),(1228,100063477383175),(1229,508960089106333704),(1230,135255903486023),(1231,40134926082070),(1232,1008892638462214188),(1233,216197523877076997),(1234,117111747092643),(1235,1153060607928934573),(1236,1143983578947133485),(1237,13758660749),(1238,1108003170305876123),(1239,4026966035),(1240,40134926139417),(1241,13221199957),(1242,53330676228118),(1243,436901396898586646),(1244,572010485097603104),(1245,14610298737421724516418),(1246,2576168112700792003365691481227330),(1247,508960090381426720),(1248,292766964148150304),(1249,6174728277),(1250,237708971094752496350132379657),(1251,14462598659850004201478),(1252,508942496047669280),(1253,1148553160883159135),(1254,869292046472691846),(1255,391847256133091353),(1256,91812442480648),(1257,50583239622709),(1258,50583239565348),(1259,13154680941),(1260,90168342839381),(1261,508960089106317320),(1262,4169401049958951755801),(1263,7121267466302190198918),(1264,562980193548214308),(1265,68725986992210),(1266,7563957798874498965637),(1267,3286111874179291240596150509764612),(1268,12752101539),(1269,436889300727308305),(1270,531454996156563478),(1271,16980344941),(1272,15053020595190753755202),(1273,9372080991117005791285),(1274,995381289220677764),(1275,628947897159993720095179522198),(1276,17114480818),(1277,30238247641096),(1278,47832447000584),(1279,508967238280536103),(1280,14351864145614343290884),(1281,572025880072405054),(1282,531478088451285062),(1283,738659064875810901),(1284,140203572158637),(1285,4685981954812607651913),(1286,68725651243061),(1287,69827377725500),(1288,99516675203192),(1289,508966138030923824),(1290,531472590490353686),(1291,563000536661000252),(1292,563000534983090216),(1293,563012082002788397),(1294,270246217769132073),(1295,129207448658077),(1296,680108421227929685),(1297,68726725288021),(1298,71636418769958504596865160),(1299,50583374045252),(1300,1153061705292841120),(1301,7010564479462809829416),(1302,121510733267122),(1303,90168342880341),(1304,9298226489421435977940),(1305,130300517294165),(1306,508967237542289425),(1307,12949965645805820968966),(1308,15839035525),(1309,140754603040958),(1310,21103969179245190470663636960839802886),(1311,532372554574101435022629511328),(1312,193137990638882247014325813254),(1313,170159960631519699615196763131395841441798),(1314,135253218680871),(1315,4501537032622934736915),(1316,130856313733286),(1317,7969885235041178214486),(1318,292183169190877664491053064261),(1319,140200014823574),(1320,1058441031597719692),(1321,57430765657770610398552216),(1322,6174761045),(1323,2576128491667288936085706539925510),(1324,14647012065089696374790),(1325,999917878962176150),(1326,554626153516774707917492453380),(1327,140754602934462),(1328,121504424173621),(1329,1153061708246114494),(1330,9335106465116410019864),(1331,97318457409695),(1332,69827377856604),(1333,129205368406189),(1334,129205368447149),(1335,1148553160682094782),(1336,247722721268752392),(1337,508966136889843753),(1338,118780872923781789446062112),(1339,8191327264457341984921),(1340,50583239729157),(1341,855784546460819582),(1342,9445881518899032973502),(1343,17114480803),(1344,982962172559663828681745285124),(1345,774687862700204076),(1346,17181941869),(1347,11073413173),(1348,1582191373794258791633498526580740),(1349,128657491853432),(1350,1144053409345437888),(1351,8670771450496058425507),(1352,68725987008597),(1353,129204428841123),(1354,172882219932000291958871435740503964106758),(1355,1135006066506440744),(1356,14757827656764711682078),(1357,32040187080481120138575906),(1358,4169401049959085973529),(1359,12752167066),(1360,1067472971340554304),(1361,130299711848496),(1362,1053962173263740972),(1363,1135006073687121981),(1364,2292174757820739162940200003551238),(1365,1139539363417989216),(1366,12148031608),(1367,1053962173263904832),(1368,1053962173263806516),(1369,6174711827),(1370,382836206641291283),(1371,1582191373794443268086383283216388),(1372,328789163828871193),(1373,53329065615377),(1374,2576128492272046993798200480104454),(1375,139104127500408),(1376,140204712886465),(1377,324298208920715280),(1378,172882219932017626141809767078320173989894),(1379,534943488494844467983945707837240998150148),(1380,2535581000597409312717254911311897),(1381,131399223705648),(1382,123314344747336099095494722),(1383,436884902143983641),(1384,4169401045560502591513),(1385,1053962173263822902),(1386,1008892082800304153),(1387,1139541012483833908),(1388,119688341966159519812812806),(1389,50583239434245),(1390,2693463351933144473625),(1391,204807),(1392,9298023804337721360437),(1393,77378373727311667429376134),(1394,32988905971753),(1395,9335106465120168443968),(1396,8744526839463178248204),(1397,16980467932),(1398,101167352012950),(1399,12349513901),(1400,869295345544609965),(1401,106115154485421),(1402,16510238867),(1403,508942496047636512),(1404,1107986675550929030),(1405,77682560577619534917451926),(1406,6510305365),(1407,14831771733),(1408,1139531112986681484),(1409,14831755346),(1410,954862087989035154),(1411,4169401045560368406553),(1412,4169401045560368373785),(1413,128657491853352),(1414,119311239938145),(1415,172883715414947215111058485853499808677894),(1416,69827176611919),(1417,10846928736112460767240),(1418,237708063957665923211175526406),(1419,572024230804463647),(1420,1724197956718882512015388124954628),(1421,141304291393633),(1422,141300130111585),(1423,6376087637),(1424,1582208708279871308746537518120969),(1425,292768063391211537),(1426,6641120634599568121888),(1427,16980345005),(1428,76776124165536583596351541),(1429,572010484829167686),(1430,1157564205408174192),(1431,1053965472738410592),(1432,696387),(1433,727925065295653521294035722245),(1434,12913153249393488076830),(1435,7099157834924654497211796542701598),(1436,1008905833407053868),(1437,1157564205408059488),(1438,4686026990258655707202),(1439,5704925261),(1440,508960090515742797),(1441,1157564200911495232),(1442,99516876472432),(1443,310774765319299077),(1444,1139531659587993648),(1445,38387748713306718195802153),(1446,59929558425677),(1447,6510207008),(1448,2515182218283056617553881714442244),(1449,9076599814069012185220),(1450,810716660457021501),(1451,508942496181854240),(1452,139104126631980),(1453,22542136057861),(1454,1837510434241421316),(1455,1947321796240864621805533313310729),(1456,7583948848),(1457,1157565308946219104),(1458,1157564200911765600),(1459,139104127500400),(1460,35736879570961),(1461,1837537924649664558),(1462,2147688455),(1463,1053962173800874181),(1464,328785315336847385),(1465,62870636594534175841812612),(1466,7083837981071650357273),(1467,99516675235864),(1468,26391030841349),(1469,1108003170305851547),(1470,139101375668387),(1471,743134073912107033),(1472,68727530332221),(1473,64877025206279),(1474,106115154485412),(1476,118479416146543790589607942),(1477,864785694038827049),(1478,819754096349077556),(1479,1153027620230922289),(1480,76169115852790163821535356),(1481,128657491853424),(1482,1139541013557887088),(1483,139103992840325),(1484,8117553765421515694142),(1485,1135035763589218428),(1486,9408947469215358951590),(1487,90712930852872),(1488,26391030816776),(1489,663553996715348162935060037636),(1490,9408704269337721241623),(1491,119686534126683053747281926),(1492,163423802844805316831514509316),(1493,1134975278569955337),(1494,19607695129203419520865495694713159684),(1495,247724370804678691),(1496,8052280037359399938320097612021766),(1497,17614096571489056502119677199265087492),(1498,135254628819122),(1499,99516876472360),(1500,139103993102500),(1501,5172489873221259303981600645767253),(1503,382833457862197267),(1504,129753378685013),(1506,7584186447),(1508,95118293147760),(1509,6174711875),(1510,6510313551),(1511,12148056108),(1512,101167217917996),(1513,106115154485292),(1514,508966134742261777),(1515,508966134272499729),(1516,831924723608161131886698168329),(1517,563017031214661709),(1518,563017031214604365),(1519,123157450342496),(1520,1724197950976484900374946167070729),(1521,4686022498755535527998),(1522,508936997617082376),(1523,9408947492305572814943),(1524,328801260268757017),(1525,436879402505281544),(1527,292766963879583761),(1528,74355616429384181753200774),(1529,33853834064318994309169168),(1531,12147064872),(1532,50583642480708),(1533,122105640140007374858846224),(1534,89070979194964),(1535,869290396399935622),(1536,571992890830872617),(1537,4501537032622934777875),(1538,572025879401341013),(1539,4686022498751642591257),(1540,19042611016973841802141704),(1541,572025878663045180),(1542,47152018080079915230937104),(1543,99516675235919),(1544,9445872480910566465656),(1545,1134990673343651864),(1546,40134926131225),(1547,4169459609948582846505),(1548,120409275424925),(1549,61026049794084),(1550,99516675235924),(1552,53332488216599),(1553,1004372544281559102),(1554,5704810515),(1555,563017030140862524),(1556,135254628540563),(1557,4501537039771236974642),(1558,572025879736623149),(1559,99517815881848),(1560,819754648856576054),(1561,6678496064539347533868),(1562,58337681387912967446831238),(1563,68725584339004),(1564,17614238565688349308204211445759606790),(1565,572024230268117079),(1566,14499438109751106387972),(1567,887309743919513732),(1568,129203757678755),(1569,262469585527588075253608267780),(1570,1139539363216203816),(1571,571992890495377430),(1572,128654404575399),(1573,1144053408607207616),(1574,153821754477910777033869305515987261661190),(1575,14757782585029880373266),(1576,4686022498754193219646),(1577,436884902009823263),(1579,1058441031262027910),(1580,4169292959168036372505),(1581,4169292948172920094745),(1582,572017632325853267),(1583,140754468692181),(1584,508967237542551600),(1585,11990680904179520684036),(1586,205521622862499596563317391364),(1587,32988905971717),(1588,572022031244836955),(1589,2576170576490284032236265043787782),(1590,990910679707459780),(1591,135254628516010),(1592,531476438915391558),(1593,815240603533197424),(1594,981879837932413068),(1595,8707642418995938959493),(1596,819754649057902646),(1597,292763116193030185),(1598,4169459609950059102241),(1599,74356907868128918665347224),(1600,508960090515644448),(1601,1107989974220038294),(1602,104465886896278),(1603,562985691710357549),(1604,982962172559695358278995427334),(1605,455616644917907340268063236121),(1606,2576145827663652890332513010057222),(1607,68727060914236),(1608,41875671810459878159685450154482335769),(1609,828761849185116204),(1610,20936923122511850815386239543933992966),(1611,14647012065089696088068),(1612,101553938307238249435103248),(1613,4990002658265853808806547877462162),(1614,436884902009708561),(1615,344406633648951982676985869549245081845906),(1616,9335011884027750875180),(1617,980486294547367123758996799548),(1618,68725987041340),(1619,4353823453050103586841),(1620,1582191373794627758048966672064521),(1623,35665341045682192544636950),(1624,1582191373794258791636246970105860),(1625,391847256133115929),(1626,68726657876013),(1627,53332622319625),(1628,1459212463857246217),(1629,130306759041187),(1630,64877494984711),(1631,896281203341713493),(1632,2555776747748813120732280580546566),(1633,140754602696879),(1634,68726724984883),(1635,35737685041193),(1636,508960090515800137),(1637,16979435613),(1638,32989040255012),(1639,819684822552518693),(1640,819749693805731877),(1641,74357719304142844427124758),(1642,140202431144114),(1643,140204712665261),(1644,135801364340898),(1645,1139539910153576612),(1646,4612194960923569856553),(1647,76772803891231396999897129),(1648,7969822190145161576581),(1649,65288783381669163635441796),(1650,172883050800909704340255580229150282219526),(1651,9445881518899301408958),(1652,61576678121517),(1653,4686022498754461417503),(1654,7951019038277249810684646955024390),(1655,1067448780742549666),(1656,563003285440045109),(1657,866596112242180292797012377630),(1658,7822284272946888998961),(1659,2271823009066080390728097823064070),(1660,982944340424173133789904551940),(1661,76776124651994073097543806),(1662,9076779986645838872722),(1663,1153061708850118839),(1664,572025880072536158),(1665,684616968053465112),(1666,14228750533),(1667,436889300592893960),(1668,436899746289295377),(1669,959375033398165650),(1670,999917878962077875),(1671,9076761960700578291864),(1672,17181941995),(1673,959365687549337652),(1674,626465367768000083912851431520),(1675,2515211927936973069588878258733062),(1676,1107991623554752678),(1678,9335106465118087782454),(1679,508967238280421393),(1680,1144042962843959422),(1682,508960089106333764),(1683,129204563058842),(1684,1139541012483276844),(1685,999920078253867165),(1686,1144000627283574868),(1687,119988322805682997972582406),(1688,819754648856666166),(1689,819754648520278060),(1690,130307900031154),(1691,120409275383965),(1692,792729753295814796),(1693,436871705521209361),(1694,572024230804963375),(1695,1013431423804350611),(1696,6678496062889744547884),(1697,6789221573774105788470),(1698,14160724053),(1699,140754468741277),(1700,106114617524378),(1701,140200686010538),(1702,828762399142289462),(1703,163424407381511107640194809860),(1704,12215214247),(1705,38387748713332559537995867),(1706,99516675235952),(1707,17181941965),(1708,1153038061161578540),(1709,572025878663061566),(1710,29017097570010325697363977),(1711,98960409002033),(1712,9297717495241697099817),(1713,1148553160882380863),(1714,572025879401078837),(1715,12961311753935351563887798119930314756),(1716,12027714032506381869073),(1717,959382730717765766),(1718,139099831459925),(1719,1736771),(1720,140745810444332),(1722,4685864843627626668057),(1723,8633945519092231610522),(1724,76473192162263870943240276),(1725,1144053408405110880),(1726,531454995149824019),(1727,1139532215987470420),(1728,4169292952571235082265),(1729,1108004270019068039),(1730,1134993428028817452),(1731,1416249784221313715604778705854924835998793734),(1732,1157531219925573796),(1733,1139531666634997812),(1734,963840147165290563),(1735,123616244075262640916799494),(1736,328789163828871173),(1737,3579091715055656665105),(1738,328789163828887577),(1739,15839297573),(1740,14430150839),(1741,1153060608667295901),(1742,2292179709277115165411320730419206),(1743,9298113881829370470453),(1744,6641336809031620526112),(1745,562996687833366573),(1746,140203504746662),(1747,1139534415481462941),(1748,128657491853384),(1749,17614096554156082120614530692296097798),(1750,973056536625236998777043206148),(1751,14430150837),(1752,53332622581777),(1753,16510501045),(1754,68723839246386),(1755,132042519677083008819631920249563324235782),(1756,1148557007496159389),(1758,1148548761561784510),(1759,70730204146705235658973346),(1760,1053962173935091798),(1761,9408979023553500029150),(1762,4766589109642071602924424840478726),(1763,9445881518898898723006),(1764,77380624540805690953277493),(1765,864786246748282944),(1766,819744752915628076),(1767,562985691710332969),(1769,139102919172253),(1770,1008895387510186080),(1771,141304157175905),(1772,531476439183843350),(1773,508942496047751215),(1774,1008905833944424544),(1776,139103926198392),(1777,99516876472440),(1778,869290396399902854),(1779,118210453495961),(1780,117110136389744),(1781,129755526832261),(1782,129756667682949),(1783,21104030014093995831937954097104289798),(1784,1139539363417522260),(1785,10256772556582583205911),(1786,30240126902313),(1787,135254360367282),(1788,14430126243),(1789,138546988621889),(1790,117110136389752),(1791,123155570753588),(1792,66498890031626627358892166),(1793,76169410892595200906469429),(1794,1324083582100373543),(1795,1324083581899038757),(1796,508942496181723153),(1797,2292184661037272306932420326916102),(1798,653656521952603979258330742788),(1799,4161200135),(1800,99517413433456),(1801,982952199622686833986763005958),(1802,119989282180503763914399750),(1803,8264956585625143771232),(1804,100059585093672),(1805,959366237305143442),(1806,140754536079486),(1807,3579091706258489786385),(1808,123157450432608),(1809,100067705274412),(1810,123157651824736),(1811,119988322769654200953618438),(1812,144295842330118957532919670712743565238278),(1813,1008923425392271456),(1814,990879889489027212),(1815,7099135544145080955622219556569110),(1816,17181941985),(1817,9335119983066211516460),(1818,1067472970535247924),(1819,1013431976647606429),(1820,864791196161384600),(1821,99516339322924),(1822,9297974253752878661756),(1823,973056536625236998775969464324),(1824,135255903879334),(1825,5369307143),(1826,7583834119),(1827,99517413433428),(1828,139102986141740),(1829,1139531659587747888),(1830,9335043413073366065196),(1831,101167217737881),(1832,12282405017),(1833,17114480823),(1834,4686004453566807547935),(1835,135254292873327),(1836,74356833860430607252635710),(1837,6715389530690023825462),(1838,119990499580043686068953094),(1839,815220260084391997),(1840,557139516162448719983586525318),(1841,1720503),(1842,819754649594109977),(1843,130307899932826),(1845,508966135749017647),(1846,139102985781292),(1847,9076761971146341367965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373421 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1912372c01d1159 0x16240a78b87972a 0x158453a87d309da 0x1a944e387250a7a) (w 0x1409b8afd015e 0xe4c455887d0f0a 0xd4c54f88d10342 0x236c416884706a2)) (q (w 0xfb61a7800b07da 0x190c2a5859d0dc9 0xccc33286631aae 0x2e561208c728dcb) (w 0x191c5ca8d371321 0xb5c199861912ce 0x1416b8a7b0fa6 0x2c1f688db105a))) (q (q (w 0x322c3fb43ed869e 0xb5c44d83830652 0x2c4a8866b025a 0x166c0424b95869e) (w 0x355c32086430666 0x21616b88cd0cd6 0x1fdc1588bab1929 0x2eae459878d05f6)) (q (w 0x2eaa5decaf70fed 0x2144a88b950cd6 0x2e56005834f000a 0x2c46a81a11779) (w 0x165a5e1cb95177b 0x9c24585f30bee 0x14f42b18c811216 0x1c9457e81371662)))) (q (q (q (w 0x2bdc51545978d4a 0xca44c680cf006a 0xb5c54f8383025a 0xa2515c3ed069e) (w 0x7440789ef0822 0x2fc46ee81610482 0x1a643c1822d05ae 0x259c69b8351023a)) (q (w 0x2b544538781108a 0x28ac0ce81a10712 0x185c5e18a9f0666 0xfb45ca82d7069e) (w 0x231c0d083f48053 0xa61f68b950052 0xfd657b89c917ed 0x17842d087030c89))) (q (q (w 0x1e044af898b0502 0x6841c48ad5114e 0x2a7c1fa8197033a 0x2e541a78005177a) (w 0xa61f6802905f6 0x8bc640800300c5 0x4dc57e85970a7a 0x1a94392868b0d26)) (q (w 0x101a031c08f0da6 0x2bdc3ee422f8a96 0x254c41581a107eb 0xd3c01488311052) (w 0x237a014c3ed0016 0x2c46d43ed8016 0x1f5c28b88d48a97 0x1a4e00d89908b2f))))) (q (q (q (q (w 0x21140d08af70fbd 0x6841fa882c8d33 0x19ac6a343f59056 0x43c4da88d48da7) (w 0x4c2381c00b1096 0x1c0c2ab896d0d2a 0x43c1a983510f1a 0x76234ac00b1096)) (q (w 0x145d541d9833a 0xfb434a854b0016 0x166468e43ed8052 0x6a2a5c6430c82) (w 0xccc1398d570b3a 0x2a7c60884e7153e 0x1a4a34ac34f05ae 0x1a543314693881e))) (q (q (w 0x2a2a34ac34f0cca 0x190c3208a2d0b36 0x1a5430083331aae 0x2c1c4094695869e) (w 0x1c0e3ea8a8b120e 0x34dc38182411559 0x234c16b83330faa 0x23641a786950cd6)) (q (w 0x1c0e5b386408d2b 0x25b22a5c54b0f7d 0x149c2a58783821e 0x18541a786650cc6) (w 0x68415c454b8d2a 0x28ae5b18847118f 0x2a7a5cac9070d25 0x26d438a49ad935a)))) (q (q (q (w 0x2c1a8810f0d02 0x76424f894d0d06 0x28ac34c87158c16 0x152e34a854b0cd6) (w 0x26b22ccc5990d25 0xd3c30c849f0906 0x1664320454b8a96 0x198c3218a7d1aae)) (q (w 0x20bc38a882c8b33 0x1a5601483ed0a96 0x14643358ad70c7d 0x1ef430c866b19ce) (w 0x152c34a8819069e 0x152c1fa802907da 0x122a014c02907da 0x1cb409b83ed804e))) (q (q (w 0x119c1f6896087eb 0x8f40518605014a 0x1abc0988137039a 0xb5c19983350296) (w 0x1e3c1a7884b06a2 0xfb600588851166 0x152e64184b70c09 0xfb416a8c910fed)) (q (w 0xe1c1c2800b069e 0x233441880290c2e 0xfb600587d70016 0x212a34aca370a79) (w 0x394a34cc00b0572 0x1a6416a83350902 0x127c1c3834f0906 0xfb400588310052)))))) (q (q (q (q (q (w 0x2164a9808487db 0x2944e38b3107e9 0x7344fc80a308ce 0x1a4c4838709002e) (w 0xca21fac59d051a 0x8c1294699825a 0x26340f181f7026e 0x13b432285a10d32)) (q (w 0x259c3f884190ac2 0xfd43348527045a 0x2a7c0a58147156a 0x8e16b83331a6e) (w 0x2cc45b48cb10449 0x2d6c194898d03c6 0x8c0fbc383025a 0xd4c362808b156a))) (q (q (w 0xe1c1c2838306a2 0xd3c54f81470052 0x76c618402387da 0x259c01183291a86) (w 0xe0c09682d70666 0xd3c00583ed010a 0x25f466585648047 0xf1c5fc422d88b6)) (q (w 0x169422a891b159a 0x1bb434785e10bca 0x185401143f58d3e 0x4c40818c828047) (w 0x186417d894b0b4b 0x8c002838712ce 0x2012011c34f0052 0x2ec43dc469980ba)))) (q (q (q (w 0xd4c55a822d0d16 0x1efc3e187d106a2 0x2d841c38b6d028e 0x7dc3f84715870a) (w 0x2a7c0a38ab516c2 0x7dc1168d1683ef 0x2d845b6835106a6 0x2a7c1c387d30e2a)) (q (w 0x2c0428023070a 0x1efc01483ed069e 0x186434e40858046 0xe1c1c2834f0f72) (w 0xb5c04280230052 0x15845f38ab08047 0x2082042c4ed0a42 0x16840fbc5e708aa))) (q (q (w 0x185c41680850c8a 0xccc41489531056 0xfb41c383851a6e 0x216011834f0052) (w 0x158c34ec5c31395 0x2143de47158bca 0x13b46c540858046 0x19a46de85270ac2)) (q (w 0x1b6c1a583f50b86 0x20b4228822d138e 0x1d2c1a883530042 0xb744b382e31032) (w 0x1d744118387070a 0x254c4158617103a 0xa41f680851052 0x1ef4011834f0016))))) (q (q (q (q (w 0x18546d940238046 0x127c2418a9f0902 0x1592042c34f0046 0x12044fc422d88b6) (w 0x127c1fac33507db 0x252e1a780230906 0x8c16e82b91031 0x21401483871296)) (q (w 0x4dc5f087f68047 0x22cc17683871262 0x8c165835306a2 0x1792014c00b1096) (w 0x46c1e3813307c2 0x280413b86ab0dda 0x18bc0158c4d0e5a 0xb3c2458b3f05e2))) (q (q (w 0xbb42e185fb059a 0x25442a287e50cd2 0x22cc3c68023069e 0x233430c82fb110a) (w 0x330409b40858016 0x46e1c982770c5e 0x1404288d50342 0xbec00588b30f1a)) (q (w 0xae65d28130810b 0xb9c1c1812d070e 0x13fc26c8bba8fcb 0xd8c13b83930342) (w 0x2cfc18786e70e32 0x4b417689d30cb6 0x1e3417380050706 0x11a435882fb110a)))) (q (q (q (w 0x8c00588df0072 0xa401187e5010a 0x320402c86948053 0xd8e47c8022810b) (w 0x78c483822f1a29 0xcf43e8880f1262 0x254c011884506c6 0x46a34ac34f0052)) (q (w 0x229c3c0811b800a 0xbec1a7802912a6 0x99c25887c48dcf 0xcf43e8880f12ce) (w 0x254c01186950dce 0x46a34ac34f0052 0x1a541b18b6d169e 0x242c22d871486c7))) (q (q (w 0xd441a787f3010a 0x2bf45f0802506a6 0xd4c0458931026e 0xa44a9861706a2) (w 0x2db41c2834f000a 0x21634a802306c6 0x2b4a1c2c6f30ff9 0xe1411d86f30c8e)) (q (w 0xb9c09881030666 0x6321c2c12d069e 0x1ff40f18077120e 0xb7417182ef0ed2) (w 0x259c11783850592 0x1bcc3df418d869e 0x40c173812d031a 0xd8c19e80850262))))))) (q (q (q (q (q (q (w 0x21601480230706 0x1df401188f90235 0x1d220c6c0851146 0xd3c4b382670962) (w 0x63419e87cf101a 0x2160148023010a 0x78c46889d71cd5 0x122c4c582f1077a)) (q (w 0x229c17685fb0596 0x6740cb80230f02 0x2141c483870342 0x269c624418d800a) (w 0x167406a8dc1063a 0x339c3318333066a 0xbb442182c90c32 0x634335895311f2))) (q (q (w 0xd3c0968085070e 0x1bca042c0290046 0xb9c1c1818d825a 0x4c408188f91092) (w 0x10fc48e43638046 0xe45c1811b087a 0x214011836311f2 0xcf43bb802886c7)) (q (w 0x63401189c309da 0xd8c0988103021e 0x8c04282e70706 0x211c2d08e6a86c7) (w 0x21144c5866b1b36 0xbb4165883d0f7e 0x1ac45c18029000a 0x8c042803908d2)))) (q (q (q (w 0xe241c381a1033a 0x4ac0c6438586c6 0x152424f812d12ce 0x1f54469866b0cca) (w 0xa4173834f0706 0xd8c0d08023010a 0x25b2014c3850c32 0x1c6427f84d90a76)) (q (w 0x35bc32d8b3f061e 0xa417682c913a6 0x6841c383850c32 0x2142348b8306c6) (w 0xd3c2418383025a 0x8c01c82e70016 0xa669a8d208047 0x190c6ab86410a0a))) (q (q (w 0x351c3ec408585ae 0x140c6c00b11c6 0xa432043638046 0x2a7c477814f1aae) (w 0x23e4419402985ae 0x2c47183630052 0x8c4268483069e 0xa44198dc9000a)) (q (w 0x238c1a7848306c6 0xd8e00280230016 0x2c471834f0109 0xd3c0148023000a) (w 0x8c00588e30906 0x63446b4029800a 0x46a042c0050046 0x1e44042818d8342))))) (q (q (q (q (w 0x141b182fb116e 0xb7445640858046 0x190440b89e90b6e 0x21419e86431aae) (w 0x238c1a780291066 0x233c1b1861f0016 0x632014c023000a 0x1401188b70f22)) (q (w 0x6366bd8644810b 0x8c002800b11c6 0xa41c180231636 0x2a7c0b087d886c7) (w 0xe160118005069e 0x238c27fc82513a5 0x20cc002800b0046 0x34d43238d208a77))) (q (q (w 0x187e1a782d71a6e 0x238c1b186958fb2 0x1ac601180050016 0x14005861f11c5) (w 0xe24735461f8046 0x21408d8ba716ca 0xbb447c865b061e 0x2c47188b70f22)) (q (w 0x21600280231112 0x16dc2df8da71a41 0xcf43ec88171896 0x18f42d088cf010a) (w 0x2c471802906c6 0x1435888330706 0x104c6e240298046 0x348413b8529016e)))) (q (q (q (w 0xe4c51385610aca 0x68427685210a1a 0x22dc3c8818d0c8a 0x1a0c00588e31112) (w 0xa401180050fb2 0x238400588e30d2a 0x191208dc023000a 0x2bfc321436395fe)) (q (w 0x2c01188e30052 0x46c29d463d800a 0x18f229dc023000a 0x20cc29d85a1010a) (w 0x21601180050236 0x46e1998d351891 0x238c30f83850c89 0x1f64002800b0046))) (q (q (w 0x21321c2c023000a 0x16fc0878d211832 0xd8c09888170b6e 0x1f641c28833067a) (w 0xe1c00588e3069e 0x8c0028029010a 0x27c61b8a428017 0x32d414c8bf28047)) (q (w 0xa661b82ab1b46 0x38ec6ed82b11591 0xe3c0ce81970052 0x2fda042c00b071a) (w 0x21446d82ab0562 0x1f4a042c00b071a 0x1f241b1cc370e56 0x65c04287d70f86)))))) (q (q (q (q (q (w 0x2c707838f071a 0x211c4728d32810b 0x21600580850f7e 0xe3a1c2c00b11fd) (w 0x16842cf453b95aa 0xe340cb80228b7f 0x18647374023871e 0xc6c3f7461f85aa)) (q (w 0x23945fb463d9192 0x1182341c7f30016 0xa3415180a3014a 0x155c4af88831c76) (w 0x2c341831b1156 0x19a416a800514f6 0x18f41bd86190a8a 0x65c1b144618016))) (q (q (w 0x1d443e4838f071a 0xd8e00584610f86 0xd8c3f8831b11a1 0x2b221b1c3850016) (w 0x65c1c687f30542 0x1f4a1c2c00b071e 0xe1418d837b0c3e 0xd8c005849f0906)) (q (w 0x35843fb4085810a 0xc52042c0850016 0x2c011436386f6 0x208c3ae881d105a) (w 0xa744558ba68047 0x280436081f30562 0x35bc014802b061e 0x6741788adf0cb6)))) (q (q (q (w 0xb34167838f032e 0x120c01182ed071a 0x3132011c0850016 0xe34150838f032e) (w 0x22cc3c6800b11b6 0x2140118831110a 0x1f4c18d87b88047 0x8c3358d470016)) (q (w 0x2163098ca68053 0x16cc5978b071549 0x14345b3850d1246 0x7ce32186411aae) (w 0xa7600588ff16c5 0x7cc14e831b0fe1 0x2c47f800b0046 0x2c014853b0052))) (q (q (w 0xa622580c48047 0x23720f9c2750719 0x8c3fc800b0636 0x237c72f8023800a) (w 0x141c47e8d2a853b 0xdf4730430f8a82 0x53469f89670992 0x8c14e8b54870b)) (q (w 0x11861ee8a14853b 0x26b214ec29d11bd 0x236229dc61906f6 0x2c36988d315a2) (w 0xa763ea87f5053a 0x1e3c30fc3410e71 0x18f600a800d002e 0x1a0e46683411019))))) (q (q (q (q (w 0xdf4199828d0cd1 0x187e30f86ae851b 0x1a4c051846316e5 0x9040a5815f0582) (w 0x6c43d48333066a 0x24a20afc545051a 0x4b40af837b0652 0xb5c0708b530706)) (q (w 0x57e011863d01e6 0xce20d8cd3719f9 0xca417c81db16f6 0x2d4c0af81b106f6) (w 0xe0c09680f301c2 0x8c31e82d70906 0x293c71c415f8c2a 0x4b40d8c0470092))) (q (q (w 0x18545a9428d8706 0x99c07980e1051a 0x25820afc2d702be 0x122c01388150532) (w 0x26d409b89e31662 0x684005808b0722 0x212a146c02312ae 0x169419446959cb6)) (q (w 0x4b419981db05f2 0x3cc30f82d70706 0xa322d2c02301c2 0x255434a80a50af6) (w 0x187c0e685a506f6 0x18f416b80f301c2 0xa3601189570342 0x186434188c70d29)))) (q (q (q (w 0x8c4ab828d0c2e 0x3840d88b52851b 0x3cc1338383025a 0x19ea0d8c28d05ae) (w 0x2e4407087c509ee 0x6c430b86190652 0x57c146826701e6 0x57e1c1812d05ae)) (q (w 0x20b45ab85c70239 0x1a34279863313e2 0xb4c1688489167e 0x2da45d68c65158e) (w 0x8c00588190c1a 0x47640e88230eba 0x4720d8c37b0ad5 0xe143a581b10042))) (q (q (w 0xc3c14e82670ebe 0x8c5538a970046 0x2a5a08ec15f1062 0x47441581a1164a) (w 0x476011800b02be 0x57e28b8507081d 0x2eb20d8c5411c6d 0x24c2146c00b1646)) (q (w 0xe4146830f83de 0xe0c570828d8596 0x2a5c19f88851166 0xe1608e82e70046) (w 0x163c081899f1135 0x8c54b833f070a 0xb9c1c1812d0656 0x32ec2be411d823a)))))))) (q (q (q (q (q (q (q (w 0x1eec73287bc870b 0x1f1a2b5c0230682 0x2d5c15887eb133e 0xdec3dc800b0fa6) (w 0x1ef42b582d70c32 0xe0c08e88b50fae 0x16245c3411d8046 0x14f42b08a7509da)) (q (w 0x2bf44e386a50e4a 0x23244688299045e 0x25c4085810f1022 0x22c09b81311662) (w 0x474369800b0d8a 0x42c4da456b800a 0xd2c3fe86df0d4a 0xad44078759100e))) (q (q (w 0xe4401182ab0542 0x1b4c173862d0016 0x15ac1c845a5823a 0x15ae00585a5108e) (w 0x26d4150810b0d49 0x35543758e090722 0x3846078d311bba 0x99c079834b0dbe)) (q (w 0x18b4005856b048a 0x47401186d305ce 0x20b419e88108697 0x33da2b5c34b0046) (w 0x24fc146810b12e2 0x21f4455886f026e 0x15ac122882d108e 0xd2c5b6800b0722)))) (q (q (q (w 0x16960058da08ad7 0x41c0e7802511f5 0x24fc4988d6f0216 0x22c2d2886f026e) (w 0x16965b6800b0906 0x169430fc66b1c61 0x35b403145a5823a 0x2b4a31ec83d16da)) (q (w 0x13b411786450b6e 0x18f40868c211086 0x4c43698907108a 0xaac15087db0b4a) (w 0xe442b58b571c12 0xd2c08e800b000a 0x78c4d184388697 0x4b419487f1131a))) (q (q (w 0x211430688a710f2 0x10e63698ddd101e 0x1fc22b5c61f0239 0x20ac43c88a7051a) (w 0xe2c21c856b108a 0xd2c0cb819d0342 0xa74011800b0706 0xa363e9819d823a)) (q (w 0x1fc214ec2ab0721 0x15ac146800b16ae 0x42c08780628697 0x14362808b0262) (w 0xad4150800b16ae 0x2c14e834b0f7e 0xe440ce856b051a 0xcf43de40638016))))) (q (q (q (q (w 0x2b52146c7bb0117 0x4740ce80630c3e 0x29b4456864480c7 0x20446948267120e) (w 0x18643f983910546 0x67616e837b1a6e 0x6745ab829d17ed 0x47403187d3033b)) (q (w 0x2d5c3dc429d8016 0x18c005819d053a 0x17ac2f0419d823a 0x5845ef89ef0a96) (w 0xe2c56a88d10a76 0x1664335819d0342 0xdec19a86190906 0x47403182dd0046))) (q (q (w 0xcd406a86f282c3 0xae20cec2dd06f6 0x5840318383025a 0x19944c18272853b) (w 0xae633589a719ce 0xcf44078a6d1729 0x34dc0ce89531056 0x4740118383025a)) (q (w 0x18c16e837b0c32 0x67614e81a102c2 0x67456a82b90519 0xdec19a8161053a) (w 0x8c031861905ba 0x143fc8063823a 0x3cc0708744823b 0x205c0cec26702c3)))) (q (q (q (w 0x18c0118341053b 0x306c5af42b9800a 0x179c2f081e30326 0x1fe419480e105f2) (w 0x16841558391032e 0x155c6a3818d16ca 0x22dc0058383025a 0x205c15c88e305ae)) (q (w 0xe420c9c063000a 0x64c46b81a11352 0x18c002800b102e 0x64e0028063033a) (w 0x11ec27284d1193d 0x348469b83111b66 0x120c096864715d6 0x24a4471851905ae))) (q (q (w 0x2d5c0ca80e102c2 0x16842f3844b0016 0x155c5b282a3031a 0x238c6a381930ff2) (w 0x63600280630572 0x64e0d08b5711b9 0x1fe4005818d11ae 0x1414e800500c6)) (q (w 0x1403187d900c6 0x12c42648744831b 0x22c20cec2671ba6 0xe0c0c688331652) (w 0x64c00280630046 0x14031800b023a 0x2e20a8704800b 0x2bac69b89671321)))))) (q (q (q (q (q (w 0x186416e837b0c8e 0x18e21885c08047 0x47630184770d25 0x6361a88299190d) (w 0x64e1d883b30959 0xa76227845919c9 0xae602983c107d5 0xd2e16a831f0629)) (q (w 0xeea1d9c17b10dd 0x64a1e0c20303f6 0x32d46514193821e 0x3d4071875a8873) (w 0x196413b8c6a8a77 0x44c561454b8ca6 0x31b22b5c4ab0952 0x34469345a5898e))) (q (q (w 0x16d400d40cf819e 0x90419940d18b7a 0x15f42dc89908bd7 0x2b7230fcbb919aa) (w 0x352231ec7ff1716 0x9b233dcbff046a 0x26ea341c23b10fe 0x1a5665a863b09f2)) (q (w 0x1ba357c0f70f29 0x5c46ae406f8a12 0xd8e30c83628d63 0x1eaa360c2dd1281) (w 0x14b425746c59a06 0x25dc2ec88a48dcf 0x18245018655071a 0x1e622ecc62101f6)))) (q (q (q (w 0xa7c48d471984ce 0x24a43ad472b8566 0x2b458a477781c2 0x2b0c02b81328efb) (w 0xc2c4e7820b02fa 0x43c23484ad0d02 0x12ce25983d88f53 0x8923bbc0f30eed)) (q (w 0xacc11447e583d6 0x381a412c05b0fd7 0xeec24e48a3843a 0x74009801b076e) (w 0xaac2f348a5881e 0xe43058828918f 0x233e103893e8c17 0x1d9c3af833f0f1d))) (q (q (w 0x4e4066818091c3 0xc1c0bc8116819b 0x338467141178616 0xe8c0e2892c8273) (w 0xacc35241818756 0x7b447a41c5853e 0x4ec26048e583ca 0x30dc4dd413b8286)) (q (w 0x1d6a477ccb51b46 0x99c264880318ee 0x298428988589007 0x16ac662899491f7) (w 0x372c3ff88b911fb 0x1ffa47fc86310be 0x1e7c47f81eb1b96 0x14ee133853a91ff))))) (q (q (q (q (w 0x23f2485c8590ffe 0x242c47ec34303d6 0x38b2485c85f10c6 0xdc1e8875b085e) (w 0x150c1c0442f84ce 0x11fc69b83390662 0x1e403984c90362 0xb940a680d302d2)) (q (w 0x8d423182c48363 0x200c1378271086e 0x8040b4814f1542 0x10bc0d8875b00ee) (w 0x2b920d8c76704ce 0x6c4162c7ff1172 0x120c42989b1032a 0x218c47d88ff1216))) (q (q (w 0x26ec2d1885e8363 0x26042468d2f083a 0x13dc559818315fa 0x2154427853b10b2) (w 0x218c0d8885d0eca 0x3dc40d4183858a 0x73416341b18306 0x4cc4f1875b1842)) (q (w 0x17453c80f305f6 0x3a427b879f0652 0x2164431877701c2 0x214c0c1881b0362) (w 0x92c1268ab88307 0x5c413e8d5c8363 0xb161c682250456 0x2a198c4570abd)))) (q (q (q (w 0x18ec2f386250aba 0x2e2d58c8f0c6e 0x90a1c0c67b02d1 0x1242217c25b0506) (w 0x5cc473443786d6 0x118e08581310c5e 0x24aa248c2d71a6d 0x352a29dc2d7029e)) (q (w 0x13c4229454385ae 0x19442e285610ac6 0x1dde1ad8b4a8ca3 0x29ca401c2a71345) (w 0x13c431a48fb8b56 0x2c4e048ff8c4a 0x2bc0128d669217 0x4dc1c7839302f2))) (q (q (w 0x250617881a10262 0x325a4a5c3bd1771 0x9b221cc43918ce 0x2ffc33d823502b6) (w 0x68419e89c892a3 0xe9415f892c92af 0x56433d49718756 0x264614085e492fb)) (q (w 0x152e646854b0bc1 0x196c4cac02b05e1 0x26a62db890c934f 0x26b622d82b30bcd) (w 0x26d61b282dd0665 0x37aa4e0c32b064e 0xfa24e5c8f7006e 0x37944ef4a15815a))))))) (q (q (q (q (q (q (w 0x277c2bb8de49457 0xdc43368664946f 0x9cc19a4a438c32 0x9ca539c01905c6) (w 0x1c24199833705ca 0x29d6331866514e6 0x1e4a53dc2c50725 0x131c13084bd1846)) (q (w 0x12c02389cf0efe 0xd0c21c42618c1a 0x2a5e3388d468873 0x543a980670f0d) (w 0x1d8a550c017001a 0x3ac3a34ac78c3a 0xd943ad8aa11593 0x5400682dd063a))) (q (q (w 0x1245278793002e 0x3dc1954ad1808e 0x1d6c4ad80051242 0x26400b8015001a) (w 0x2b441cb80910136 0x11c024831d06ca 0x54006874705ba 0x141ac4ad1802e)) (q (w 0x1d8c5638ad086b3 0x2b1e64087868ec7 0x1e1c590829d07d1 0x1dc42998111094e) (w 0xec524877f0eae 0x12c024876b0eea 0x245a253c17b0ec6 0x2b4602580470c36)))) (q (q (q (w 0x5c00680151591 0x34065874695ab 0x2b761738017002a 0x11c4e18a4b0ac1) (w 0x2c9c39c4a4b8096 0x1d6c583c33d15ff 0x23e40b281bb11c2 0x2b5456e875f0202)) (q (w 0x1d8c00b8015001a 0x2c5c69e8a408203 0x157c3c980b5055e 0x12f409d85270c2e) (w 0x122437f877f08ce 0x1dd401d8a4b1386 0x4b43e2860d0096 0x5143b180170ea6))) (q (q (w 0x5402280470202 0x2bfa080c00d15aa 0x3400a875703d6 0x13dc3c7813b802e) (w 0x1d7c498810109da 0x1d8c56a875315ba 0x5c00680150f8a 0x1a0408789b68203)) (q (w 0x17fc56089f6855f 0x1bfe04c804b008e 0x24c401281cf13cd 0xc2c13e8c1d0ebe) (w 0x12ac47385fb08e2 0x4c43a380ad0ab2 0x43c23182af0266 0x183400b800d002a))))) (q (q (q (q (w 0xd3c43d49b78ec6 0x186c6c149f79732 0x13dc3b3878f0dfe 0x1f145688753000a) (w 0x13b400b800d002a 0x1bfc4db877e8dff 0x256c00680150f8a 0x1e1a37fc0170202)) (q (w 0x30ec22989b78b8a 0x157c25585f308de 0x1dac01d852d06ba 0x43c165830b04fa) (w 0x292e3b1860d1966 0x130456ecd450ea5 0x340238015122e 0x1dfa57fc04b002e))) (q (q (w 0x1f143c98a4b15a2 0x4044ad800d002a 0x2bfa525c6ff002e 0x6841b04ad18c2e) (w 0x4cc098827d015a 0x43c2318cb30616 0x292c3248ad10efe 0xec3af80ff0596)) (q (w 0x3400a87c50eea 0x183400b810112b6 0x1d1a525c6ff0ec6 0x544e18ad1983a) (w 0x31fa57fc017001a 0x11c00a891715ba 0xbec0258017001a 0x137c4fb49178ec6)))) (q (q (q (w 0x1e4c35085510912 0x245c3a38617183a 0x292c57f877f097a 0x5404c804b008e) (w 0x1bfc00b8101001a 0x137e0cf8e1e8203 0x1bfe080849f09a5 0x1d5c3548a9d0f0d)) (q (w 0x5c3e28199033e 0x245e3b8800d002a 0x1dd401d864906c1 0xc2c13e891686c3) (w 0x1bfc3b1860d0612 0x15f248bc01712b6 0x5a419b807d04ca 0x154424b84990802))) (q (q (w 0x24400683610d42 0xd861a781e30132 0xd8413b82290ead 0x4043b189310606) (w 0x1dd40f78a8886c3 0x24fc3ab87630ed6 0x6640cf819506c2 0x543e287470342)) (q (w 0x245c498812f001a 0x4be3b1801712b6 0x4bc1b0c61b0989 0x1dfc025804708ea) (w 0xc9c39b412f8dfe 0x125e3b182fb0eae 0x4be080812f09a9 0x1d1c08080f709a9)))))) (q (q (q (q (q (w 0x1d7c00b800d002a 0x149c563412f825e 0x12c023861b098a 0x5c00680150f8a) (w 0x1dfc3b8812f08ea 0x2c9c3c7412f8dfe 0x40409784d48933 0x40424184d4825f)) (q (w 0x248423a8360898b 0x12c0238527098a 0x24404d86ff0efe 0x14c3b843618132) (w 0xbfc26f89e70266 0xd8469e865706ba 0x256c00680150f8a 0xb442fa860d002e))) (q (q (w 0xd863b1812f05a6 0xb240808df709a9 0x1d1437f877f0c2e 0x5c006801506c2) (w 0x23e43af4101825e 0xd8656a8100825f 0x2be11280af044d 0xa3a262c0170195)) (q (w 0x7ac29087390b76 0x341b087570276 0x24c40f18017002a 0x1d1c3b18101098a) (w 0x4ee0068015002e 0x24c2147c5f5130d 0xec4dd84d59a5e 0x1d8c559876b0eea)))) (q (q (q (w 0x1f1409d878f09ee 0x1d4c0808747098a 0x5c00a800d06c2 0x18d42d187868203) (w 0xd843a984f70c46 0x3409d878f0f8a 0x26022a8c015002e 0x4ec3c784f7083a)) (q (w 0x5c3e283610ea6 0x402350c00d002a 0x1d5c2a886a115fa 0x5c3e283610ea6) (w 0x13dc246800d002a 0x1e3c3e283610ea6 0x5400b800d0276 0x1dc44cf87568203))) (q (q (w 0xb9c262895b021e 0x5400b87470ec6 0xc940a2413b801a 0x11402384cb0392) (w 0xccc2ce85d4808b 0x12416b861b0b0e 0x4ec3bf809b0096 0x129c18341458c92)) (q (w 0x2d41f583c3187a 0x20c02c8133026e 0x1d8c306876b0076 0xd8639087710b86) (w 0x4dc13f80531b59 0x1afc1b081ab0d4a 0x2cd439087250e52 0x1d8c30686550076))))) (q (q (q (q (w 0x155c3ba876b167a 0x280c60381010ee2 0x51454b834f0f1e 0x18343b58775167a) (w 0x1dfc022895b0aae 0x1d1c3b181010276 0x1d9c0068015002e 0x11421b8744808b)) (q (w 0x5c080813b0efe 0x1163b3800d002a 0x12f42a28aa10f25 0x114002874f0996) (w 0x11c241813b0efe 0x1d1a022c1010096 0x5c006801501ee 0x26c04c80451242))) (q (q (w 0x1d8c09780458122 0x4be22c85e4808f 0x2e2209dc4f314a9 0x19542ef85e1016e) (w 0x1cb44dd85c50b46 0x1dac3ba803b1a5e 0x7bc0f386210ec6 0x16242ea8586816f)) (q (w 0x51604d804b0092 0xd863b587751535 0xd3c2de8d37081d 0x51432a86010afa) (w 0xef41b085890b8a 0x2dc2368c250bfa 0x2f743ab81e70276 0x1e1c1a186210e72)))) (q (q (q (w 0x19c4337878f0f26 0x1d9c1658101002e 0x78c00a800d008e 0x1834022875f1262) (w 0x19dc1d240b78ec6 0x1954329834f0a4e 0x1dac3ba8b3d136e 0x70c3b1860d0aae)) (q (w 0x5400680ff0ece 0x57c05b80450906 0x179a0a2c1010b12 0x1ce424c87870b46) (w 0x15d43ab844b03d6 0xe9c1d282950286 0x57c0a2874506d6 0x1d9c0e180170b12))) (q (q (w 0x5400680ff0202 0x1143af89310906 0x23d20a2c0b70ec6 0x1ce408884990276) (w 0x149c0f581e712da 0x13b401585710eae 0x270c4938143167e 0xdac3bf83a508d2)) (q (w 0x1dd401d8017086e 0x4043b381c30ed6 0x120c00a800d01fe 0x1d8c022875f1262) (w 0x2aca1b0c145016e 0x2f7447a85e70c66 0x190c3c787870276 0x1d5c22581e703de))))))))) (q (q (q (q (q (q (q (q (w 0xe9414a81430aea 0x70c023803b074e 0x5400680ff0ece 0x51405b89310906) (w 0x1dac1b08793167a 0x1d7c08085570eea 0x2eca023c763008a 0x11a449381110786)) (q (w 0x15c4265877f0ee2 0x195c0e78527163e 0x11c1a7886f127e 0x3fc3b381c30076) (w 0x24c42418015001a 0x1e4c59e8145016e 0x155c3ba876b06c2 0x1834022875f0202))) (q (q (w 0x14643c740478ec6 0x1d7c080804714c2 0xc9c1d24047808a 0x4c43be8132816f) (w 0x125a01dc7750076 0x7bc181896100ae 0x1d5c498803b03ce 0xd742ab876b0eea)) (q (w 0x2dc337879306b6 0x98417d81c3069e 0x1e3c00b80eb12b6 0x2640238921152e) (w 0x4043b380910136 0x1d8c022875f0596 0x5c00680150e8e 0x5400b87468077)))) (q (q (q (w 0x1246d24047801a 0x26a439c40498096 0x23e4470833d1542 0x3400a80490f26) (w 0x1d8c022875f002e 0x126023803b0706 0x3400a8b0711c1 0x57c1c1875f002e)) (q (w 0xec023804905da 0x404022875f0596 0xb5c495400d8ec6 0x5e30480fa802b) (w 0x10e2006c00d0f15 0x63c260403b8c42 0x11e22782b8808b 0x1bac1d68b071281))) (q (q (w 0x18b420588570e4e 0x343ad80050ea6 0x12e15385e08093 0x35d43b4886b0525) (w 0x169436987490e8a 0x1d1c42b80490f8a 0x1d4c1dd83b70816 0x34316875b000a)) (q (w 0x2aac45240498e96 0x2462048c557099a 0x394c3b440998cd6 0x1e8c1dd8db50596) (w 0x3407b874b0132 0x1d1c3bd80050ea6 0x365c17840998e8a 0xedc6b2833f0b42))))) (q (q (q (q (w 0x14568409b801a 0x1e8c04d81018e96 0x1456880488137 0x26a0a2c3830093) (w 0x1f12024c3830092 0x1bac1d689410132 0xcfc024812d0e4e 0x5143d140498202)) (q (w 0x19c00f40498092 0x5c06480910ea6 0xffc204840b0c92 0x34024877b0706) (w 0x14c458b8560802f 0x2666e687be8123 0x8d4197802f0145 0x27344f2827111da))) (q (q (w 0x109c21880770296 0xa24515402f801a 0xd8c69a88831892 0x26e00682dd0646) (w 0x35430c866d0dc9 0x34d46248a4f0136 0x26e4cb888305ba 0x236c1a18cc505d5)) (q (w 0x20b43f981eb0136 0x16844088c490696 0x220c16e8d350c32 0x30407a88be8137) (w 0x1f4c4b38bff003e 0x26c12f89e90aee 0x326006888310be 0x40600689030985)))) (q (q (q (w 0xb740648af11059 0x32642f809b11b2 0x236c52184e71a51 0x265c04d82450192) (w 0x14345c9409b90be 0x19b453186430862 0x13dc31d40c986d6 0x15d40a18326828b)) (q (w 0x298c1d285c10852 0x514468866f0386 0xdac2d088110686 0x130a0afc8db05ce) (w 0x288c468418f8386 0xe040a589cd031e 0x57c4f4801f00ee 0x259c06488db14c2))) (q (q (w 0xdac04d85a10fa6 0x32600688bf10be 0x22fc4688a3311b5 0x97c11a810082bf) (w 0x57c21b83ec8203 0x2e4a00ac2d7002a 0x545608431145a 0x32441682d71a6a)) (q (w 0x2e4a00ac85f06d6 0x1f4a064c43114fa 0xb8c38482650702 0x21ec19a86630192) (w 0x326006836b14c6 0xcbc12a847513f1 0x57e42f80150192 0x90c19380f714e5)))))) (q (q (q (q (q (w 0x15a41d283a70506 0x298c0af8101099a 0x217c1b5809b002a 0x56407580b68203) (w 0x4044ba827301ee 0x139c5c98431085a 0x26c00a80c914c6 0xdac52f885f06d6)) (q (w 0x3d413940b790be 0xb8c1728665003e 0x2dc6a583370c02 0x2de00a885f06d6) (w 0xbb2064c0f50fa5 0x57e16581018686 0x99c40880f7105a 0x1f4c4b380f5003e))) (q (q (w 0x23aa0c7c8db06d6 0x340514255801a 0x986006892c8147 0x2552139c00d1279) (w 0x341b642b9801a 0x30600680c0865f 0x21da1b0c00d13bd 0x341ff4363801a)) (q (w 0xfb6006887e86db 0x102a1ddc00d0775 0x3420443ff801a 0xede00683b68813) (w 0x23da205c00d1399 0x34571440f801a 0x10c60068b52885b 0x30fa21cc00d18ad)))) (q (q (q (w 0x345ff4497801a 0x129e0068c348933 0x2be20b6c00d02d9 0x346b544bd801a) (w 0x130e0068e008983 0x602011c00d0045 0x3430f4181801a 0x6b600681ac898b)) (q (w 0xf022a8c00d0cf5 0x3434143c1801a 0xe0600683808ad3 0x25c22bbc00d12a1) (w 0x344be45a5801a 0x18ee00689ca8c3f 0x63a006c00d146d 0x211c00a80b70cda))) (q (q (w 0x5642f836b0136 0x26e2d0897711b9 0x2e4a05bc34312ed 0x23c20c7c51b0a12) (w 0x7a33bc8d11676 0x20b233dc2e305ca 0x99c40880b701ee 0x19ec2d0801f0312)) (q (w 0x5343e9468391b6 0x399c2cd840d0d06 0x24422cdc8dd0cf6 0x2d9c2cd468388ea) (w 0xda42a9459b881a 0x1a0c3e98d370c9a 0x19ec5b386770aae 0x217c064859b031e))))) (q (q (q (q (w 0x38c3e9418f802a 0x1f4c133881086d3 0x7c04d85538686 0x99c0c4409b86d2) (w 0x236a1b4c019046e 0x3dc3e9409b8136 0x32404d859b905a 0x8a200ac015031e)) (q (w 0x102a04dc227048e 0x3262d281810366 0x6064838dd31a29 0x99c17280e70f89) (w 0x91400287af101e 0x28245ca41b38fa2 0x16ec0d987d11ba6 0xe405888d70c2a))) (q (q (w 0xe4c0f582c48367 0x229c3f88677867a 0x6cc40780050556 0xe446a80b116ca) (w 0xd3c46741b3917a 0x1a8608f83128cf7 0x28fc14a87e5101d 0x40c09881950742)) (q (w 0x81c30e8d0f062e 0x265c1b2812d14a6 0xa9c3f246d385ba 0x1bfe4cf88948dcb) (w 0x2c9c13884331159 0x195a39bc1e30b76 0x14452e862f02f6 0xa7c2fa82cd059e)))) (q (q (q (w 0x89417780af044e 0x27a439b40af8072 0x203c53686ff015e 0xb7442e83650dca) (w 0x2c5c0d540af8c3a 0xbbc44385f50d72 0x4cc02b821d00a2 0x81c38881030262)) (q (w 0xe43c08879015e 0xe7416e885d06ca 0x1fc459d88450da6 0x6cc42e88d5123e) (w 0x203c0c087d0815f 0x2bc49881e303d6 0x2f02057c8d50fe2 0x203c59385bb09da))) (q (q (w 0x1b020c0c1e303d6 0x3440786e5040e 0x24c4422832306ca 0x1bfe3868c988da7) (w 0x2bc3d781810da5 0x1fc442e8b3b117a 0x203a057c8d50366 0xcd20c0c1eb1246)) (q (w 0xd9469b41b384c2 0x16cc2dc8b2f0fa2 0x1c3649b89d48da7 0x1fc4057818111a9) (w 0x1c3416486d28e6f 0x2bc46a873705de 0x1cdc49846d3917a 0x2682369c6d3108a))))))) (q (q (q (q (q (q (w 0x1ebc17887d1067a 0x22f4369885d000a 0x1fc446a80af0302 0x60628f8022815f) (w 0x1f42369c61919fd 0x331c40785bb121a 0x1c3605788d50fe2 0x27d239bcaab0c89)) (q (w 0x9bc66d8915057e 0x1d3e11d8645121a 0x1cdc3a780cf0871 0x187439847378b76) (w 0x17244ff893e8e63 0x1cdc057474f86b6 0x1c36386885d11aa 0x1b02057c129015d))) (q (q (w 0x2252094c20706ca 0x7ac3d788d118b6 0x1c3440780af0fe2 0x20ac0768e16815f) (w 0xd441c846c1815e 0x3dc45e470d8542 0x1f1239bc7af000a 0x1ebc07683211252)) (q (w 0x2bc41588bd000a 0x1d5c00c816c8eaf 0x1ebc057882b0c32 0x13123abc8bd000a) (w 0xb5c23e83c11202 0x131630a8db308ce 0x264c6a8865f1c81 0x131424083350672)))) (q (q (q (w 0x20ac30a82d71b66 0x1d5c45e88d5015e 0x4b439b87d0898b 0x1eba39bc0af1056) (w 0x20ac262873701e2 0x2a3455544c5815e 0x22f41c188d51896 0x131446b86090162)) (q (w 0x20ac07b87d08163 0x16cc55544c5815e 0x235239bc6430c82 0x1d5e46a85b90c8a) (w 0x124632183990921 0x20ac19289290d81 0x124471246c1815e 0x21745758b2f0fa2))) (q (q (w 0x2354057882b0162 0x1b0442e44918eae 0x2ce441546c18162 0x235440785ed015e) (w 0x131445e849109da 0x96421182508bdb 0x82c02b83470462 0x268c5d782250456)) (q (w 0x9464d98bb88463 0x1b74118825983c6 0x2acc342869b0da2 0x1e0443c8baf1346) (w 0x22f427680af0162 0xa9c36087af098a 0x2cbc2c487f10bda 0x124446a85210a1a))))) (q (q (q (q (w 0x211418f8e248463 0x20ac058885d0462 0x234c46887d1015e 0x2c608f8138815f) (w 0x102c12e814b0701 0x23f4468411f87da 0x8c6057880f0fe2 0x8540f044239bfe)) (q (w 0xd04002890a8923 0x25844cf44c5854e 0x1442e8b85108a 0x229c43c80f7117a) (w 0x9fc55c81ed03c6 0x16ac2f0805d0452 0x1ebc47d8459054e 0x203c118882b0846))) (q (q (w 0x1fc40e687d1015e 0x20aa211c8d1112a 0x8c6211823117be 0x108e30a82151739) (w 0xe8a2f6c23b14a1 0x6bc24c840b06ce 0x21743e886c18b4a 0x18b4339823100ce)) (q (w 0x2bc45e88d10c92 0x1d5e71082308da3 0x29ac2bb85bd165d 0xb744458365074e) (w 0x3023afc231064e 0x298408f875f0376 0x1b443e887571056 0x1924118862d0ce6)))) (q (q (q (w 0x2344033885d015e 0x289459746d1917a 0xb40a5814f0146 0x1d5e11880770702) (w 0x1f12368c6d111a5 0xdac4f489670402 0x1d7e36888d70462 0x6bc24c840b1a71)) (q (w 0x9a61f682688ec7 0x222c29d8dd5064d 0x97c25387571462 0x8ec3b180af0c5a) (w 0x1dc3af8269046a 0xdac4f489670f8a 0x28e411886d111ae 0x27a44b387c50ebe))) (q (q (w 0x1b4446b823106d6 0xd7c3e840af8fa2 0x217400287af0462 0x36aa057c8bd015e) (w 0x333461b809f191e 0x38aa134c33f135e 0x1f44057823104ce 0x4be159812e815f)) (q (w 0x1954329835b14ad 0xd7e3178cea8463 0xfb613384c10985 0x22fa253c5b71411) (w 0x2db44a044c199ea 0x14ee19f81a1169e 0xfa2368cc630791 0x3ac3e4475780ba)))))) (q (q (q (q (q (w 0x22ac1588b608ebf 0x98c45b843710aa 0x21bc41e42638072 0xa440da81030246) (w 0x15144a98dc3069e 0x2a120dac61b116e 0x19c42a85df0ce2 0x10ec13188ab036a)) (q (w 0x88417741b58882 0x2c4445585f518c2 0xfcc0da80af0882 0x1e9c1f4875f113e) (w 0xe421d843d0eae 0x157c5a1893884c7 0x10ec4558c170bbe 0x2f3221bc43f0882))) (q (q (w 0x98c21b88b309ee 0x227c1f981b5015e 0xe43ab87a70ebe 0x6d63f4843d0876) (w 0x98e04e809306c5 0x2ba1b1c671015d 0x19bc05741c38386 0x10de33580ae87e7)) (q (w 0x2ba21fc511015d 0x159c0574441899a 0x144628c80ae899b 0x2ba0e0c1c1015d) (w 0x144c05741bd837a 0x145628a80ae8a27 0x2ba28bc517015d 0x1514057450f8a1e)))) (q (q (q (w 0x15062a080ae8a33 0x2ba2a2c549015d 0x132c05745478a8e 0x131e26380ae8997) (w 0x2ba0e4c1c9015d 0x141405745038a06 0x141e28380ae8a0b 0x2ba0dbc1b7015d)) (q (w 0x15d405741cb8396 0x159e2b880ae8a93 0x2ba2b8c573015d 0x155c2a740af8ade) (w 0x11962ab84648a9f 0x148a269c55709a5 0x155c29245238aae 0x133e2ab84ce8a4b))) (q (q (w 0x35fa2abc5570ce5 0x142c326456f887e 0x15d630786e68ae7 0x5d2307c2451941) (w 0x18443bb41758c22 0x19ae0b88e548c9b 0x15aa337c37b12f1 0x39bc53a456b8c26)) (q (w 0x8c630882308ce3 0x29da2a5cbc50a95 0xac43f446738a32 0x1e9a373c8ab16c2) (w 0xa9c39380dd1572 0x263440381e30406 0x1fa4455892915de 0x1c9e44681b51046))))) (q (q (q (q (w 0x1c9c19287570f4d 0x208c3f4843d0876 0x1b9c42a888d036a 0x1e6400287fe836b) (w 0x384133877a8877 0x10ec074800501e6 0x13a4302443d81d2 0x139627286048dcf)) (q (w 0x40c05989d10631 0x1c9e02b8133026e 0x5a3afc01d1b7d 0x2abc00d801d0026) (w 0x299a3b1c5b9002f 0x16c3544767813a 0x1dae22a83e307d6 0x295a3b8c0fb10c1))) (q (q (w 0x1dd65988469167e 0x3e00780190409 0x25823bbc1b51315 0x6d44b7477d836a) (w 0x1e060da8ab68eff 0x26ea345c1b50d15 0x6d45444787836a 0x1a7e0da869e8f17)) (q (w 0x271a047c1b5011d 0x6d4352478f836a 0x1a3e0da868e8d4b 0x1cba3c9c1b513e1) (w 0x6d4344472f836a 0x19fe0da867e8d13 0x1c121fdc1b507f5 0x6d448d4705836a)))) (q (q (q (w 0x1ebe0da8b888f4f 0x2c623e2c1b515b1 0x6d45d647c9836a 0x1f960da8b148fa3) (w 0x4223f4c1b51589 0x6d461c4109836a 0x201e0da8c428fe3 0x328a407c1b51961)) (q (w 0x6d46764823836a 0x20f60da8acc9057 0x32a215bc1b5056d 0x6d45204845836a) (w 0x21760da898890ab 0x31aa43bc1b51b1d 0x6d438e4879836a 0x21fe0da8e288e3b))) (q (q (w 0x2cf2446c1b51b6d 0x6d45d34895836a 0x229e0da8b20913f 0x2392455c1b511e9) (w 0x6d435848b3836a 0x1cae0da872a8d63 0x71245bc1b511dd 0x6d434a41c5836a)) (q (w 0x22f60da89408d2b 0x2a467c1b514f5 0x6d401d400b836a 0xa160da82848077) (w 0x19da162c1b50589 0x6d42624677836a 0x6d60da8268898b 0x3072134c0ad0fc9)))))))) (q (q (q (q (q (q (w 0x16ac53448d1943e 0x209c468885091a7 0x16cc58d864091ab 0xd04005839291af) (w 0xef42bd84868017 0x1bc637887868af7 0x17d469581191a6d 0x334401c82ef0592)) (q (w 0x2bac3238ad308ee 0x1efc2248db9109a 0x255c41a862d0906 0xcd208cc2451032) (w 0xb5c7338d771b12 0x62404e8cee8893 0x1be439248e182ae 0x239616a82928df3))) (q (q (w 0xd2a475caef102d 0x24c0584217842e 0xd2e19f83588163 0x23b62828515002d) (w 0x1992477c56f0c85 0xe9a478c6170a32 0x24a43a948f58386 0x23de19280dd01da)) (q (w 0x2142481c43711dd 0x12c43a9490b8a42 0x5a2488c26705ca 0x111a485cb011216) (w 0x11fa0b2c24502ca 0x1d4c05188690322 0x1dc0b3807300f2 0xce411a81651216)))) (q (q (q (w 0x209c6cf89111a4e 0x5961c182671c8e 0x2ba0c8c3830651 0xa8c23d8acf09a2) (w 0xc443f68db309ca 0x1f442880bd0322 0xbe407484350f56 0x25c00881db0c8a)) (q (w 0xce4145834f0486 0x230c19e882705ae 0x2f60b2880b0682 0x103473388d50c89) (w 0xb5c05e83118806 0xd04461833d104e 0x9ca05ec1651016 0x209c16b80bd0176))) (q (q (w 0x2ee0b2880b067a 0x2c6a05ec3111185 0x190c17c819106f6 0x2f4121809703b6) (w 0x2541c181ad0382 0x2f641388c30672 0x2f448588d102d1 0xd0419e88c3104e)) (q (w 0x2f605d81651016 0x2ec05e82731601 0x28a05dc14f1a6e 0x1f3205ec1b70396) (w 0xcc2be41659c8e 0x64640384aa8067 0x18fa0dbc2071339 0x98419941c18a2a))))) (q (q (q (q (w 0x9ce4948c1c8397 0x19042d08a131121 0x1fb40b2880b054e 0xa9c50942f9917e) (w 0x9ca21ac5ab0623 0x10d44484273863e 0x202c3f682f91186 0x190a17cc8bf02ca)) (q (w 0x16e40e044478a0a 0xdac47886708383 0x185417c816505ae 0x2164260800a88ff) (w 0x594405887108fe 0x22fc17c88ef1186 0x13062d585e088ff 0xa9c17c88ef1186))) (q (q (w 0x13460b2880b117e 0x139602e877d0265 0x179c3d584591346 0x9cc42088f7175e) (w 0x9ce15385ab10e2 0x9cc42c834112ed 0x202c2d584d10b92 0x1f3447788c3117e)) (q (w 0x22443f6816505f2 0x8aa0b2c47f118a 0x1e9a027c2b3009e 0x391c405427389e2) (w 0xe3217cc3410f9a 0x10fc31f447f86a2 0x18fe4d78c8889a3 0x10fa403c2410311)))) (q (q (q (w 0x23464918b271636 0x294a46acaeb1a41 0x176e1b289970bb6 0x23be4718a611189) (w 0x23ba485cb010a16 0x242c690851d0a42 0x21941c081611066 0x16d42b448ef84ce)) (q (w 0x242e2868cfa8ad3 0x11630182db0089 0x27b23f5c0570fd5 0xd0c05049118072) (w 0x5340178744922b 0xbe0a78d2104ce 0x15441c1816711dd 0x314051402f805e))) (q (q (w 0xb413882350852 0x52c3a2803513ca 0x99c03c8169029a 0x59e20781b2805b) (w 0x53c1c0807300ee 0x47c30f802d1a42 0x1dc2b4402d805e 0x100c20684c90e8a)) (q (w 0x1ea016c267005a 0x17b4135857d057e 0x9c2017c23b0b6a 0x28a038c2bf00e2) (w 0x1ee17281b302a2 0xc320a8c92902c1 0xb43ec430d85b6 0x1efa1c0c62d13e6)))))) (q (q (q (q (q (w 0x386a2a8c8191a9a 0x1a2454c456981ca 0x195418485c502f6 0x195230fc6211406) (w 0x2b43f28c8d06b6 0x43c23181310266 0x4ca477c7510f86 0x1f4a134c13104d2)) (q (w 0x23cc2b4491780ce 0x191457483329237 0x24861aa85d8923f 0x12fc495c52d1b61) (w 0x389c15d44bf8a5a 0x1b541ef8229044e 0x215434f868b0ac6 0x44418187b9097e))) (q (q (w 0x4b41c184a90956 0x14b469e87510f86 0x24b64a4835d0c12 0x24de114809b0575) (w 0x75c0f28d2f0689 0x18dc49b80550d0a 0x11a42c58595091e 0x30ec49685cd0bee)) (q (w 0x1b7c36a874110f2 0x1a2c64085610832 0x1a9434f808f0d1e 0xc0c3ca84bf10aa) (w 0x14b4087811105fe 0xd6c1ae87510f86 0xfaa496c3550f82 0x11546648c8d0836)))) (q (q (q (w 0x1f0c45387510fa6 0x106c01586d0926f 0x24ac19883eb0456 0x824453893708ae) (w 0x11c4237830b1876 0x12ac4b685fb0be6 0x14b4306835d125a 0x13a22bc7510f86)) (q (w 0x21e445587010056 0x114c2af83eb0836 0xc1c13f8209114e 0x18a431381130222) (w 0x2524473865912d2 0x18343a887c308ae 0x179c2e6404f8a5a 0x1bdc397873d083e))) (q (q (w 0x114c1ea855f0dea 0x17cc31486270952 0x36344a486591256 0x115e040852d093e) (w 0x158a368c0b50abd 0x93a055c0a90156 0x73c0e98931068e 0x14041e185b10d0a)) (q (w 0x1b8c2f3871b0e66 0x1c04344867f0f0e 0x2a41f5841b0f26 0x115c4958cb70346) (w 0x157c2b181111ab6 0x25a4183827f08a6 0x196431388e70226 0x18a4707849f1b1a))))) (w 0x2a6296860d1292 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,5704785945),(5,37783101205456477013540909),(6,106115154419865),(7,98967590576275),(9,128657491853445),(10,130306422997056),(11,9335106463470297022591),(13,128657491853459),(14,128657491853475),(15,89070240825456),(17,1148557007965839517),(20,6493974569610130817105),(22,1144020419835306110),(23,1058452026915324060),(25,129756600500365),(28,974901),(29,38388006895668354980618246),(34,609131789255658049714836103320),(35,508949093989687301),(36,729663412841750553),(37,508967238280519721),(38,515036254982392440543783493668),(39,386275680116360373080045314089),(47,9740061028098951421956),(48,79791760641907464358526992),(49,1135037413930541228),(50,62870636594534725597626501),(51,69826572361793),(52,10201669764),(55,9335106465120168116248),(56,8707732492637753712773),(61,106114550227088),(66,391851654649405465),(69,810733699196231725),(70,609124534778335603160186552470),(71,1823983139865886726),(72,4686022498754461663263),(75,1139539363417579677),(76,100066497314860),(77,274744319032999944),(79,563012081533165628),(80,563003285440004149),(81,11678236816),(83,29017208250474767954673670),(84,38387859321727310780358673),(85,53332622319629),(87,8191345279406278180960),(88,7969822202790015131801),(91,572025879400980525),(93,626463856389247534350094311485),(94,106114550341728),(95,1144053402029522988),(96,435807185773673309542933856309),(100,1153027619828375705),(101,89070979194932),(102,12215132311),(103,15772000403),(104,130306759041171),(106,117658147291287),(107,963871487609299096),(125,8523808833),(126,116559172567192),(128,68723033915437),(130,4990022472863264961743147561582738),(132,215421515808933400127878594564),(138,10256632915856673923090),(139,688330328327437770552456183826),(140,5131977047193374318548012321054745),(141,1067457577238233255),(142,1108014165489508556),(143,990898032773275805),(146,1053962173263577112),(148,106115221610535),(149,963857191877664914),(151,508967235931676689),(156,7969822190145161576592),(157,8389353557),(162,563009333559468092),(168,1144015472569852030),(170,14698250387),(175,68723168157741),(176,1144013822027341950),(178,140751716917332),(179,986394431602163844),(182,135252078248089),(186,571991241227755547),(187,968373437633699960),(192,1148557007496077469),(193,9298023790596242014249),(194,5608319165645246038040),(195,572025879736582189),(196,981882586711425170),(198,562985691240587309),(199,1139541012147732544),(200,2393586804932192447348930187935748),(201,531472589282271257),(206,9372085512311974109310),(214,95668317429913),(216,4021719004379605180441),(217,106114818719888),(218,2535581000597446228728349142097926),(219,135255902707751),(222,88521223381088),(224,140754468577376),(225,106113677893728),(226,14794797680813739851782),(227,1139539909952176268),(228,106113677860960),(229,106114818850960),(236,508942496047505425),(249,292768064666460199),(250,563009882509778981),(251,6641336832673469333552),(254,85770296467501),(262,1324083581899038754),(263,572019280787808280),(267,9076667383459068944559),(268,100067236438178),(271,508960088569380881),(273,2398315445104255746056),(278,508960090381090833),(279,1148557007898992797),(280,21103969159436033373218885482261381126),(296,1139539909347606613),(298,6420241650806150021252),(300,1139539904515711013),(304,12953575568),(305,106114281889949),(307,11611168925),(308,29016581061174612226916358),(313,20771337609745775542059099254297853958),(322,309519165554800374554386833414),(326,810742501396193341),(327,563009333559468083),(329,14094360754),(334,172883050800909705851671127187664360685574),(343,3579087232899458981913),(347,158471136067117589551607054342),(348,17114325136),(352,12886352044),(354,237704134801187234674385362968),(355,25692736069540179337207812),(380,7822234707510518358077),(382,508942496181952557),(386,34088551759894),(390,135254360105107),(391,30240126869509),(392,4169450602749327941673),(393,855785096552431766),(397,508942496182009897),(406,118779396986073865080848388),(407,106115691372688),(408,436900847076057105),(421,7821991513130707460149),(428,954832945695694908),(431,4686022498754461163545),(432,869295345007591577),(433,141304224292960),(436,119858714222755),(438,112710814679172),(443,959366237305110552),(444,4353931535042644164655),(448,9371815253450156384309),(450,981892482517467299),(459,1107986675685179542),(468,1139539363417530501),(470,89070240825411),(473,427876053152079903),(474,222108463161378),(475,108312768168068),(476,109412279795844),(477,116009349562500),(480,116010624786578),(482,4990007617582793217391283436707893),(483,1459208065542299652),(484,1459212463857246212),(485,128657491927237),(486,1053962172793847941),(488,116561924366468),(490,21878079559),(491,21878194247),(492,1753287),(502,990910679572914333),(503,9335119983066211352600),(505,141304358510688),(506,1148535566952284338),(509,1824016129241743426),(510,139103926198485),(511,129203489095812),(514,1135035763789889620),(515,1139532766214021277),(516,120407396073604),(517,106114751766686),(519,14698307716),(524,53332622811168),(529,1148524020133961891),(534,9445602261634725028000),(535,1053939631060721826),(536,1107983375740846212),(538,4612194978516494032937),(539,141304359002208),(540,129204227448978),(541,864785696656367660),(542,7084364962154389446700),(543,139103053717600),(544,119311307055200),(545,5172623582533229720967135235579945),(546,1468220762892083268),(547,140754468692064),(548,9482693913113416532122),(552,508960089911697440),(553,2251609938613435822092305500979206),(558,12396644407632368042000),(559,65893984260320816221569068),(560,35666521794946491247411209),(561,47832447049753),(562,14027423841),(569,15052948535398095282194),(575,292766964819296303),(576,117661972979867),(583,1010196552889848981024607404078),(584,824256599753523363),(586,14161641669),(587,108314177724548),(588,106114550341789),(595,140204713009325),(600,139099832033413),(601,14967054535),(605,9076861055287489347748),(606,135252279730338),(607,4685909891717588631569),(608,563012083210649645),(609,8117540287063797285021),(610,37783101124391132622823449),(611,119311441764448),(612,981896880563921043),(613,119311441272928),(614,141302211223648),(615,119311374647393),(616,1153060608667197536),(617,119311374155873),(618,119988322814696794565525510),(622,130300450308140),(623,436900842579345425),(625,138550612819992),(626,1480779325776184915966646556950532),(629,67103500542408130729017495),(639,1139540453801558069),(641,121510733455456),(642,139103053766752),(643,121510732996704),(647,121510330736736),(648,139103053258848),(649,121510330343520),(650,139103053652064),(651,121509793472608),(652,140202699579488),(657,9298154428528259072097),(658,8154442781860312612961),(663,2150175607069896720337866078683142),(668,12913153249393756520478),(669,4612122903879489069081),(670,12913288357382577635358),(671,4685909891718998056985),(672,140202699612256),(673,140200686035114),(674,140202699120736),(675,122609976205408),(676,9445723876418527690848),(677,172883050800954275622721548961805894811654),(679,1004422578033639521),(680,101167284011060),(681,734155466254819381),(682,1144036915530088606),(683,141304291885153),(691,9445732885817342558304),(692,117110136389788),(693,28412966863747366621921296),(694,391853303446970393),(695,139103052759124),(696,9445732885816805687392),(697,122060489269405),(698,572010484829044758),(699,8707732494287625265309),(701,1107993822174609493),(706,12282355862),(711,140200082071702),(715,1135028615890567264),(716,9445881522749001154738),(717,14295105588),(722,1153027619828375712),(735,130857655681133),(739,508966138701799465),(742,1648379043718709294),(743,1648386740300103726),(746,139654017663150),(748,4686035980963893723196),(749,58337460022481582950760605),(753,130306758606892),(756,8254881845),(757,129205368406179),(758,129204227440780),(759,139102986543277),(764,121510733455484),(771,99516070953044),(773,117659824758903),(775,1139527817874481308),(783,1416267480898560126543663108622579493096579122),(789,14757962780698666156122),(791,4228112409),(797,129757070385325),(798,475420963065122413234861973529),(799,119990499580040937289916422),(803,16980222109),(806,572019278774394921),(807,959355791609102360),(808,172884213875458015970154914512276719648774),(812,69826371108926),(813,46733808074805),(816,121501739556900),(819,72241139578356694281363497),(821,572022027553349663),(823,77077802474868294448013458),(824,633902378211877104504580489388),(825,77076990962255236231798880),(827,29016617986197853984595992),(828,12752167082),(829,105014568083509),(830,163421384845592134983488684036),(831,1751958535203815490),(832,423386199433338905),(833,14430150834),(834,14647012050793696116740),(835,14794586003383372529668),(836,1806001730732261442),(837,1783450743219552262),(838,15089733908562725355524),(839,1841997538375368710),(841,1108014165824995506),(842,980486294030817753449386967085),(844,774643327915204617),(846,1148553157661286495),(847,1751925545827958790),(848,7010591510957521100953),(849,216061149208610),(850,1805968741356404742),(851,224307486416930),(852,387348603703902224),(854,3252503),(855,117110136307736),(856,3542058614219740479497),(862,3318049),(863,3350817),(864,1153027619828375709),(865,98966314582060),(866,954846692409614360),(867,12147621912),(869,3252519),(871,3350823),(872,436900847075729425),(873,140754603065527),(875,12147687468),(877,3219773),(881,3350845),(882,508935897971236902),(883,135254628515995),(884,16510501027),(885,89070240825351),(887,3219781),(888,1463728159052103746),(889,9408704269337721241750),(891,3252551),(892,2875719),(893,12147957800),(895,118478899781843057880989712),(897,140754468683888),(898,32040076413534074370097218),(899,218260172464162),(900,131403183644834),(902,508942495712141344),(904,855784546461073558),(905,3187039),(906,631423775983721947992003313696),(907,3219805),(908,734173061125079064),(910,25993897577256564964868112),(911,3187055),(915,74355727132375410454765585),(917,2292174755704602402217194485432326),(918,14499438098204019703812),(919,1769972933713297474),(920,14094360739),(922,89070240825416),(923,140754468642912),(924,774708206148550700),(927,89070240825384),(929,9335043413075513671724),(930,1144003375592931454),(931,89070912028804),(932,963859390498111574),(933,810737003167514676),(935,4685981960857438298159),(937,954852191243370580),(939,360328107062009881),(941,864780198695960640),(943,8634058123377103962277),(945,9335119983066211680383),(947,11879678111),(948,819744202422255670),(949,279803768502790377722012311582),(950,89070240825464),(952,12885942392),(953,135254024577171),(954,314468810017979611402234626054),(955,38083487850833777065590790),(957,729666712316706840),(958,163424709612943488351884935172),(959,38085332565775194672840710),(960,163424709612975018497682907140),(961,4464535452037144829977),(963,1783483732595408962),(965,163424709428498565612926271492),(967,1765436344710070278),(969,1837526928123854914),(977,1134996176338190460),(979,262470491963644309505084358662),(980,292180146544197145004463169561),(983,14462819345579271913478),(994,14610393299268996825094),(996,210471569040521303720353382404),(997,128657491853468),(1000,2393487760056462351299445629517828),(1010,29016581061176261829853190),(1012,21103786612795120378584834491535310854),(1013,508929300431577105),(1016,2150175606163128555128804287315974),(1025,508931499656159237),(1027,8670951597229730922642),(1028,4685968438514153873433),(1031,163424709428498568361369796612),(1039,29140413947945),(1041,119688268377364150849388604),(1042,508946892819054609),(1045,970583378695953333385852747782),(1052,562979093835259945),(1054,15053020599040051159106),(1055,16510501047),(1058,163424709797464981081071755273),(1064,1053962173800874068),(1066,19344510362924130062434310),(1067,128657693253756),(1070,19345137646807024857645062),(1076,8043735291420164317268),(1077,12013568054),(1078,139101173956728),(1079,34088551882774),(1081,98959536521240),(1083,15089873537195483340806),(1084,314473947251642101741538902022),(1085,16577446042),(1087,17614238565688349234385713802558873606),(1089,17114259626),(1091,14647012061241271173124),(1093,120409476751517),(1094,16118228248874171040719107805424009222),(1095,14228693133),(1098,572024779084308546),(1103,14610114065644726198278),(1104,990910679573217413),(1105,1324083581831913481),(1106,8634067138275356352716),(1107,180759195041015678651917811721),(1108,1139532216055193644),(1109,262470491963644302907209203716),(1110,74357571977933870901641378),(1111,729669461565653104),(1112,9372081002112122069045),(1113,2150158270166174178968100162125830),(1114,1135012669683114037),(1115,14610384303065060048941),(1116,1135012670756855861),(1118,29318886388639451832328198),(1123,508966136890007597),(1127,29016618017723051107713048),(1128,1144053407868780717),(1129,572025879736844333),(1130,9372085521111087415422),(1131,1144053409345175649),(1136,586849471646254846039626571922),(1138,14094360757),(1139,423386197889835030),(1140,436896996973273119),(1141,1144015472569597996),(1142,9335106465118758625376),(1143,1739631009200904981635889797432712429077717017),(1144,1153061706769350752),(1145,101167217877155),(1146,9445602264932790018144),(1147,954869236022583380),(1148,4026982453),(1149,563012081197359145),(1150,563012079385419817),(1151,68726725288027),(1152,13221142610),(1153,140204711870548),(1154,270245118056177705),(1155,139101979648157),(1156,121504424476780),(1157,9372085528807869751422),(1158,139104060350621),(1159,62129654865929),(1160,30240126844950),(1161,135254225862803),(1162,563003285439946797),(1163,85770430488641),(1164,140754468642973),(1165,959367887847792796),(1166,544987237797503046),(1167,626464157809045645435437686796),(1168,4686035980963893706807),(1169,17181941933),(1170,7933059319031923941522),(1171,5839167556),(1172,12349513891),(1173,572010484828872721),(1175,1153061708312879287),(1176,3691421732),(1177,68725986992188),(1178,1067457577238274221),(1181,140203706269879),(1183,34088551882790),(1185,9298023787845046935576),(1186,1107991623554752662),(1187,563003285440167968),(1188,572024229395619902),(1189,139103992840261),(1190,117655663714311),(1191,1134976933005123634),(1196,139654017687730),(1198,140204713017537),(1199,12282224797),(1201,563000534513328169),(1202,100059585093677),(1203,12751970451),(1204,69825297104947),(1205,40136872591377),(1206,544987237797502998),(1209,77682191642742458437296268),(1211,69827377856572),(1213,508966138030718993),(1215,436889300727177233),(1216,68726725247061),(1217,981896881704902803),(1218,571992890830938160),(1219,563017030879158357),(1222,12349513892),(1223,106115020128409),(1224,508950742586228783),(1226,37937178124293),(1227,12953510042),(1228,100063477383175),(1229,508960089106333704),(1231,40134926082070),(1233,216197523877076997),(1234,117111747092643),(1235,46733271146501),(1237,13758660749),(1238,508966138030661649),(1239,4026966035),(1240,40134926139417),(1242,12953510058),(1244,572010485097603104),(1246,2576168112700792003365691481227330),(1247,508960090381426720),(1248,101716906557592),(1249,6174728277),(1250,237708971094752496350132379657),(1252,508942496047669280),(1255,391847256133091353),(1256,91812442480648),(1257,50583239622709),(1258,50583239565348),(1259,13154680941),(1260,90168342839381),(1261,508960089106317320),(1262,4169401049958951755801),(1264,562980193548214308),(1265,68725986992210),(1268,12752101539),(1269,436889300727308305),(1271,16980344941),(1276,17114480818),(1277,30238247641096),(1278,47832447000584),(1280,14351864145614343290884),(1281,572025880072405054),(1282,531478088451285062),(1283,738659064875810901),(1285,4685981954812607651913),(1286,68725651243061),(1287,69827377725500),(1288,99516675203192),(1289,508966138030923824),(1290,360328107061944337),(1291,563000536661000252),(1292,563000534983090216),(1293,563012082002788397),(1294,270246217769132073),(1295,129207448658077),(1296,680108421227929685),(1297,68726725288021),(1299,50583374045252),(1300,1153061705292841120),(1303,90168342880341),(1306,508967237542289425),(1309,140754603040958),(1310,21103969179245190470663636960839802886),(1314,135253218680871),(1315,4501537032622934736915),(1316,130856313733286),(1318,292183169190877664491053064261),(1319,140200014823574),(1321,57430765657770610398552216),(1323,2576128491667288936085706539925510),(1324,14647012065089696374790),(1325,999917878962176150),(1327,140754602934462),(1328,121504424173621),(1329,1153061708246114494),(1330,9335106465116410019864),(1332,69827377856604),(1333,129205368406189),(1334,129205368447149),(1335,1148553160682094782),(1336,247722721268752392),(1338,9445881518896952213660),(1340,50583239729157),(1343,17114480803),(1344,982962172559663828681745285124),(1345,774687862700204076),(1346,17181941869),(1347,11073413173),(1349,128657491853432),(1351,8670771450496058425507),(1352,68725987008597),(1353,129204428841123),(1354,172882219932000291958871435740503964106758),(1358,4169401049959085973529),(1359,12752167066),(1361,130299711848496),(1362,1053962173263740972),(1363,1135006073687121981),(1364,2292174757820739162940200003551238),(1366,12148031608),(1367,1053962173263904832),(1368,1053962173263806516),(1369,6174711827),(1370,382836206641291283),(1372,328789163828871193),(1373,53329065615377),(1374,2576128492272046993798200480104454),(1375,139104127500408),(1376,140204712886465),(1377,324298208920715280),(1380,959355791340617860),(1381,131399223705648),(1385,1053962173263822902),(1387,1139541012483833908),(1389,50583239434245),(1391,204807),(1392,9298023804337721360437),(1394,32988905971753),(1395,9335106465120168443968),(1397,16980467932),(1398,101167352012950),(1399,12349513901),(1401,106115154485421),(1402,16510238867),(1403,508942496047636512),(1405,77682560577619534917451926),(1406,6510305365),(1408,1139531112986681484),(1409,14831755346),(1410,954862087989035154),(1412,4169401045560368373785),(1413,128657491853352),(1414,119311239938145),(1415,172883715414947215111058485853499808677894),(1417,10846928736112460767240),(1419,572024230804463647),(1421,141304291393633),(1422,141300130111585),(1427,16980345005),(1429,572010484829167686),(1430,1157564205408174192),(1432,696387),(1433,727925065295653521294035722245),(1435,7099157834924654497211796542701598),(1439,5704925261),(1440,508960090515742797),(1442,99516876472432),(1443,310774765319299077),(1444,1139531659587993648),(1446,59929558425677),(1448,2515182218283056617553881714442244),(1452,139104126631980),(1454,1837510434241421316),(1459,139104127500400),(1460,35736879570961),(1461,1837537924649664558),(1462,2147688455),(1463,1053962173800874181),(1464,328785315336847385),(1466,7083837981071650357273),(1467,99516675235864),(1468,26391030841349),(1470,139101375668387),(1471,743134073912107033),(1472,68727530332221),(1474,106115154485412),(1477,864785694038827049),(1478,819754096349077556),(1479,1153027620230922289),(1481,128657491853424),(1482,76473634942671731918479517),(1483,139103992840325),(1485,1135035763589218428),(1487,90712930852872),(1488,26391030816776),(1489,663553996715348162935060037636),(1492,163423802844805316831514509316),(1495,247724370804678691),(1496,8052280037359399938320097612021766),(1498,135254628819122),(1499,99516876472360),(1500,139103993102500),(1503,382833457862197267),(1508,95118293147760),(1509,6174711875),(1511,12148056108),(1512,101167217917996),(1513,106115154485292),(1514,508966134742261777),(1515,508966134272499729),(1516,831924723608161131886698168329),(1517,563017031214661709),(1518,563017031214604365),(1521,4686022498755535527998),(1522,508936997617082376),(1524,328801260268757017),(1525,436879402505281544),(1527,292766963879583761),(1531,12147064872),(1533,122105640140007374858846224),(1534,89070979194964),(1536,571992890830872617),(1537,4501537032622934777875),(1538,572025879401341013),(1540,19042611016973841802141704),(1541,572025878663045180),(1542,47152018080079915230937104),(1545,1134990673343651864),(1546,40134926131225),(1547,4169459609948582846505),(1550,99516675235924),(1552,53332488216599),(1555,563017030140862524),(1556,135254628540563),(1557,4501537039771236974642),(1558,572025879736623149),(1559,99517815881848),(1561,6678496064539347533868),(1563,68725584339004),(1565,572024230268117079),(1566,14499438109751106387972),(1568,129203757678755),(1570,1139539363216203816),(1571,571992890495377430),(1572,128654404575399),(1575,14757782585029880373266),(1576,4686022498754193219646),(1577,436884902009823263),(1580,4169292959168036372505),(1581,4169292948172920094745),(1582,572017632325853267),(1583,140754468692181),(1584,508967237542551600),(1587,32988905971717),(1588,572022031244836955),(1590,990910679707459780),(1591,135254628516010),(1592,531476438915391558),(1594,981879837932413068),(1596,819754649057902646),(1597,292763116193030185),(1598,4169459609950059102241),(1600,508960090515644448),(1601,1107989974220038294),(1602,104465886896278),(1603,562985691710357549),(1606,2576145827663652890332513010057222),(1607,68727060914236),(1609,828761849185116204),(1612,101553938307238249435103248),(1613,4990002658265853808806547877462162),(1614,436884902009708561),(1618,68725987041340),(1623,35665341045682192544636950),(1625,391847256133115929),(1626,68726657876013),(1627,53332622319625),(1628,1459212463857246217),(1629,130306759041187),(1630,64877494984711),(1631,896281203341713493),(1633,140754602696879),(1635,35737685041193),(1636,508960090515800137),(1638,32989040255012),(1639,819684822552518693),(1641,74357719304142844427124758),(1642,140202431144114),(1643,140204712665261),(1644,135801364340898),(1646,4612194960923569856553),(1647,76772803891231396999897129),(1648,7969822190145161576581),(1650,172883050800909704340255580229150282219526),(1652,61576678121517),(1656,563003285440045109),(1657,866596112242180292797012377630),(1660,982944340424173133789904551940),(1664,572025880072536158),(1666,14228750533),(1667,436889300592893960),(1668,436899746289295377),(1669,959375033398165650),(1670,999917878962077875),(1671,9076761960700578291864),(1672,17181941995),(1673,959365687549337652),(1676,1107991623554752678),(1679,508967238280421393),(1680,1144042962843959422),(1682,508960089106333764),(1686,1144000627283574868),(1687,119988322805682997972582406),(1691,120409275383965),(1693,436871705521209361),(1694,572024230804963375),(1696,6678496062889744547884),(1698,14160724053),(1701,140200686010538),(1703,163424407381511107640194809860),(1704,12215214247),(1705,38387748713332559537995867),(1706,99516675235952),(1707,17181941965),(1708,1153038061161578540),(1709,572025878663061566),(1711,98960409002033),(1713,1148553160882380863),(1714,572025879401078837),(1716,12027714032506381869073),(1719,1736771),(1720,140745810444332),(1723,8633945519092231610522),(1724,76473192162263870943240276),(1726,531454995149824019),(1728,4169292952571235082265),(1730,1134993428028817452),(1731,1416249784221313715604778705854924835998793734),(1733,1139531666634997812),(1734,963840147165290563),(1736,328789163828871173),(1737,3579091715055656665105),(1738,328789163828887577),(1739,15839297573),(1740,14430150839),(1742,2292179709277115165411320730419206),(1746,140203504746662),(1748,128657491853384),(1751,14430150837),(1753,16510501045),(1754,68723839246386),(1756,1148557007496159389),(1760,1053962173935091798),(1763,9445881518898898723006),(1767,562985691710332969),(1769,139102919172253),(1771,141304157175905),(1772,531476439183843350),(1773,508942496047751215),(1776,139103926198392),(1777,99516876472440),(1779,118210453495961),(1780,117110136389744),(1782,129756667682949),(1783,21104030014093995831937954097104289798),(1784,1139539363417522260),(1785,10256772556582583205911),(1786,30240126902313),(1788,14430126243),(1789,138546988621889),(1790,117110136389752),(1793,76169410892595200906469429),(1794,1324083582100373543),(1796,508942496181723153),(1797,2292184661037272306932420326916102),(1798,653656521952603979258330742788),(1799,4161200135),(1800,99517413433456),(1801,982952199622686833986763005958),(1802,119989282180503763914399750),(1804,100059585093672),(1806,140754536079486),(1809,100067705274412),(1815,7099135544145080955622219556569110),(1817,9335119983066211516460),(1818,1067472970535247924),(1822,9297974253752878661756),(1823,973056536625236998775969464324),(1824,135255903879334),(1825,5369307143),(1826,7583834119),(1827,99517413433428),(1828,139102986141740),(1829,1139531659587747888),(1830,9335043413073366065196),(1831,101167217737881),(1832,12282405017),(1833,17114480823),(1835,135254292873327),(1836,74356833860430607252635710),(1838,119990499580043686068953094),(1841,1720503),(1846,139102985781292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373421 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229c02f80030419 0x1a44366841b07d6 0x1a7c047856b10f2 0x9fc229855f0152) (w 0x17cc3148627060e 0x19644b481130222 0x383c6c688e71292 0x14fc296849f0c1a)) (q (w 0x17ec17f84aa8007 0xd1c12b82b680bf 0x107c21089310fd2 0x73c3f98a0b191a) (w 0x18b41aa820d1c0a 0x2b0c237849f1b1a 0x23c36687af0db6 0xd6c1ae8cbd09be))) (q (q (w 0xc2c25585f31876 0x1834257800300be 0x2b0c4cf852d021e 0x183408784af09be) (w 0xc1ad835d0a5a 0x74e28085608153 0x1ebc38b824f90aa 0x14b4453822b1256)) (q (w 0xc1ad835d06aa 0x14b44958d9284af 0x17341f8825685ff 0x11c42378c3b1586) (w 0x25b425584af0be6 0x3634054862d0606 0xbfc0478741093e 0xd74296860d197a)))) (q (q (q (w 0x158a12bc00306b6 0x32f41a3c3df10aa 0x16542e644218a5a 0x17cc2fb8c3b03ae) (w 0x15439684210952 0x23c3a0849f1b1a 0x93a0ebc52d197a 0x93e61d85cd07e2)) (q (w 0x15ac6388a050be6 0x89c08881d71586 0x1c5c3a082570616 0xd5417f87af011e) (w 0x2a4316835b06ba 0x14b4001805f197a 0x29c439641d78c1a 0x88611082bb03da))) (q (q (w 0x15d4238830300c2 0xd542968ac30ad6 0x1a7c36a86910f5e 0x93a030c35d06b6) (w 0x14b42f9846908de 0x93e04787410e2e 0xc0c11083470451 0x93c25584a90222)) (q (w 0x1ebc34f86d500c2 0x36341ad835d06aa 0x1862968cbd093e 0x74a110c5010abd) (w 0x17341f88221016a 0x341c1ea86f70e7a 0x32dc38b872d0056 0x123c015868c83a7))))) (q (q (q (q (w 0x17341988d0707e2 0x74c37a873b07aa 0x17cc238846f1876 0x8244b684ab095e) (w 0x18425f8cb70606 0x2a4316800306b6 0x183465e849f1b1a 0x282a030c1d70a5a)) (q (w 0x17cc43c856b083e 0x3634001835b06ba 0x14b43068cbd093e 0x32f442a8c8083a7) (w 0x215420c41d78a5a 0x281462e824f991a 0x36340eb8ac30ad6 0x75e2968cbd093e))) (q (q (w 0x11bc344871b0441 0x25b4255858b083e 0xc0c2f2855f0bce 0x75c25f82b308b6) (w 0xd741aa852d00c2 0x2a4316800306b6 0x186306849f1b1a 0x392a110c6d10ac1)) (q (w 0x884276845b1256 0xd741ad80a903ae 0xc1aa852d0c1a 0x75e01881688153) (w 0x11a42438a4d0ad5 0x2a43f942578442 0x7447040a980c2 0x88456142bb8036)))) (q (q (q (w 0xd7429684f7123a 0x1e9a17fc00306b6 0x2154226810f1bb2 0x1584110855f0b16) (w 0xd54296860d14d2 0xcc6001835b06ba 0x1fa408f85ab0ff5 0x32340ca892b074e)) (q (w 0x13e43de8c3b0ca2 0x20b450584ed09e2 0x206c31088210aae 0x192440e875d1062) (w 0xd6c1ae8355069e 0x5921a3c0a90006 0x64220cc4f701ee 0x2e84087841f1346))) (q (q (w 0x1ed42f3881500ba 0xc9414a811f0fee 0x106443183a7074a 0x2a40018355069e) (w 0x183465e84ed08aa 0x6462968c81032a 0x17140c8804f0f71 0x1064198404f9416)) (q (w 0x1f4c43e878511b6 0x19240548557009e 0x183468088da809f 0x177c49581d28323) (w 0x64422a8c3b0bca 0x13e054852d009e 0x6463dc80f70fd9 0x74e3f6856d0f55)))))) (q (q (q (q (q (w 0x106634084f70f69 0x157a210c55702c9 0xf6e48e8a2707b6 0x11361ad835d1585) (w 0x114e3eb80f71185 0x43c26f844d095d 0x7b439644578a5a 0xd1412981cf041a)) (q (w 0x1b3c2ca858b0c6e 0x1bd437e86db0e5e 0x12ac185847107aa 0x1bdc3c341ed997a) (w 0x17f42c883d504a7 0x13c40f684a5091f 0x884055892b09f2 0x13c1ad8355089a))) (q (q (w 0x127c6c68621068e 0x14b4680800300be 0x1abc3d5404f8c1a 0x2ae0c187c080bf) (w 0x1f320c1c0f70841 0x15d20c1c18301e2 0x60c02f810f009e 0xd1c054864908a6)) (q (w 0x247402784e280bf 0x17c3c183470152 0x228c099404f8a5a 0x244404786cd1262) (w 0x14b43da810f09be 0x2a4001835b06ba 0xbec165860d1332 0x14c396405f809e)))) (q (q (q (w 0x137c22b81330f5e 0x60e29684ab08e2 0x7b63ca87190c9d 0x43c0c181cf1221) (w 0x24c447c834303da 0x2664054894f0006 0x17c30682fb0596 0xf6c17f4183809e)) (q (w 0x17c054852d0832 0x1eac0e9845680bf 0x1834001818300be 0x60e1338bfc80bf) (w 0x1f340c181011015 0x2a44a7833109ee 0x17c17d82cb1332 0x13c306852d1a02))) (q (q (w 0xcc60f587ec83a7 0x60c405834793c2 0x13c0e982ff0f9a 0x192c24741d380be) (w 0x1bd4313872e85ff 0xbfe17f83d51876 0x10663138c2b1875 0x1e9c46d88250fed)) (q (w 0x253c27a84ef05fe 0x11a420c852d123a 0x230c4b6830304ae 0xd6c1ae852d03a6) (w 0x18344cc80a90006 0x74e02782fb0596 0x95e11088550ac1 0x1f5c0e980eb00bd))))) (q (q (q (q (w 0x21e461d44198152 0x93e296845b049e 0x10863e9811f1021 0x155c1d382950fd2) (w 0xd0c276834f0c92 0x253c27882ed0c66 0x4b420c82570152 0xbec165899900be)) (q (w 0xd741ad860d009e 0x1136296800306aa 0x1134229ce030f81 0x17c001835505da) (w 0x113602782cb0152 0x6542b1824f10bd 0x95c27c84f1089a 0x17c09684190a5a))) (q (q (w 0x2a44a782fb1332 0xd6c306804f0596 0x115e001835506ba 0x93c22b81bb0fa5) (w 0x13c422681950ac6 0x4b420c825709f2 0xb2c4a7899900be 0xd741ad80a9009e)) (q (w 0xbec296800306aa 0x19ec0f040038c1a 0x1d1c171823713d2 0x78c3dd80ef01be) (w 0x1f4c3eb88fd1262 0x16ec6fa87ba8153 0xc054843f0c8a 0x141468887ca8153)))) (q (q (q (w 0x93e1b186430a2a 0x1f3410782578f82 0xf342be44198fa6 0x54c12d823b0e8e) (w 0x21ec4f4833300f6 0xafc20582bd0c02 0x8ee697868a80f7 0x244441282250222)) (q (w 0xf643e38587040e 0x96e3a887c3093e 0x24d403d42bd8c9a 0x102c0b582bd0c02) (w 0x3240608395052a 0x1f4c6fd87c10392 0x1f3416581010f76 0xc09684190fae))) (q (q (w 0x97c0a983368193 0x724060839b0816 0x16f46b286750f96 0x1f5c32485a10b6a) (w 0x5ac03d825a82a7 0xa541cd840b0c9a 0xe0c0e480c10fa6 0x4043dd80c902a6)) (q (w 0x170c20c87d70596 0xc05487cd025a 0x1f0445a892080f7 0x2a420c87d700f6) (w 0x1ee09687c30006 0x190a054c6271855 0x54e21f80c986c6 0x1f4c41284d50d15))))))) (q (q (q (q (q (q (w 0x24441ae835b0222 0x1d443e1860d060e 0x29a20b5c7c70596 0x1a8c1f885a309fa) (w 0x4bc3d7425b8e2e 0x194c29987d304b6 0x1f1c3a8860d0caa 0x8242f8800300f6)) (q (w 0x2344146412f82d6 0x1f041588355071a 0xb9c32481530fa6 0x1f2c21c89d682d7) (w 0x143c28180df14d2 0x112c1de80af09da 0x229c3dd83e907ce 0x72417689110686))) (q (q (w 0x1f0423884a10946 0xd541ae85fd0a4e 0x188432a812f0ca6 0x11043e3816b0fae) (w 0x1f0c001860d0f9a 0x1f1a097c07b0596 0x17842c6823108b2 0x1f4c14a8bdd0bca)) (q (w 0x1eec3e081c90182 0x195408085fd06aa 0x1f0c001860d0c42 0x11a403d82cb0ea2) (w 0x2a142f0416b825e 0xe9c14a87d306c6 0xd543e081c906c6 0x1f5c03d8003069e)))) (q (q (q (w 0x225432a416b82d6 0x183403d812f02d6 0x1ee3dc87c30006 0x1ef4097c3251c9d) (w 0x83c3e9416b80f6 0x1ef409680f10f9a 0x1ee0b587c100f6 0x323456180471c7d)) (q (w 0x14cc3e98e090f1e 0xc14473827f0a6e 0x18341aa80851012 0x1e5408787510f86) (w 0x11e001825700f6 0x11bc299864d0ad5 0x23bc3dc805700ba 0x43c31085a90266))) (q (q (w 0x15c0d540858fa6 0x1ee4099813108c6 0xd1437086bd021e 0x183412280850c6e) (w 0x1f5c31082e70006 0x21603d8795008e 0xa5c15287e50269 0xc120b5cab900ba)) (q (w 0x32bc422821d06b6 0x19ac0b5c16b0266 0x1ee43e3805d026a 0xc30680850f76) (w 0x1e5408787510f86 0xca448d408580f6 0x1f342ec83410f76 0x2141c18355000a))))) (q (q (q (q (w 0x1ec3ca87c305f6 0x9a2023c0470fae 0x311c437835d06b6 0x1e5408780470f7a) (w 0x11e001875100f6 0x241c6e984c9003d 0x1a2a03dc2670962 0x1f4a042c2a90532)) (q (w 0x190209ac6430a22 0x120c1ac833d16b2 0x8761bd8d36841f 0x1904321850d16cd) (w 0x144473642318fa6 0xd6458d833d0fa6 0x95e24183830c92 0x1ee3e9807b1021))) (q (q (w 0x22ba12dc1eb0fe5 0x220c5c989670482 0xb24423821d06f6 0x191c12d82eb199a) (w 0x143d8807b067a 0x8c412b87d311ba 0x1ec45e487d280f7 0x22da10ec811000a)) (q (w 0xcfc10e82318c7e 0x21f43c2807b11b6 0x87623c83ba80f7 0x95e20e841707c5) (w 0x7c1338cc71021 0x1ec45f80f501c6 0x2ba03dc7f30fa6 0xdbc350425b8aaa)))) (q (q (q (w 0xa66265867284bf 0x83a154c5110045 0x190a107cb1b00ce 0x23f43cd42bd886e) (w 0xc8c18f87990f6a 0xe56288864286df 0x1154630869d0abd 0xfc63f587e4879b)) (q (w 0x143420cc5b31c65 0x2752226c6410c86 0x115e552825984b2 0x34f4110809110a9) (w 0x11be29586291372 0x1eec286852108ad 0x11c62768a61102a 0x324a247c80b0ff6))) (q (q (w 0x1fec21d832105aa 0x128e0fd8c328943 0x1eea252c9b10fb5 0x202c257c7fb01ee) (w 0x16cc48644a18942 0xe3226ac8b9097f 0x31b226fc28104f2 0x26bc50044ef898e)) (q (w 0x10741f083c70dda 0x8942f085e503ce 0x1ddc4ca827d0502 0x2bdc056831b02e2) (w 0x119c256880c87c3 0x12b616e8e530d06 0x454256865b1015 0xf7c4d7872d0d56)))))) (q (q (q (q (q (w 0x2de440083e1102e 0x8940f382810bca 0xbec3ac877704fa 0xc6c57b80ad02e2) (w 0x1f6c3ff80391716 0x1bfa1efc8050942 0x26bc584805d0e5a 0x8945bc81e707be)) (q (w 0x1d643bb827d0502 0x5c45c582fb1002 0x1ffc57b80ad0636 0x1f121efc7db0942) (w 0x1d6405683df14b2 0x1f6c18d8af71002 0x12821efc7ff0942 0x20043ac8d4f135e))) (q (q (w 0x8a413e8ba105f6 0xf7c11581ef0636 0x12843ed87ff1716 0x1d0c23b8e628457) (w 0x140d0880b0ade 0x3ac05d43df8c8e 0x144440b874300ce 0xaa632382dd0552)) (q (w 0xb9c3ff80eb0519 0x13b41e6880487c3 0x205c30c837b0046 0xaa41f0880b00ce) (w 0x1ffc14687db1716 0x128411588b905ce 0xd3c69b8aa48553 0xf7c405839109aa)))) (q (q (q (w 0x191c15487990876 0x8ac45c828d05ba 0x1ffc25082e71716 0x1e1a115c8110fb6) (w 0x355a154ca59191e 0x267c40243df8cda 0xc5418e836f0206 0xdc43ed88831892)) (q (w 0x204416e84030c32 0x352a1b7c22b07be 0x62c0d943e185ba 0x19a41f9854f0126) (w 0x11d41f0859d125e 0x103416e861906e2 0xb7430c822b0c0a 0x222c3dd43e19016))) (q (q (w 0xdbc11583e1154a 0x46c01a857c86df 0xc5410a8739079e 0x89a1f0c60508f2) (w 0xf3c2be81e30d32 0x81c10a811b0e72 0x167419d411b88f2 0x4ac669809d0baa)) (q (w 0x46c18e810301aa 0xf8419187db0f32 0x1a0c2338479101a 0x27611588130c0a) (w 0x46e31080391479 0x202c16e861d0139 0x105c1f5409d86de 0xd941154227883a))))) (q (q (q (q (w 0x2e14115409d813a 0xe9414184988677 0xa242ed436f8746 0x26d416e839f0932) (w 0x120c2478e4c8513 0xe7e115888b013a 0x294c091813d04b5 0x40c5df413d8626)) (q (w 0x1e1c18b88ab110e 0x2de42c48cd903ce 0x81c62481df044a 0x205c3108bdd027a) (w 0x30c09d828507e6 0xb0c40a848f1022 0xa5414187db073e 0x51c1b782890742))) (q (q (w 0x222c4cb89b512be 0x120c400875905ba 0x1eec11587fb013a 0x8ac1b2833b027b) (w 0xa5455c87da828f 0x20140ca84a484b7 0xa2412d83a08513 0x20140a381e30456)) (q (w 0x51c06e84a284b7 0xd9412d8799027a 0x18bc2a5413d8456 0x1b4c29388171406) (w 0x29406185c30ae2 0xa0c40880a30bc2 0x13ec0e188f5052a 0x20043ac898109ee)))) (q (q (q (w 0xd9409d8483091e 0x1e643dd895f1382 0xc7c3fd80390646 0x30e04e813d0456) (w 0x269c1668a831155 0x13ec31982ed135e 0x1fec09d88010eb2 0x27409e822b063e)) (q (w 0x2a0c3c341478186 0x1234697841d04b7 0x30c0a389d51566 0x4ec3ed88010eb2) (w 0x120c2478643102a 0x4f404e831f0ff6 0x13a414940c38456 0xb744cb86450832))) (q (q (w 0xc7c04e8483091e 0x291a0a3c22b027a 0xbbc0f38d2f0e0e 0x2ccc44342898072) (w 0xa24174c2cd05d2 0x17142e487870d96 0x205c08d89770c42 0x13ec27b83f31022)) (q (w 0xbec40087591302 0x4ec3ed80c30706 0xc8c3cc8147102a 0x8ac09e831f0ff6) (w 0x18cc70a40c3813a 0x13ec5a6431394b2 0x4ec061831304b6 0x1f6c3fd8147102a)))))))) (q (q (q (q (q (q (q (w 0x8ac04e813d063e 0x14e204ec8010eb2 0x30e329865506ba 0x19c209ec5a91021) (w 0x24cc1f988f10c2a 0xb5c0028483068a 0x4b421d836b0ff6 0x1b843c387590626)) (q (w 0x205c400813d07f6 0x1ebc3e841478fb6 0x118c134422b85a2 0x14096805f021e) (w 0xf5c3ab880484b7 0x2aec3d7433b8bae 0x96c19d86550186 0x18343ac88110c9a))) (q (q (w 0x1c943c386f70e5e 0x1884400813d0d12 0x204c04e87fd028e 0x4f6541813b0fb6) (w 0x23e449886331c25 0x96e07487ba828f 0x1e1c0a3833b8ff6 0x168c2d487db0276)) (q (w 0x1d6409e87991022 0x4f604e87fd1002 0xb2c0a3c2890f0d 0x17f42338a7e8513) (w 0x18342e28591102e 0xdbe409809d0ffa 0x194c0a18527015d 0xd3c0bc877f0742)))) (q (q (q (w 0x86c22583070616 0xdbc2f085df052a 0x1d6414480e70e72 0xb2c0de860d1002) (w 0x204c04e87fd1262 0x1d640a340af8fb6 0x2743fe82cb1002 0x22e406d80ae8287)) (q (w 0x96c3fd88f90c62 0x13ec276813b0c5a 0x1ff44c084f70f76 0x2032057c13d013a) (w 0x297c47885270d02 0x25dc40b836b07e6 0x1404e87fd068a 0x23e4318814282f3))) (q (q (w 0x20041fd86e102f2 0x260427b84fb0276 0x50e09e809d0ffa 0x1df4059c0b317a9) (w 0xbbc0f38caf0f02 0x5e630682cb061e 0x179c48780b5026d 0x28020e2c1c50d4a)) (q (w 0xc2402882d105a6 0x714085862f0266 0x5e41a286df0db2 0x140a18c8f0b8e) (w 0x1d6405787990876 0x1f6c09e860d1002 0x146409809d0ffa 0x2042057c1e316e1))))) (q (q (q (q (w 0x32cc30f405180a2 0x1e1a09ec2cb0c1a 0x1eea0a1c6230c4a 0x23e43fd41c581d6) (w 0x2743fe80f10437 0xa2607880eb051a 0x11dc146c40f0c09 0x267c3ed436f879e)) (q (w 0x203404e87fd021e 0x1e641e5836f0c36 0x24c43fd436f838a 0x2743fe81e30946) (w 0xf862e0857c873f 0x1334207868309a5 0x11dc2b9849d01ea 0x1eec0e286431c9a))) (q (q (w 0x1d3c54a87da882f 0x23fc27c881108aa 0xe7c2be85a114d2 0x3dc071835f0ff6) (w 0x1eec30688010eb2 0xdbc20b88150c42 0x1ff440981c50f32 0xd6c3f2439f813a)) (q (w 0xb2c176833f1966 0x4c409987fb00b2 0x1eec3ac80f708c6 0x203404e87fd021e) (w 0x105c40a839f09de 0x1661b781c50f32 0x22e457b8e5d113d 0x19941f987db0ffe)))) (q (q (q (w 0x32cc488834f04fa 0x1ff408788010eb2 0xdbe408862d013a 0x31821cfc0f70ff5) (w 0x170c3ed88110efe 0x149c0be8cd306de 0x32cc48884ab040e 0x43c40b860d0eb2)) (q (w 0x204c04e87fd101a 0xdbc323881486df 0x17fc23b8aa5073e 0x29fc39c436f88ce) (w 0x1e641b780f501c6 0x71602c8817038a 0x3d407186e90e71 0x205c0e284750c2e))) (q (q (w 0x15f202cc7bb00b2 0xdbe22a81c59546 0x354433482630a9d 0xdac30a8da50ba2) (w 0x1ff44098003102e 0x161a131c80d013a 0x39c20744178b3a 0x393423d861b0c0a)) (q (w 0x19b440b81d3101a 0x202c028881506c6 0x204c04e87fd01d6 0x19142d08178883b) (w 0x204c04e87fd1002 0x19b440888170c9a 0x2743fe841d0f32 0xaf628882bc82f3)))))) (q (q (q (q (q (w 0x201420ecaeb00b1 0xac43ed444b8a3e 0x14440544639022 0x112e22587ba891f) (w 0x14c40bf44999016 0x23e2250c10b02ea 0xef4706438b8716 0x1a2c5dc86911a5e)) (q (w 0x269c6ed81e30d3e 0x2daa252c005199a 0x24fc13f84ad8d1e 0xe2c2f284a5070e) (w 0x342422a80671566 0xe2e2c489bf0336 0x1fec16b8d4513f1 0x191c2868aa50716))) (q (q (w 0x191421b84ed0f76 0x20043ac88050c82 0x19c40b809d0ffa 0x8b21c5c4991022) (w 0xd4c184422d8346 0x2b6c49844a59842 0x1c5226acab30e5a 0xad40d1845b0572)) (q (w 0x111c20c42b5814a 0x19c40b8437088f 0x116e24c838b1022 0x30aa1bcc35106f1) (w 0xde455444e98b26 0x23a42f085e709d2 0x1eec117880d08d2 0x183440087590596)))) (q (q (q (w 0x16844088067102e 0x204c22d809d0ffa 0xe2c20c84d70932 0x126421d833b08c6) (w 0x3dc553433b8706 0x123a1bcc7bb0676 0xa2619d88150512 0x2743fe80f70435)) (q (w 0xa2421d880b06f2 0x1ff2144c7bb0706 0x153a19dc09d11f2 0x12ba0c5c4e70316) (w 0xfcc51d433b8676 0x19021bcc2890ffe 0xa243ff8363088e 0x10ee22687ba8717))) (q (q (w 0x1eec20c814f0891 0x106614487ff0876 0xc342bd84a31771 0x203440582d70c36) (w 0xe2c04e87fd0006 0x13b42868aa51026 0x1eec32384190c8a 0xa243ff866d102e)) (q (w 0x128220cc33b0876 0x20520ccc19906ba 0xcec405841900a2 0x86e04e87fd0436) (w 0x101a19dc3670669 0x171455286530a4e 0x1ff430685890c4e 0x2a921b3c813013a))))) (q (q (q (q (w 0x2d0412c8527080e 0x1b8c1b38793107a 0x86c3238afd0692 0x14440a88010512) (w 0x205c336843a84b3 0x1ff4409838b0006 0xd2614487ff013a 0x1eec028839f1015)) (q (w 0xa0c14385be86cf 0xa5416184590bce 0x29413083a11022 0xb9c07583270386) (w 0x202c04e851300b2 0x1ffc40a836700a2 0xa0e3dd88050512 0x1934604835d0fc9))) (q (q (w 0xe844088817052a 0xa0c3e8834f06f2 0x1741938059061e 0x204c30688010eb2) (w 0xb2c17380eb0f32 0x70c1b3809d0ffa 0x202c28982890ffe 0x1eec402881500a2)) (q (w 0xb0e17185ea8507 0xde63dd89670e72 0xde2141c2830fb5 0x144405805901ea) (w 0x16640a87bb100a 0x1d9c23a86170209 0xe941d082630aae 0xb9c54e832707a6)))) (q (q (q (w 0x142c552836712ce 0x1e644df81950a3a 0x1eec14487ff01d6 0x204422a855f0a4e) (w 0x1642768283013a 0x201440a80511016 0x75435340598fb6 0x1a3c23985fd0152)) (q (w 0x280c32a852b04fe 0x294083810b0c42 0x273c49f8309102e 0x1641a7836b04c2) (w 0x1e641b382cb0506 0x2054028880b01d6 0x2743fe860d0eb2 0x1eec14487ff1026))) (q (q (w 0x16628f841c80a3 0x3502082c44b00a1 0x7563dd892901c2 0x20340ea82590ff5) (w 0xe6440b88110006 0x414405844d0cda 0xa243ff809d0ffa 0x41640980510f76)) (q (w 0x416082838b00a1 0x115a0eac43b00a1 0x191c32284ed0a1a 0x96c3fd85e70b42) (w 0x3ac405881108aa 0x7541b188050f76 0x14414487ff0f32 0x26fc335885484c7))))))) (q (q (q (q (q (q (w 0x19340bc82b309da 0x20443fd82630fb6 0x19b41b1825b102e 0x18343ac879903aa) (w 0x1ffc409809d0ffa 0x1443dd88050512 0x296c2758e4c82f3 0x157c40684670a4e)) (q (w 0x1443dd89c30912 0x11540968483161a 0x11c44028179013a 0x203412c87ba83ab) (w 0x2743fe81d5055e 0x185c6e3425982f2 0x1ffc12c88170cda 0x203408280510512))) (q (q (w 0x2743fe81d5055e 0x1eec2388e4d02f2 0x202a04ec81100a2 0x1443dd809d00b2) (w 0xf5c3ab4059900a 0xd2440884550fb6 0x1641a686dd0dee 0x144316821b0512)) (q (w 0x1441c5880502f2 0x16628f80c880a3 0x15ca04ec4590bcd 0x15e424e4105899a) (w 0x2abc23b810502f3 0x191c48c890d0a3e 0x16628f805915d6 0x416498824711f1)))) (q (q (q (w 0xf6208cc1190f39 0x18740eac5870d06 0x41408c82df042a 0xb9c2f385df0b86) (w 0x24342d0818f08aa 0x466075805900a2 0x179c341810510d5 0x243400f85a108aa)) (q (w 0x4641dd84c309a6 0x3ac02c851f00a2 0x316a082c0e301ea 0xa9c3ee411983c6) (w 0x3dc41684550bce 0x164028890d0b42 0x13c4144059820a 0x34446bc404f9032))) (q (q (w 0x35a2082c6430c8e 0x33243c38abd0dee 0x19142768d531416 0x17142e485a10b5a) (w 0x18241538c610bce 0xd8c46288bf08aa 0x1fb446081050cda 0x16442c88710ef2)) (q (w 0x74c420405980a2 0x16444841059176 0x17e02f87ac831f 0xab44bd41d38f6e) (w 0x7c413f877c8437 0x29449f886f0cb2 0x6cc293834f1262 0x53c2b98d371076))))) (q (q (q (q (w 0x73400e82e31116 0x3d407187a50e6a 0x191c410886701d6 0x36e444e80f715d6) (w 0x147c02c805110a6 0xa742f34059831e 0x85420b81e0831f 0xf2c1e783ff07b2)) (q (w 0x11e423b83c10afa 0x91e16a85ff08ea 0x2a042fa81f105d5 0x2c9a0f8c6950c6e) (w 0x11ac45542598a22 0x1e3a12dc48708da 0x31a2131c19b0346 0x1bc41e442838a56))) (q (q (w 0x26fc4494289875e 0x34f46c3429d9192 0xdf419943498442 0xd9e68987bc869b) (w 0x198a1bcc0050f35 0x10b4028438b86d6 0x182429b86568733 0x2b44a38288873f)) (q (w 0xf5c4b583e9004e 0x115439787a70dea 0xf2627c8bda804f 0x101e2788d5311fd) (w 0x17d42f982ff0951 0x14b461d82830cb2 0x105e6e787dc85ff 0xaac1c98a131b39)))) (q (q (q (w 0x20b40c683410b56 0x1d74410841706a6 0x20b20c6c12d1036 0x143ee82a30016) (w 0x206c40e818d0f36 0x105e05a8a14831b 0x10665cd85110f95 0x106620c85150b2d)) (q (w 0xc9420ec9291421 0x7e60fc8050885b 0x59a21dcdd300a1 0x53c0b481d700e6) (w 0x10620b3c1c30a0e 0xc1b141d78a0e 0x1a8c39d4447965a 0x19542fe80a90b9a))) (q (q (w 0x188430683030602 0x14c44f5868e8153 0x5d4335817e8603 0x112e298835d1842) (w 0x1bd402d82270e5d 0xf8a226c3d70d52 0x248222bc3e91972 0x15dc060445b867e)) (q (w 0x29844c3811f0b42 0x179c13c85de88c7 0x11ae21f864484f3 0x180443d85090575) (w 0xf7c53a8a630c86 0xaee4ae836b0cda 0x1b141c188d700dd 0x2c6c32143df8f6e)))))) (q (q (q (q (q (w 0xf7e1c183df08db 0x1be3218d1100dd 0x66c6008273141d 0xe4c2d485a30346) (w 0x1e843da8c1312ee 0xf7c3cb82b10e9a 0x142139c6490f62 0x23cc02843df964e)) (q (w 0x11ce2d9876288e3 0x1e72247c6af0d89 0xbf423b83551cc6 0x16ec2dc8051002e) (w 0x1b143d883830b66 0x1b14235848f0f36 0x1ed461687b0891f 0xd5c2ec448f891e))) (q (q (w 0x123c0f686c486af 0x2992139c273091f 0x15742f34499943e 0x27bc53f84670912) (w 0x1ec415583910932 0x10f45bb82730f6e 0x126607b87ab0706 0x12643da83411265)) (q (w 0xe0c07b87ab087a 0x2f3c2be443d8f2a 0x49224cc5a10b56 0x190c68885050a2a) (w 0x128e2dd80508943 0x1e7a257c2ad0139 0x10dc1b187b7091e 0x133619783a2891f)))) (q (q (q (w 0x2dda247c48f0941 0x299401142c38586 0x1e5421e834f0586 0xb0e13987b7091e) (w 0x1bca21ec27d0eed 0x1674240893b096e 0x8c4418a650c0a 0xe0c3ca8181066a)) (q (w 0x9cc3db837b0586 0x13b41ef418185ba 0x81c50586e50587 0x35418f831d0f36) (w 0x265c34187ad1a1e 0x1ec43cb836505ba 0x1bc33687b7091e 0x1be3d281810f3e))) (q (q (w 0x1e6a250c21d0ee5 0x2c9c2768af313aa 0x12e452444b78f3e 0x3540c285c30c0a) (w 0xd9416e8997063a 0xa9c3cf86e5040e 0x1eac24784b700a2 0x1ec43cb818100de)) (q (w 0x80c57a877a81ab 0xb545c2831f1252 0x6043cf80d50f36 0x282c22a844481ab) (w 0x1bd42be87a5077a 0x1edc2768ab30e5a 0x1442dd8cd7164e 0x1e6c0f781eb03ce))))) (q (q (q (q (w 0x1e5c06a81e3170a 0x6043cf874d0f42 0x123c3d8806f0f56 0x356139879e80df) (w 0x27ac159844d0bcd 0x13846d9418188aa 0x74c23d8db2830b 0x123c0c28ac10f66)) (q (w 0xfba0c2c06f0f3a 0xfbe0c286450b66 0x11d45dc89010f55 0xc346d984670782) (w 0x16cc4ae87b303a6 0x494247806f0f3a 0x80c3bd4125830a 0x74c2be830d03f6))) (q (q (w 0x16e4215895d0f66 0x1bc3ce83ef024a 0xa9c0284125891e 0x23e0478bfa830b) (w 0x17820e9c4d50f1d 0x6162d085bb030a 0x1421f7ccf30ac5 0x5944134385870a)) (q (w 0x16d42de8b92888b 0x12de28983ec889b 0x139e3ca810f0f9d 0x142274c553003d) (w 0xe0445844b7896e 0x189c5f143818c5a 0x19fc39985b089d7 0xece0be83b289eb)))) (q (q (q (w 0x13f613f8281127d 0x14211ac23500a1 0x1ec42f45019246 0xd0c1184503905a) (w 0x16bc54081428463 0x14761b58a5e8287 0x114302846713c5 0x23a022c2fb025a)) (q (w 0xc2c13b877d03ca 0x15f42d0828f0fa2 0x203c5b8822903c6 0xf4c1f3897f077a) (w 0x2fac5598a79008a 0x21f43c284f7161a 0x1854002860d025a 0x1fcc45f889700ba))) (q (q (w 0xfcc28c851c808b 0x22fc022800510be 0x1144fe88c8808b 0x1163f9889700ba) (w 0x6c402881ff13b1 0x237460584f7011f 0x261c44b87f3117e 0x11446e8621117e)) (q (w 0x29a40478a0e83cb 0x1fcc02288dd117e 0xc0c0b5408f912e 0x267a0ffc60d06ba) (w 0xf4c1f384850152 0x7fc32a85c30b0e 0x183400282070416 0x2a602e8a710c42))))))))) (q (q (q (q (q (q (q (q (w 0x8a404d82490c6d 0x5aa04dc05d16e2 0x186c464810f073e 0x225c04d81ff0152) (w 0x7940478e1100a2 0x1f4c02288dd0c42 0x143f9887d0f0a 0x1f4a022c60d117e)) (q (w 0x2a6494808f9aaa 0x5ae002885f063e 0x11645f8045108e 0x232403084470269) (w 0x1fcc30a861b11ba 0x4d61eb841680c3 0x79602e89fd1362 0x23220ffc3630729))) (q (q (w 0x12245b382af08f6 0x119c24583bd0afa 0x23c30280fd03fe 0x184054812d05e6) (w 0x11446d816b108e 0x23e45f800510be 0x23245b384470c81 0x23c5a2830d1852)) (q (w 0x211c002885f00c2 0x22fc02288db02d6 0x18646c80458d8e 0x142047c2bf00a1) (w 0x9c402840a98402 0x5ae135805081fb 0x1420ffc5bd00a1 0x9b4028407980f2)))) (q (q (q (w 0x92613780508403 0x90a12ac24504a9 0x91403e4243848a 0x816122820480fb) (w 0x14211bc23700a1 0x16d4028407780ee 0x9b62db805084d7 0x142137c2450b81)) (q (w 0x91403f42398472 0x97612e805080ff 0x142119c23300a1 0x1cc028426584ca) (w 0x71e0e3805080e7 0x1c22138ca6d00a1 0x304028428f848a 0xabe1b080508183))) (q (q (w 0x14215fc97300a1 0x260c02842f38816 0xd8643480508617 0x1421cac2451715) (w 0x914624439f8872 0x105e66b80508817 0xb020aac24502a9 0x31d402842c1848a)) (q (w 0x111e4d280508873 0x142242c2451aed 0x2a4c028451d93d2 0x14ce65d80508a63) (w 0x22e2133c26700a1 0x2df40284539848a 0x132626480508a7f 0x2a9a258c4b100a1))))) (q (q (q (q (w 0x183c028454b848a 0x154e48380508a9f 0x1422aecaef00a1 0x6740284563972a) (w 0x15ae5478050833b 0x18f2068c0d100a1 0x33c028456f848a 0x18e1228062819f)) (q (w 0x1422b9c24514e9 0x18ec02845758b4a 0x3600680508aef 0x3a2bdca6b00a1) (w 0x9143af400f848a 0xda61b480508b1b 0x1422c8c6c100a1 0x129c028411f823e))) (q (q (w 0x164e2f68050894f 0x1422cac8d100a1 0x1c402843ed87da 0x165e6f6805080e3) (w 0x142017c02f00a1 0x914224459d8bde 0x60e0c180508893 0x142016c02d00a1)) (q (w 0x96402845a59c8e 0xf8612283e084b3 0x14202cc24500b1 0x59c02845b19c6a) (w 0x118e231805082cf 0x142122c2450575 0x120c0304051889a 0x113611b81888577)))) (q (q (q (w 0x4c2dac0490ef5 0x143ce45b78036 0x15f22ddc8351082 0x16fe5e785bd8946) (w 0x16da11cc2390b3d 0x1444845b7803a 0x1446145c18f4a 0xb2c42345c78f6a)) (q (w 0x2a040a188228b9b 0x23fa0a1c1f1196a 0x1d120f8cca50496 0x3dc071883319be) (w 0x7e41c2424b81ea 0x16462c887c6870b 0x14b46ad8d3d10b9 0x22aa2ecc6210006))) (q (q (w 0x233a2edc5a30b52 0xbaa2f5c2b11a5e 0x74a2f6c1e7059a 0x191421b84ed094a) (w 0xf020e9c2cb0c82 0x34e5c288e501a6 0x17be1508c7d0e19 0x17c6336836b0ae5)) (q (w 0x17ce1658c7b0f82 0x34446ab84e10f95 0xa42f345f78c86 0x263409f81410572) (w 0x13841e08a9f13de 0x1f2c03f8c290dce 0x1ef416b80ed1b66 0xae40f1804c8053)))))) (q (q (q (q (q (w 0x15941e6857d032a 0x13b4219842b084e 0x16e43e3864508aa 0x36cc2fb84370fa6) (w 0x1494575404d8c2a 0x10dc0268029081a 0xb0400287950bee 0x1f4c15385f10f82)) (q (w 0x120c2f987bd1b66 0x1252014c6150f72 0x1362df8db30856 0x284c27e858b0959) (w 0x12943e382b1182e 0x8b402687bd0596 0x10dc27687c10fa6 0xa42808e49082e))) (q (q (w 0x18343a886490c2a 0x2152014c7b90faa 0x3182026c6a9153a 0x13415981810b8a) (w 0x183457e844b137e 0x2a8a03fc64d00ce 0x13b41ef8645054e 0x93c09fc45500fe)) (q (w 0x1f0c3a880670f82 0x1f543ec80470f8e 0xa63e980290f72 0x186c3ec80470f9d) (w 0x1f1a0a0c7d50c2a 0x36433785c318c2 0x18142cc8437066a 0x1f4c158861d05ba)))) (q (q (q (w 0x1ee448b87d906f6 0x1c42127c0290f7e 0x49c1ef8aeb0816 0x364244815709da) (w 0x181437384670902 0xd9416e861d0906 0x93c3e08997136a 0xaba014c0290f7e)) (q (w 0x9f443b40d98392 0x2bdc69785eb044a 0x1e4c3dc8cdd0562 0x30dc04f8c8f0f0e) (w 0x1f0c3a8833f135e 0x4b401487d70fa6 0x30dc04f82a8824f 0x93e2a282f282af))) (q (q (w 0x7241f980c10cca 0x188c2d189868553 0xdac14282a8855f 0x1f4c3e1875111fa) (w 0x1f0430a80290fae 0x49e3dc87d5024e 0x1ee447e82f30181 0x19946618545017a)) (q (w 0xdac30a87d307e6 0xa43eb80050f82 0x49e3ea81270f2a 0x49c154c2850f71) (w 0x1f5c3e987c30ea2 0x1d4415441278052 0xa43eb87d30f86 0x159c1ce81388553))))) (q (q (q (q (w 0x1f3c2a381210996 0x30402382f3011e 0x1f0406c81c90f7e 0x49c3ec8dfb14c2) (w 0x1f4c3dc88fd0552 0x36601487d70faa 0x32bc3be83030fd5 0x4f4187893103ce)) (q (w 0x48601c82cb0c9a 0x4e62d185c50235 0x46c0a385c905d1 0x4e43c386cb0626) (w 0x3643ca813b0242 0x1f0c3a887b902ae 0x1f643108dfb17ba 0x1f5c3ea87d3024e))) (q (q (w 0x1f0206cc2a90052 0x3643de8dfb025e 0x393c3de411b8052 0x173c68f412181b2) (w 0x1aec3a081a70106 0x51434483fb02e2 0x27c6478c870726 0x16ac1a082ab186e)) (q (w 0x1f041928120824f 0x1f0c3ca811b024e 0x1ef43e980290fae 0x16ac511411b81b2) (w 0xa43eb87d30243 0xdac1f98572824f 0x4e63838c02825f 0x2f7427988ab0f0e)))) (q (q (q (w 0x1f643108a690b8a 0x2ebc26089a3025e 0x1efc153860d0282 0x1f0c3a8831f0f72) (w 0x46c00287c10b56 0x1f543e980d90f7a 0x4f609380290fae 0x1e1c5d781391761)) (q (w 0x1ee4279862117ba 0x1f0c3a884c10b8a 0x1f4c2d58a690c12 0x1f5401487d70236) (w 0x4e415387b88273 0x19fc38541398fa6 0x1fac04d845d0b8a 0x1ee410388fb147a))) (q (q (w 0x4e43df861d1a32 0x18245348bdd09e6 0x16ac3e187510c42 0x143e0813d024e) (w 0x1f5c3ea87d30236 0x185409741398052 0x1f0409381390fb2 0x28a208dc11b000a)) (q (w 0xfcc05e8665049e 0xbdc503412786d6 0x1f5c27b80d90f7a 0x49c5e881398052) (w 0x1ef416b8543046a 0x4f608d80d90c2a 0x1d1c11b8c6f0899 0x1ef416b80ed01ba))))))) (q (q (q (q (q (q (w 0x1f04002879501b2 0x46c3ec8615027a 0xfac0158ba8827b 0xacc05a8ab91742) (w 0x26c44fd866b0fca 0x1e5432687c700ba 0x1efc4c781390f72 0x1d445e98bcf0aba)) (q (w 0x1f5430487bd0f86 0x1f4c09e8dfb0f82 0xa608d80d90052 0x122005c2a30015) (w 0x3943ca80f91252 0x2d601487cd01e2 0x39407c804906ed 0x2d43e0404981e2))) (q (q (w 0x36611b8490816b 0xbdc07880490652 0x2d401487cd05ae 0x1a0c3e640b58f82) (w 0x390207cc2d90052 0x11c3df861d042a 0x1f5448189590fb2 0x46e3e782d90052)) (q (w 0x40c2738c830f7d 0xe440988615069e 0x190c08d81a11636 0x1e5407c82ab0c8a) (w 0x2d401487cd01e2 0x201a078c7c10fa6 0x1f5c0788df10bf2 0xb6400c80290f9a)))) (q (q (q (w 0x1f0c00587b881e3 0x1f4c05a80f10052 0x5043df40b58f82 0x1f0405a804881e3) (w 0x1ba205ac0290f9a 0x3e601487cd0a9e 0x2d43de8cc703f1 0x23e208dc7c10f72)) (q (w 0x1efc0a080f9116a 0x331c11b81e1042a 0x1ef43dc82e30236 0x2c4a07cc7c1016a) (w 0x1b2408dc08300b6 0x208c0b8872d034e 0xe4c2fa82cf0d72 0x323c47c82ed14b2))) (q (q (w 0x1d443eb88b50636 0x1f0405a87bd0f86 0xf7c2538df08273 0x4f601487cd0b2a) (w 0x1f1c0f781e70272 0x2d43de87d30562 0x18741cb41398f82 0x2da4081878b0f7e)) (q (w 0x8a410387c3133e 0x4e4096805d0656 0x1f4c15887c703de 0x4e63e080b50f7a) (w 0x1ee20a0c61d01e1 0x165c10e41398272 0x17d431b85a10c0a 0x1f5c45a82eb0592))))) (q (q (q (q (w 0x3e401487cd027a 0x2d43de81390282 0x1ef404582f081f3 0x22c0f587b88117) (w 0x1f0405a87bd01f2 0x2d630b86048117 0x3e601485690f99 0x4e64d78c670285)) (q (w 0x1f1a09ec2d90c09 0x16ac0a1c2a71426 0x1f2a0a3c7b90fa6 0x1d1c2cb81ff04d6) (w 0x1f3423b8479070a 0x504302424f8052 0xa43e6821d0553 0x7e4054874705ca))) (q (q (w 0x8dc0f042cf828e 0x72c047816a85d3 0x1f320b5c23705c6 0xaa20e5c0290b2e) (w 0x72c3a3821d05ca 0x22c0b580290f9a 0x1f320e5c2cf028e 0x1dfa154c02901de)) (q (w 0x1f445f586a90bb2 0xaa43ca805d153a 0xb7420787bf0042 0x1d440a086050592) (w 0x1f2c23b83830f86 0x1f34045802f03fe 0x115413c82cf0052 0x16843e38a130566)))) (q (q (q (w 0x72c0a387d30faa 0x108c07c40218f72 0x18343de87d90f7e 0x1f5404580390c12) (w 0x4bc6618126805f 0xbc010808b07e6 0x2424277412f8282 0x165c1e787cf0b42)) (q (w 0xb943df8747008e 0x1f34374860505ba 0xbc01087d50052 0x4bc3ec86210282) (w 0x93c1b48d0a8043 0x84301847708f2 0x25da010c0290f9a 0x1ef4010834303fa))) (q (q (w 0x3e2010c12f0fb2 0x2e143df402f85b2 0x1f3c23c83c1008e 0x8401786830c0a) (w 0xa43e6808b0faa 0x8609787d90282 0xb944da80f10c09 0x14c43a3821d1152)) (q (w 0x22c1ef88570b2e 0x1f5c25180290f9a 0xc2c3a3402f8042 0x165c017839b0a3a) (w 0x128c1ef85f90a36 0x22c01487cd0a02 0x1342017c0210fae 0x5c432c404786c6)))))) (q (q (q (q (q (w 0xa0c55e8c0d1902 0x190433687d90c12 0x17942d682ad0536 0x1f0c3a884550bbe) (w 0x1f3404580470faa 0x60402640f18052 0x33240b9852b0f72 0x13b450585c9137e)) (q (w 0x1d441228aeb0fb2 0x22c02383830f86 0xbc2c485b301e2 0xa43e680210fae) (w 0x54a023c7c70fa6 0x1f4c2d0802f0286 0x1f5c1fe808b0c8a 0xa43e680470042))) (q (q (w 0xa9c3f440218f72 0x1d3c15b85e68053 0x9d413b893e805f 0x3e2023c4fd0bc2) (w 0xc7c045c92902a2 0x3e628a859c81e3 0x82097c1c30041 0x14462814181ee)) (q (w 0x11220a1c7b710ca 0x34841ef8645029e 0x191c17b8bb91216 0x276c01083bd02a2) (w 0x23740a1836300ba 0x227470e87f90f6e 0x51e12c80208287 0x50c0a8c0e90041)))) (q (q (q (w 0x60651788c48287 0x14010824b1189 0x8407b81808387 0x50c471808b05ee) (w 0x1aec0f281aa8117 0x60634686870dfa 0x42c0c088030059 0x1744cf89b113f6)) (q (w 0x1e440b081cd113a 0x2374010808b1112 0xe0c42687f90f6e 0xca426288ea8117) (w 0x23743fc888910ca 0x22c0a188e30f6e 0x1407b88c48117 0x1edc04580f110ca))) (q (q (w 0x22e01080e90042 0xb2074c21d0525 0x22c41988dd11fa 0x1641ef40f18042) (w 0x235207bc4830a3e 0x275427686471116 0x20cc07b88c503d6 0x3c447180210116)) (q (w 0x2194016884d10ca 0xcb413140f18042 0x26bc633822504fa 0x7ac18d839318f6) (w 0x10f207bc2a3067a 0xc6c64e82250336 0x4b43c88393058a 0x22c419833d03d6))))) (q (q (q (q (w 0x50e46e80f10546 0x586108823303c1 0x20cc45885530339 0x9620c0c3830116) (w 0x34b20cec5011636 0x1e440ce88e302ae 0x22c41983831112 0x50c010818111ba)) (q (w 0x70c3db414381e2 0x82078c0f10286 0x3c43fc41438a26 0x16602c802081e3) (w 0xbac6298ddb1119 0x23e20c0c2cb067a 0x22c41980f10702 0x16619e80588387))) (q (q (w 0x1fe40f5893101e1 0x238a045c08b1066 0x3c604581c30a02 0x22c0e180bf11c5) (w 0x1a2c2e78a34817f 0xb401041c38e7a 0x2fc0788b1b0116 0x22e0f38930805b)) (q (w 0x2fe0cf890f026d 0x22d2078c0eb0041 0x6f401041cb896e 0xecc3358c8083cb) (w 0xc3f741fd8072 0x8ce2c7802c8423 0x2602122c6150059 0x116c461424b8b56)))) (q (q (q (w 0x19c423424f80ce 0x1f8213ac8351082 0xe45c642778156 0x20640c688308507) (w 0xa8c1ca885e831b 0x144c22084c28527 0x211c47e87de8537 0xaa60f589e08547)) (q (w 0x22fa156c4551135 0xbaa15bc7ed11fa 0x130415642c58662 0xb8c5fe42ad8bca) (w 0x47e08f80c0859f 0xc2e1c18a610202 0x7c001813f0e69 0xeb4321866d005a))) (q (q (w 0x1fc39a413f8dd6 0xc37583ad00ff 0x4fc276801f005a 0x2e3c56543138ed2) (w 0xdac336801f0cc6 0xc4e18587a30626 0xb400f800300fd 0x13b418985a112ba)) (q (w 0x1e8c39f8601027e 0x1da40dd82cf0616 0x1d2c1d686eb05ba 0x39c17282c905ae) (w 0x78c2de407f85c6 0x128c0e9413f876e 0x4fc112820b0412 0x2ff467882b50f46)))))))) (q (q (q (q (q (q (w 0xac437583ad0c02 0xb743b4801f18f6 0x1d2c03f875b0072 0xb9439f82c905ae) (w 0x93a0e9c2e301ce 0x74c01680171592 0x1da403f875b003e 0xdb41ff840905ba)) (q (w 0xb8c073874b075a 0x39c3b682d705ca 0x49a03fc2e505c6 0xe2c14387a311fa) (w 0xfcc1b583a7057a 0x6d415e87a2824f 0x1bac1d681270eb6 0x1da40de8601003e))) (q (q (w 0x1d4c16b874b05ba 0x39c03f86030536 0xb9439f82e305ca 0x5a093c2e301ce) (w 0x10243d184190192 0x47a0e9c36d07fe 0x1cfa08fc38314c2 0x6f408f801f11fa)) (q (w 0x1d2c301829b0ea6 0xb403f81d305ae 0xb8c073876d024e 0xd2c3ad401f85ca) (w 0x49c01681d3003e 0x1d2c03f829b0ea6 0xb5c17182e501ce 0x1704429401f8c06)))) (q (q (q (w 0x1f8400287ec80ff 0x23630e808c823f 0x49e00c812b1909 0x1812095c5c710c5) (w 0x132439a41bd892e 0x840b3826701ea 0x142c01041678686 0x75e0eb802083a7)) (q (w 0x2392127c0450a05 0x1434010428788ee 0x2334001884a8537 0xaf65b388da856b) (w 0x1db2167cd510b3d 0xc2e6178de303c2 0x2842189c4711421 0xcc5e78249046e))) (q (q (w 0xce2124cbcf0906 0xb5c3738a11046e 0xb430a82490bc6 0x92618983250ee2) (w 0x181a189cd370041 0x118c01042498492 0xcc62e284c0865b 0xd2e27d85af0c69)) (q (w 0xcb61c186210659 0x32621b6c5190059 0x227c26f827d1b2a 0x2bdc7228e5d0e1e) (w 0xcfc0ec82b10636 0x47c26383ec84fb 0xb7404643778706 0x1f7c081812d05ce))))) (q (q (q (q (w 0x136426d84ab021e 0xd3c1c183770fde 0x18e427686370b56 0x189401c827d0042) (w 0x2361fb833f194a 0x1c741f58ac30951 0x2341c682a10bba 0xac09b8133032e)) (q (w 0x2b7c166867d004a 0x76417682f111f2 0x26bc31c84d909b6 0xe413e86370b56) (w 0xfdc19f8ca50c4a 0x99c07a83ac804b 0x236002887101c6 0x8404688fd0fc5))) (q (q (w 0xac445f408d90fa 0x8400c8c1c832f 0x1d4c1018b9683b3 0x141428881890482) (w 0xc6a0c4c2d711da 0x8405d8d37069e 0x191457585b910a2 0x93c58d81d90312)) (q (w 0x19241c1816505ae 0x67205dc8c301f6 0x2ec4138021198e 0x1fb432488c30706) (w 0x5960c180208177 0x111419f86370b56 0x18b432483830cea 0x9cc12780bb0c42)))) (q (q (q (w 0x209a0c1c38301f6 0x11120c4c33f05f2 0x18b432483830cea 0x1f141c741d98176) (w 0xd5c5f78e5d113e 0x6240c181d90fda 0x2ee3bc88710176 0xd320c1c37b04e1)) (q (w 0x10ac32242a1846a 0x78c6eb85b90afa 0x173a17cc383044a 0x9fc2c586ed0e3e) (w 0x115460b8a1308ae 0x81c2c3824f07a6 0x2ec01686150706 0x33746ac427f9182))) (q (q (w 0x7ac127834f069b 0xbe411284450cc6 0x18541c1819704fe 0x104446080bb005a) (w 0xd3c663834c832f 0xb430a84450cc6 0x129c42842f98176 0x2ec01680210876)) (q (w 0x93c17c8dd7032e 0xe0c46088910cce 0xe346b1855e832f 0x894322824d09da) (w 0x375c0cb85ad04fe 0xac450985a105f2 0x18541c1824f08aa 0x199c46080bb005a)))))) (w 0xcbc7ed1122 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,572023679639806007),(2,5704785945),(5,37783101205456477013516329),(6,106115154255916),(7,98967120666669),(9,128657491853445),(10,130306422997056),(11,9335106463470297022591),(13,128657491853459),(14,128657491853475),(15,12013772953),(16,156),(17,1148557007965839517),(18,4612194975217422344217),(19,1393950400152250771268359146093710458164068358),(20,172882219932017626141366955146908994355206),(22,2080894),(23,1416251145682743528010609687572469736051703814),(25,129756600500365),(28,974901),(29,38388006895668354980618246),(34,116560380239984),(35,508966135212187695),(36,117110136389697),(37,508967238280519721),(38,153823748482181062094694002153940764983302),(39,64684246774943251159588916),(40,130306758541356),(44,1139456889307177005),(47,64683139731604748190015512),(48,14228562032),(49,1135037413930541101),(50,62870636594534725597626501),(51,69826572361793),(52,10201669764),(55,1139545957937119256),(56,8707732487688676220972),(57,86321394720812),(59,86321126219820),(60,112710479093804),(61,7516725301),(62,918813498284212269),(63,116561118691400),(66,14610114067294798987270),(69,30240126869539),(70,562986791423352857),(71,106114751537196),(72,4686022498754461663263),(75,1139539363417579677),(76,100066497314860),(77,37783433197298661401608217),(78,508966136420106257),(79,563012081533165628),(80,563003285440004149),(81,11678236816),(83,29017208250474767954673670),(84,11074052140),(85,1135012665723715625),(87,743134073442320409),(88,7969822202790015131801),(89,62129654997009),(90,140202162667698),(91,572025879400980525),(93,116556756058177),(94,106114550341728),(95,508966138030530577),(96,435803255473469442647319289900),(97,7099157834924654560267689219768375),(100,139102986444896),(101,89070979194932),(102,12215132311),(103,15771787308),(104,130306758828076),(105,12953510069),(106,105563317854232),(107,963871487609299096),(108,824256599350861868),(116,959367337890562180),(120,1745049),(123,279803767764884577730206965766),(124,139101979017260),(125,8523808833),(126,1062946280089681964),(128,68723033915437),(130,64685353588594872987426900),(132,215421515808933400127878594564),(138,10256632915856673923090),(139,688330328327437770552456183826),(140,6087934491217239547929),(141,10847014307804049907729),(142,1108014165489508556),(143,116561117773849),(144,563012082338537517),(146,9335160492920386289688),(147,7896062248093142466712),(148,106115221610535),(149,1135023667216056444),(151,12953329760),(154,1468220762421993489),(156,309514329593181927314299396102),(157,8389353557),(158,135254024560803),(159,9334782164709874696229),(160,1745077),(161,14832803936),(162,563009333559468092),(163,16979329068),(168,1482905),(169,139102516682848),(170,14698045485),(171,309519165111992945093902671878),(175,68723168157741),(176,6752310067929642459180),(178,10268344364),(179,527424119073378558381635641397),(181,1062955625938706476),(182,135252078248089),(186,571991241227755547),(187,968373437633699960),(188,1067474072463122642),(192,2292152465529934469777453033340934),(193,140203504623660),(194,1139541005436829737),(195,572025879736582189),(196,954831846116958269),(197,122609909063777),(198,9298023804345707298861),(199,1416257952161417415992676311125823542029172742),(200,12147392552),(201,531472589282271257),(203,116554742792257),(204,572010482681241625),(206,1144053406459207724),(214,95668317429913),(216,4021719004379605180441),(217,106114818719888),(218,2535581000597446228728349142097926),(219,135255902707751),(222,1108000970276003972),(224,140754468577376),(225,8032146198092026954443742073044998),(226,882795694502051888),(227,1139539909347999788),(228,106113677860960),(229,623987069653268567833969074220),(233,14832853205),(234,1108016364512493734),(235,128657692524640),(236,954832945628586036),(242,10805780576),(246,117108189265944),(248,563003285842567213),(249,292768064666460199),(250,563009882509778981),(251,6641336832673469333552),(252,11074297900),(254,38387564173814434376359967),(255,15906480172),(256,1062946280492335148),(258,810738653508698157),(262,1324083581899038754),(263,628950011599185539733217878069),(264,7895778487227327635496),(267,9076667383459068944559),(268,100067236438178),(269,508966138030694417),(270,117112149655684),(271,508960088569380881),(272,53332622934033),(273,2398315445104255746056),(275,59928551694344),(277,533583855219952354190379322967084104728580),(278,508960090381361169),(279,1148557007898992797),(280,4612068860683155251206),(281,101167351906430),(282,11745452076),(283,11476951084),(284,1071986469458173996),(285,1338770269389334223521617679613958),(289,1053937981793255469),(290,2023550),(291,1062966624209264821),(292,99516070953004),(293,563012082002993197),(295,116561118437488),(296,1139539909347606613),(297,1472735358306844738),(298,6420237143906712584237),(299,59928551694406),(300,139098757791788),(301,2150163224646783453100124716187652),(302,97318255829036),(303,7121271975399778410649),(304,12953575568),(305,14462684238689358585862),(306,130303604662316),(307,10940031020),(308,29016581061174612226916358),(309,15906725932),(310,139104127639596),(311,1135037413930401837),(312,129205368447020),(313,83571407069208),(314,954868686333665334),(315,138551350796352),(316,62129655382063),(318,309519165517821317464291876889),(321,100067638714487),(322,309519165554800374554386833414),(323,120410818928821),(324,3911115113777477492740),(326,135254628778116),(327,131403116462125),(329,105556404969513),(332,9408807860375689306208),(333,16980353243),(334,963823652745953312),(336,140199679352876),(337,819723855282479149),(340,562980193548214313),(342,9297667980387156361261),(343,563012083009724501),(346,76170222661910145186865249),(347,954831846116859949),(348,17114325136),(349,12147621973),(350,130306758639728),(351,77682191642742457229213740),(352,12886351917),(353,16979304492),(354,7821797822610455019565),(355,25692736069540179337207812),(359,1071986469458329767),(372,801732004144242732),(377,106114751643692),(382,508942496181952557),(383,314472437348885814598844350530),(384,8295819993983468025814271247327238),(386,34088551759894),(389,6678487057888774750328),(390,135254360105107),(391,30240126869509),(392,4169450602749327941673),(393,14698397874),(397,508942496182009897),(406,477883243171160557901677240364),(407,106115691372688),(408,4686036006805235433517),(413,106114818891930),(419,7821982483389450985517),(420,11602029752403040810052932383283328903455107694598),(421,563017029335490605),(428,954832945695694908),(431,4686022498754461163545),(432,8043735291420029386796),(433,141304224292960),(435,117110069280820),(436,119858714140716),(438,122609975935072),(439,7231862329361950122032),(444,810731501515186228),(450,119859922100268),(459,1107986675685179542),(460,9445602261634724921388),(463,129203690422316),(468,1139539363417530501),(473,52230493741087),(474,222108463161378),(475,108312768168068),(476,109412279795844),(477,116009349562500),(482,4990007617582793217391283436707893),(483,1459208065542299652),(484,563017031214702669),(485,128657491927237),(488,116561924366468),(490,21878079559),(491,21878194247),(492,1753287),(493,36573585135081780534747209),(495,16980344876),(496,9298212967625759424557),(503,105785658232683075817701406),(504,18777292710254116453385386059158986758),(505,141304358510688),(506,1148535566952284338),(509,1824016129241743426),(511,129203489095812),(514,1135035763789889620),(515,4686036009554417557595),(516,120407396073604),(519,14698307716),(526,101167217713272),(528,990898032772775980),(534,106115020038264),(535,1053939631060721826),(536,1107983375740846212),(538,4612194978516494032937),(539,141304359002208),(540,981878188195020844),(541,139102919041068),(543,139103053717600),(545,5172623582533229720967135235579945),(546,140751716122676),(547,117111747010604),(548,9482693913113416384557),(549,4686004472810744242207),(552,508960089911697440),(553,9298023788395004141621),(559,65893984260320816221569068),(560,35666521794946491247411209),(562,14027423841),(565,139104060350560),(566,1144053408338542689),(567,2576158202832879230024796780822534),(568,101167217795116),(569,1139541012483932287),(575,292766964819296303),(576,117661972979867),(578,8633945519091761758253),(583,139098422247448),(586,14161641669),(588,882805041156464749),(592,9076757451601916092548),(593,16980484140),(595,140204713009196),(599,508966136420081681),(600,139098758094892),(601,14967054535),(605,9076861055287489347748),(606,135252279730338),(607,139103993241757),(608,563012083210649645),(611,119311441764448),(612,981896879490097196),(613,119311441272928),(614,9445602261634725052560),(615,119311374647393),(617,119311374155873),(618,973048679308403792887886921734),(622,130300450308140),(625,138550612819992),(626,1480779325776184915966646556950532),(628,5387043813400995405877),(629,572022031446270014),(631,990910129817288800),(634,37480722275692616723480620),(638,61026586763311),(639,1139540453801558069),(640,17181941804),(641,12886376560),(642,139103053766752),(643,121510732996704),(647,121510330736736),(648,139103053258848),(651,121509793472608),(652,140202699579488),(654,12752019500),(657,9298154428528259072097),(663,2150175607069896720337866078683142),(665,130306758959148),(668,1135012663307706413),(669,4612122903879489069081),(670,12913288357382577635358),(671,139101375586348),(672,140202699612256),(674,140202699120736),(676,9445723876418527690848),(677,1135006066506440749),(680,101167284011060),(681,139101979516972),(682,1144036915530088606),(683,141304291885153),(689,76473634942671731918348332),(691,9445732885817342558304),(693,8670771446647633502252),(694,391853303446970393),(695,475403129933503033113273770009),(696,9445732885816805687392),(698,1153027619828269100),(699,129757070385196),(701,129205368406060),(706,12282355862),(710,8634058123377103904813),(712,1153027619827548204),(713,129203623264300),(715,129756667355180),(717,14295105588),(718,139102986543148),(722,99516339093548),(728,1067472970534256684),(730,729666712316706881),(731,1053962173263577153),(733,954868686333870134),(735,139101375733804),(739,1135023664531472449),(742,100063074754611),(746,139654017663150),(749,2535581007851886594623714654994436),(753,130306758606892),(756,8254881845),(758,32988905938979),(759,34156213124710885306589231),(773,117659824758903),(789,14757962780698666156122),(791,4228112409),(803,16980222109),(806,572019278774394921),(816,121501739556900),(821,572022027553349663),(827,29016617986197853984595992),(828,12752167082),(831,1751958535203815490),(833,14430150834),(834,14647012050793696116740),(835,14794586003383372529668),(836,1806001730732261442),(837,1783450743219552262),(838,15089733908562725355524),(839,1841997538375368710),(841,1108014165824995506),(850,1805968741356404742),(852,387348603703902224),(854,3252503),(856,3542058614219740479497),(863,3350817),(865,98966314582060),(869,3252519),(875,12147687468),(877,3219773),(881,3350845),(883,135254628515995),(885,89070240825351),(887,3219781),(891,3252551),(892,2875719),(893,12147957800),(897,140754468683888),(898,32040076413534074370097218),(899,218260172464162),(904,855784546461073558),(905,3187039),(915,74355727132375410454765585),(917,2292174755704602402217194485432326),(918,14499438098204019703812),(919,1769972933713297474),(920,14094360739),(922,89070240825416),(923,140754468642912),(927,89070240825384),(932,963859390498111574),(933,810737003167514676),(937,954852191243370580),(939,360328107062009881),(941,864780198695960640),(948,819744202422255670),(949,279803768502790377722012311582),(950,89070240825464),(952,12885942392),(953,135254024577171),(954,314468810017979611402234626054),(955,38083487850833777065590790),(957,729666712316706840),(958,163424709612943488351884935172),(963,1783483732595408962),(967,1765436344710070278),(969,1837526928123854914),(977,1134996176338190460),(979,262470491963644309505084358662),(980,292180146544197145004463169561),(983,14462819345579271913478),(996,210471569040521303720353382404),(1010,29016581061176261829853190),(1012,21103786612795120378584834491535310854),(1013,508929300431577105),(1016,2150175606163128555128804287315974),(1025,508931499656159237),(1039,29140413947945),(1042,508946892819054609),(1045,970583378695953333385852747782),(1052,562979093835259945),(1054,15053020599040051159106),(1055,16510501047),(1064,1053962173800874068),(1066,19344510362924130062434310),(1077,12013568054),(1078,139101173956728),(1079,34088551882774),(1081,98959536521240),(1084,314473947251642101741538902022),(1087,17614238565688349234385713802558873606),(1091,14647012061241271173124),(1094,16118228248874171040719107805424009222),(1095,14228693133),(1098,572024779084308546),(1104,990910679573217413),(1106,8634067138275356352716),(1109,262470491963644302907209203716),(1110,74357571977933870901641378),(1113,2150158270166174178968100162125830),(1118,29318886388639451832328198),(1123,508966136890007597),(1127,29016618017723051107713048),(1129,572025879736844333),(1138,14094360757),(1142,9335106465118758625376),(1147,954869236022583380),(1148,4026982453),(1149,563012081197359145),(1150,563012079385419817),(1151,68726725288027),(1153,140204711870548),(1154,270245118056177705),(1158,139104060350621),(1159,62129654865929),(1160,30240126844950),(1161,135254225862803),(1162,563003285439946797),(1167,626464157809045645435437686796),(1170,7933059319031923941522),(1171,5839167556),(1172,12349513891),(1176,3691421732),(1177,68725986992188),(1183,34088551882790),(1185,9298023787845046935576),(1186,1107991623554752662),(1189,139103992840261),(1190,117655663714311),(1201,563000534513328169),(1202,100059585093677),(1203,12751970451),(1206,544987237797502998),(1211,69827377856572),(1216,68726725247061),(1218,571992890830938160),(1219,563017030879158357),(1222,12349513892),(1223,106115020128409),(1224,508950742586228783),(1227,12953510042),(1228,100063477383175),(1229,508960089106333704),(1231,40134926082070),(1233,216197523877076997),(1235,46733271146501),(1237,13758660749),(1238,508966138030661649),(1239,4026966035),(1240,40134926139417),(1242,12953510058),(1244,572010485097603104),(1246,2576168112700792003365691481227330),(1247,508960090381426720),(1249,6174728277),(1250,237708971094752496350132379657),(1252,508942496047669280),(1256,91812442480648),(1257,50583239622709),(1258,50583239565348),(1261,508960089106317320),(1262,4169401049958951755801),(1269,436889300727308305),(1271,16980344941),(1277,30238247641096),(1278,47832447000584),(1280,14351864145614343290884),(1281,572025880072405054),(1285,4685981954812607651913),(1286,68725651243061),(1287,69827377725500),(1289,508966138030923824),(1291,563000536661000252),(1292,563000534983090216),(1293,563012082002788397),(1294,270246217769132073),(1296,680108421227929685),(1299,50583374045252),(1303,90168342880341),(1310,21103969179245190470663636960839802886),(1314,135253218680871),(1316,130856313733286),(1319,140200014823574),(1323,2576128491667288936085706539925510),(1324,14647012065089696374790),(1325,999917878962176150),(1328,121504424173621),(1330,9335106465116410019864),(1332,69827377856604),(1335,1148553160682094782),(1336,247722721268752392),(1347,11073413173),(1349,128657491853432),(1352,68725987008597),(1358,4169401049959085973529),(1366,12148031608),(1367,1053962173263904832),(1368,1053962173263806516),(1369,6174711827),(1370,382836206641291283),(1372,328789163828871193),(1373,53329065615377),(1375,139104127500408),(1385,1053962173263822902),(1387,1139541012483833908),(1391,204807),(1392,9298023804337721360437),(1394,32988905971753),(1395,9335106465120168443968),(1397,16980467932),(1398,101167352012950),(1402,16510238867),(1403,508942496047636512),(1405,77682560577619534917451926),(1406,6510305365),(1408,1139531112986681484),(1409,14831755346),(1410,954862087989035154),(1412,4169401045560368373785),(1413,128657491853352),(1414,119311239938145),(1415,172883715414947215111058485853499808677894),(1417,10846928736112460767240),(1419,572024230804463647),(1421,141304291393633),(1422,141300130111585),(1429,572010484829167686),(1432,696387),(1435,7099157834924654497211796542701598),(1439,5704925261),(1440,508960090515742797),(1443,310774765319299077),(1444,1139531659587993648),(1448,2515182218283056617553881714442244),(1454,1837510434241421316),(1459,139104127500400),(1462,2147688455),(1463,1053962173800874181),(1464,328785315336847385),(1466,7083837981071650357273),(1471,743134073912107033),(1472,68727530332221),(1474,106115154485412),(1479,1153027620230922289),(1485,1135035763589218428),(1487,90712930852872),(1489,663553996715348162935060037636),(1495,247724370804678691),(1496,8052280037359399938320097612021766),(1498,135254628819122),(1499,99516876472360),(1500,139103993102500),(1509,6174711875),(1511,12148056108),(1515,508966134272499729),(1516,831924723608161131886698168329),(1518,563017031214604365),(1522,508936997617082376),(1524,328801260268757017),(1525,436879402505281544),(1531,12147064872),(1537,4501537032622934777875),(1538,572025879401341013),(1540,19042611016973841802141704),(1541,572025878663045180),(1545,1134990673343651864),(1546,40134926131225),(1555,563017030140862524),(1563,68725584339004),(1566,14499438109751106387972),(1568,129203757678755),(1570,1139539363216203816),(1575,14757782585029880373266),(1576,4686022498754193219646),(1577,436884902009823263),(1580,4169292959168036372505),(1581,4169292948172920094745),(1583,140754468692181),(1584,508967237542551600),(1587,32988905971717),(1596,819754649057902646),(1598,4169459609950059102241),(1600,508960090515644448),(1601,1107989974220038294),(1602,104465886896278),(1606,2576145827663652890332513010057222),(1607,68727060914236),(1613,4990002658265853808806547877462162),(1618,68725987041340),(1623,35665341045682192544636950),(1631,896281203341713493),(1635,35737685041193),(1638,32989040255012),(1639,819684822552518693),(1642,140202431144114),(1646,4612194960923569856553),(1648,7969822190145161576581),(1650,172883050800909704340255580229150282219526),(1652,61576678121517),(1660,982944340424173133789904551940),(1666,14228750533),(1670,999917878962077875),(1672,17181941995),(1682,508960089106333764),(1687,119988322805682997972582406),(1691,120409275383965),(1693,436871705521209361),(1707,17181941965),(1711,98960409002033),(1719,1736771),(1720,140745810444332),(1726,531454995149824019),(1728,4169292952571235082265),(1730,1134993428028817452),(1733,1139531666634997812),(1734,963840147165290563),(1736,328789163828871173),(1739,15839297573),(1740,14430150839),(1748,128657491853384),(1751,14430150837),(1753,16510501045),(1754,68723839246386),(1760,1053962173935091798),(1771,141304157175905),(1773,508942496047751215),(1776,139103926198392),(1779,118210453495961),(1780,117110136389744),(1783,21104030014093995831937954097104289798),(1785,10256772556582583205911),(1786,30240126902313),(1788,14430126243),(1789,138546988621889),(1790,117110136389752),(1797,2292184661037272306932420326916102),(1804,100059585093672),(1809,100067705274412),(1815,7099135544145080955622219556569110),(1822,9297974253752878661756),(1825,5369307143),(1826,7583834119),(1832,12282405017),(1835,135254292873327),(1836,74356833860430607252635710),(1841,1720503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2373421 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac40f58c590ced 0x10dc00588c2849b 0xb4438824d088a 0x170c705427f8176) (w 0x146442086691bb6 0xb430a87790532 0xa663d581890176 0xbe630284810669)) (q (w 0xd3c0b8829907e9 0xac40c48af70636 0x2ec0168197049e 0x7c3f688c10706) (w 0x209a0c4c7ab0042 0x21c413e80210b4a 0x93c3f6818904fe 0x22440cb88c10706))) (q (q (w 0x230c21b85008313 0x93c448827f0312 0x230405d802d032e 0x14020c4c7ed0706) (w 0xb421b8445049a 0x1854221424d8176 0x230c0c483d90a32 0xb412787ed049a)) (q (w 0x65c1c188c10176 0x3b4194427d9122 0x12e43a98583149e 0xb5c3028cd506d2) (w 0x209c5e7830d131a 0xb430a838304fa 0x2c0c483d90176 0x1fb412688c310e2)))) (q (q (q (w 0x22440cb8383049e 0x33e404240bb9182 0x65e49980ba8313 0x65c1a0833f10e5) (w 0x2d20cbc0bb000a 0x289c243882908ce 0x14073879a816b 0x32fc2c3424d8176)) (q (w 0xaac4e183910ab2 0x19741418829069e 0x8bc69b824f0cbe 0x77c23686430046) (w 0xe0c1208097003a 0x2ec002879b003e 0x2ee2011c1971062 0x8c06541df840a))) (q (q (w 0x8e05d80050f36 0xce40a781631b15 0x28c03980750046 0x1e6c00f81971062) (w 0x1d2a011c0bb000a 0x1f4133843b0992 0x1f604a80758c8e 0x1f4011809300e9)) (q (w 0x8e12681971062 0x2ac203ac2410195 0x1f61998d37047e 0x14345b3859f1561) (w 0xa44016846d00ce 0x25403e82b90516 0x143cd801f0706 0x259c12a407d8c8e))))) (q (q (q (q (w 0x197c2cf40938666 0xef42be809300ea 0x190400f8b1b016a 0x2ac46c584ed15ae) (w 0x1d632381ad1602 0x24e0e384c9073d 0x6b45808ab100ea 0x934011864700fa)) (q (w 0x20c4002879b0706 0x8e01080bb032e 0x10ec32384b108bd 0x162421d8c4480eb) (w 0x11a429485fd0c56 0x1a9462786490072 0x84002821f1bb6 0x79c0f48009000e))) (q (q (w 0x73c48883b303a2 0x93c05d82cd05d6 0xe0c17581e900ea 0x158a003c2cd0042) (w 0xf7c2868a65003e 0x185449f834f14de 0x2ec2938021000a 0x1c19e8075067a)) (q (w 0x73c17740078042 0xb2003c2cd000e 0x60203ec383041e 0x25601c82cb1332) (w 0x2543b089910eed 0x5f42ad85591796 0x272415589af043e 0x8204ac33d05fa)))) (q (q (q (w 0x13f42f7407580ea 0x13b411684d50f1e 0x2cc405d83b307be 0x25403a82cb1332) (w 0xe41c18007049e 0x8c03e8649032e 0x9c445640078176 0x148413382dd06f6)) (q (w 0x1f4003861907be 0x25605d80230042 0x5f43bb828118f9 0xbf44e482ab043e) (w 0x19247228095067a 0x8c03e800705f6 0x1e1c1824f0176 0x3334446818908fd))) (q (q (w 0x199430c884a812b 0xbf44d7834f0302 0x375c0168d85067a 0x1e34442824f1bf6) (w 0xe0c29380070f6a 0x8c0108197000a 0x3dc3fb40078176 0x93c6c288850f1a)) (q (w 0x1ed401180210706 0x2d60cb80bb000a 0x25619e8c530129 0x68c131827b1745) (w 0x1a6c0428393071a 0xbac16688870e5a 0x39c2184085867a 0x36c091801f1906)))))) (q (q (q (q (q (w 0xd3c08a896d0fde 0x624396838d0d56 0x8404281e903d6 0x1f430c806f05f6) (w 0xcf44d78c67000a 0x88c3aa40859662 0x93a01ec03d0082 0xf4042819b1392)) (q (w 0xf605d8383067a 0xea400d8097027d 0x1f40c1850d0a42 0x2d405d8021007a) (w 0xf41ef8023000e 0x6e05a8023000e 0x6c330803d07bd 0x2ec01180b5000e))) (q (q (w 0xf619e82f08037 0x2d401e893100e9 0x2ea01ec01b0046 0xb0c05a407d9662) (w 0x73c26a86aa810b 0x122449f886f1be6 0x7ca04bc005070e 0x73c26a826306a2)) (q (w 0xf1a065c19b012e 0x45c1ed8a270826 0x98c34586ef0d5a 0x269c065893f06a2) (w 0x141658999012e 0x66c559855f0442 0x21403a80390ac2 0x8c05a800700fa)))) (q (q (q (w 0x1d601e801b0176 0xfc02089110ec1 0x2ee41de825a80fb 0x247c56984ed0b12) (w 0x87c035834f1a6e 0x191c5a082fd0556 0x16ec34b801f049e 0x841c180951402)) (q (w 0x26bc0f48c6703c6 0x2cc405d807d067a 0x2d400d803d00ea 0x1e05d8023000e) (w 0x6e07a80e30f45 0xcf419f82670b8e 0xcf46c240238042 0x8e0108023067e))) (q (q (w 0x67201ecd850041 0xe0c19a806b8572 0x8400f8023067a 0xb42a9801680eb) (w 0x53c0a580a30542 0x8c19e838300ea 0x15ea00bc021003e 0xe0c00f801700d6)) (q (w 0x5e0118021067a 0x8a00fc4370059 0x2a2a035c33d07be 0x1ac2888521000e) (w 0x5c0dc80731602 0xb9c19e80210046 0x24a035c02101d6 0x6e4580806b0806))))) (q (q (q (q (w 0x8419e801700e6 0x1c3d940178046 0x1ae05d8005091e 0x8400b84a3121a) (w 0x5e011833d05ce 0x2c6a011c51b0b39 0x11ac3208383094e 0x8e01185b704da)) (q (w 0x8e011850907bd 0x1d60ff826b0b6d 0x1405d812d0045 0x24e2a0802c810b) (w 0x283204ac5e90c6d 0x323c04a85a90e0a 0x5c002808d004a 0x96046853b00f6))) (q (q (w 0x2c245b687e31179 0x1fda046c0170342 0x9400b89c9010a 0x32e01287f6812f) (w 0x261469b80f510d5 0x240c323802d0b6e 0x32c05d8021097e 0x5c1a780970712)) (q (w 0x25e0468005025a 0x21400dc2670035 0x1405d82fd0042 0x331c00d4085804a) (w 0x21404b8021004a 0x96200dc0050176 0x25c010801b198e 0x6e03d808d010a)))) (q (q (q (w 0x2ec09680750b2d 0x2ae444c4025800a 0x1ee24f83d880eb 0x20b2042c0171999) (w 0x2ec42c408d808a 0x32e1ac80ba812f 0x97a075c1db085d 0x141406440f78646)) (q (w 0x45647b80968193 0x5820bec2e306d1 0x5c18d416183f2 0x5d61ae81748303) (w 0x5aa0c1c6210ca9 0x1844335416b83f2 0x66e00d856e8313 0x30a0cec5390395))) (q (q (w 0x184c3d440c38c22 0x68e56f82688343 0x1f920d6c6110895 0x1864016404d809a) (w 0x72e30b802c8373 0xb20e7c66d0059 0xdc401641d186f6 0x7ce1b5802c83b7)) (q (w 0xb2107c5d30059 0xdcc016421f8a9a 0x88e1ba802c8443 0xb2116c37f0059) (w 0x1744016422f86fa 0x9061f9802c847f 0xb2126c5450059 0x199401642558cc6))))))) (q (q (q (q (q (q (w 0xb6334802c84b3 0x175212dc6490aa9 0x19242ab425f8c92 0x5360a6802084c7) (w 0x820adc15b0041 0x58c010414b8296 0x5760ae802082c7 0x820a7c14f0041)) (q (w 0x1e401042678a42 0x386070802080f3 0x82071c0e30041 0x147c01040db81b6) (w 0x6ee0dd802084d3 0x820dfc1bf0041 0x3cc010415982b2 0x3d607a802081e7))) (q (q (w 0x82073c0e70041 0x1cc010407780ee 0x6be0d7802080e7 0x82136c5070041) (w 0x1444010427b8a2e 0x860b4802084fb 0x1d6a0b4c29b155d 0x68a13fc0f301c2)) (q (w 0xa2e3be886f0c5e 0xa462c3836d07b1 0x7d64c081f513a9 0x5a214cc87f13a9) (w 0x744016416984ce 0x5f40a783388543 0x74412a42b9846e 0xb3617182b88587)))) (q (q (q (w 0xbf607180f50eb5 0x86611781d10431 0xc6e1ef84a30975 0x1d940ab80f1012d) (w 0x274c04b433d909e 0x218c1ef831b09da 0x7ac17682c9067a 0xc6e30e82f103c6)) (q (w 0xc6e18d88f91069 0xcda19ec1eb07bd 0x217a12ec02104ba 0x9a4322431b8636) (w 0x2aa1a6c0ab067f 0xd361a6809709fe 0x128c14981eb16e9 0xd3418d879f0156))) (q (q (w 0x122c59f8b5c8157 0xbb40f785fb0d1a 0x217a1a6c9af05e2 0x214c18d879f0336) (w 0x218c4bb821886a3 0x18745768319062e 0xb2441a81030946 0xbb447c813303d6)) (q (w 0x1e7c429805d05e2 0xc6c2d082e70656 0x187439381aa8433 0x20d435c89b1182a) (w 0x23e452c834d0592 0x1d9404b85ed05da 0xb9c195879f109e 0x3a2055c31b0156))))) (q (q (q (q (w 0x40c41a82c915da 0x165c09988f905da 0x2ac429805d06a2 0xb9c18d832b0f3e) (w 0x2bf43f440ab8432 0x6ae039802081d3 0x11d4263836d14b5 0xbc61558b488433)) (q (w 0xe440c489ef031d 0xaac30482f10b92 0x398c40c835501f6 0x19c05d84770a12) (w 0x20b426b881d0eba 0x2c1412140fb9042 0x10340a781550672 0x6e40ed825882ab))) (q (q (w 0x90e2db8aae831f 0x88611182210145 0xb0a111c24504a9 0x1405d42ab8372) (w 0x2ac3f040bb84e6 0xb0e24d8d048157 0x1e8c172814d0365 0x1cc03b82610a3a)) (q (w 0xbc611a833280ef 0xc5e07689291c79 0x4a411243198646 0xa9c18c883103d6) (w 0x1c2094c7f70646 0x2e6c038c0a903fe 0x265c0a6814f0f46 0x76c16e82710572)))) (q (q (q (w 0x8fc16785868573 0x3d404b42cf848a 0x1d2a18cc383000a 0xc64171c2e505c6) (w 0x96218cc2d70036 0x12841cf431b86da 0x6f2199c1f90b2e 0x9520dec493079e)) (q (w 0x94a19cc1db0372 0x1d5c2af83d70a56 0xd260488348869b 0xcd21a8c4771561) (w 0x8bc17843558296 0x8b61168354845f 0x1332178c1bf0145 0xe640d781bf05e6))) (q (q (w 0x37bc39480c286ab 0x4c21abc6210d1e 0x22aa098c1a3162e 0xc1427585350412) (w 0xd7458b817502fe 0xc1616b822e8347 0x1e9a1acc24504b1 0x34ea0f8c2a503e2)) (q (w 0x41e3d388ab020e 0x1884278852b0691 0x268c5d78106854b 0x35f45d8410783e2) (w 0x1e1c08382970416 0x14bc02641078c1a 0x26fc1df855f033e 0x1f220f8c9dd08aa)))))) (q (q (q (q (q (w 0x24c0c7429789ca 0xb2c2b681a08693 0xda60f982548343 0x841308265066d) (w 0x1321b5c14f0356 0x2aec4cf89b10212 0xdc662f87028213 0xe9c1b9c24d05e5)) (q (w 0x52c12e437584b2 0x24c44fd823a84bb 0xcda11dc05d182a 0x9c20acc23502b2) (w 0x7cc1d2437783a2 0x1d2a1bdc12f0482 0x233a1bec2cd029a 0x564051437f8562))) (q (q (w 0xe0607985b482b3 0x20821c3c48f0f69 0xe2600d850318b2 0x14721c5c27d0c85) (w 0x8bc051438f83a2 0x5c47c422d845a 0xe4600f8736845f 0xd52124c2490f65)) (q (w 0xdcc1ac43558646 0x7cc18280bd074e 0x3342b340bd8482 0x336263836d0432) (w 0x72419181db0749 0x8fc12a42198482 0x72c18d4305848a 0x232c4e188c08397)))) (q (q (q (w 0x83e10782228637 0xe02111c1d10625 0x6e4037436d81c2 0x5c40b783088373) (w 0x5be165804710aa 0xdce07380db0ed9 0x6c40c4381859a 0x3cc1ff43958f3a)) (q (w 0x6fc110439981c2 0xe921cdc3a30756 0xbc2110c221035e 0x130414a83a7035e) (w 0x9141b4820f0b86 0x1d43d9420f83e6 0xbc614d885080eb 0xae616482b90459))) (q (q (w 0x3b419284711c79 0xe9e0df822c8747 0x7cc0d781bf02b1 0xbca0acc1f30742) (w 0x8861cd808f0442 0xcda1cdc0f50ed9 0x52455a415b82b6 0x52634488ab0d66)) (q (w 0xea630887af1405 0x1cb4365820d1af9 0xfa2106c78f0d16 0x664354820d00a6) (w 0x1e5c72186090006 0x28c11a833680a7 0xbc613382f08757 0x1da2024c0490eb5))))) (q (q (q (q (w 0xe6a1d6c0e301ea 0x3d43d1439b81c6 0x81c1f843c181c6 0xb7451e831d0b92) (w 0xf1e17d838306ca 0x21e204ec2b30139 0x323451e85e1053e 0x4c21e6c765109e)) (q (w 0x4da1edc609112a 0x11c145890f0166 0x5240ba8ab48167 0x97417941379156) (w 0x9760528ce48293 0xa2e40c83250aa1 0x45e10482d1022d 0xa2e41a828b0f39))) (q (q (w 0x1e3c02b82b31625 0x45c34240578d92 0x56c10041178d5a 0xbcc13080a3046a) (w 0x60a0adc1af037e 0x85c05142018b96 0x18740d781bf065e 0x8d602a83e6842f)) (q (w 0x48c06f8aed1249 0x6443ee432f8646 0x168c04e41918906 0x208454e80270d52) (w 0x193400181990792 0xfae3ae8621080e 0x1bdc0cf872307dd 0x1d2a1f6c3d70d52)))) (q (q (q (w 0xfbe2d884790b2e 0x2fac5f289fd07d9 0x17454e845507e3 0x20641f5882107e7) (w 0xb8c34143eb8506 0xb8e26384751142 0x17417189fd1051 0xfac0a188191042)) (q (w 0x2f5c3f24143905a 0x27141148c090082 0x36bc44942e386ba 0x6440a0814287d7) (w 0xa9c50988988287 0x1a0a1fac8d90b56 0x15b44658dfd05b2 0x20bc42482d99132))) (q (q (w 0x20c20a1c1910286 0x6dc11441918282 0xab402e8a9d0b86 0x236c0dbc2a71136) (w 0x50e0a18190855b 0x5040a180f10f35 0xd9c0fc80d88287 0x168c2ef419185ba)) (q (w 0x11dc41f43678b8a 0x26c10381d487ef 0x13042e182dd1042 0x18743108191054e) (w 0x6463cd882d0fba 0xfdc1c783ef0c09 0x9041a441d585ba 0x64430e81d48693)))))))) (q (q (q (q (q (q (q (w 0x9040c5899683ab 0xb7415582a10d06 0x75415384c10b86 0x1f7430e882d0322) (w 0x15ac12f85868317 0x39620b0c21502c2 0xb7c10a8315069e 0x188406f80ef0e96)) (q (w 0xcbc30583230c3a 0xa9c0fb40ef905e 0x8642d581918fba 0x62c00680ef105a) (w 0x872077c8310286 0x8a4103860505d2 0x20841c4805d03c6 0xfdc3ee80251abe))) (q (q (w 0x206c3cd83190c3a 0x140c00587dc804b 0x9640d8483004a 0x8542238c410039) (w 0x165c06f874b03f2 0x9430e83f70b62 0x37e11f8238804b 0x50c07780251061)) (q (w 0x940058502804b 0x20c4077881b0fba 0x122005c1410906 0x1aa43ab402581ca) (w 0x2fc00180470e7e 0xeb407a845503fa 0xc9c131859103da 0x43c657404985ce)))) (q (q (q (w 0xb2c498873f0e92 0x13bc0f683ad01ea 0x13b407180390092 0x15f42d08635002a) (w 0x15d2024c6210706 0x396193826302b6 0x1241e780e3076d 0x13a431b40498016)) (q (w 0x1aa2008c0110032 0x276c0fe83e3121e 0x98c001859108aa 0x4241064019808e) (w 0x66405f85910056 0xe0c01c82630032 0xdaa00cc931008e 0x7b400c802b825e))) (q (q (w 0x14cc00881d30132 0x73403e816b0b42 0x188417383270092 0x24c41d640118016) (w 0x440fc800b03c6 0x1744ed88d88023 0x441cd40198f66 0x178c0e9802a8093)) (q (w 0x12746fc84d28057 0x74c0158019077a 0x1fd40b585e308ee 0x4600888990092) (w 0x5ac2d0809d09c9 0x7343fb864d061e 0x226c46d800b0f6a 0x46008884b0782))))) (q (q (q (q (w 0x663f985cd1209 0xae1a180b70b56 0x42024c14f0041 0x1fda015c00b0056) (w 0xc466861b036e 0x3be6c087f68133 0xac46d87b51136 0x46078800b0022)) (q (w 0xbf2015c5ab016d 0x354084c01b059a 0x62e29c80aa8287 0x4406a801b0286) (w 0x50e07880118016 0x736425822f10c5 0x1df20e9c2cd0811 0x2fc4cf830f0116))) (q (q (w 0x168439a873f008e 0xeda0eac57d070a 0x7541e5857901be 0x3d407184e903a6) (w 0x50c0af88f903da 0x37e0058a870016 0x74e3d9801b10c1 0x1684509829502b1)) (q (w 0x1f7c4ee83bd0afa 0x20d43ce8847064e 0x56641d82e7072a 0x4e61a18ca50271) (w 0x53417281f30669 0x5640fc80a90ed2 0x1d841ca88350272 0x2c0a182e701be)))) (q (q (q (w 0x904193822081bf 0x7b20eac2e702b3 0x50c06f81d50212 0xc9c1bd41098016) (w 0x2c0a182e703ef 0x7ac042420d81be 0x834055801b0f2e 0x21600581090686)) (q (w 0xb9c1ca81591069 0x50c00580850546 0x1f8a042c62d01be 0xec443383e700ba) (w 0x21406fc7a1075e 0x20844ee882c810b 0x1912084c7dd0f36 0xf7a0a1c4a30936))) (q (q (w 0x17c3ce415984d2 0xef4153836e80bf 0x424410882d0fba 0x1f7c62d883a841b) (w 0x23e410cc847199e 0x564241820d00b2 0x4f46f442218022 0x4f6464861b08ea)) (q (w 0x71211ccdaf0fdd 0x11544ee82a7077a 0x4f41f58239038b 0x714423413d8006) (w 0x88409e87df1076 0x241209ec01102b2 0xb24106822180b2 0x1eb430d8683024a)))))) (q (q (q (q (q (w 0x1e7406a87970006 0x440ac8483027a 0x77401a8204827b 0x20a402c8ccc83bb) (w 0x78c24181dd0d06 0x316c42341dd8006 0x1e74102c7df1076 0x4f40f1815903ba)) (q (w 0xb6c34141dd8022 0x1a0a11cc7351126 0x316c464423f85ea 0xc11c823f0fde) (w 0x81410181fb03c6 0x492102c1e302b2 0x81406a805f0c36 0x4f6008813d03ba))) (q (q (w 0x28720eec1531035 0x8163f9882d00b2 0x10fc0ee80fb1b15 0x3ec02c88f881f7) (w 0x86440c40fb8906 0x3ee0ac848f01f6 0x3ec0a983291319 0x920eec011027a)) (q (w 0x54c0ee81fb0406 0x96008813d01f6 0x1fd40f582a700e9 0x440ac882f11b2) (w 0xb643fa4011804a 0x943d988490022 0x2a7402e83f08023 0x212c46d84550fee)))) (q (q (q (w 0x2143da80111136 0x6c0ea8862804b 0x236a03ac0850f6a 0x9444d807501de) (w 0x4404287b50016 0x1d60a185be804b 0xdc2077c1cf0a01 0xb9c102413d839e)) (q (w 0x56424188470b36 0x1f7408c820c8287 0x50c0ac81539042 0x1644b241438282) (w 0x50e24181590286 0x1154463826913dd 0x1d43d2879f0f62 0x50c122879b024a))) (q (q (w 0x3bc011879e83ab 0x75416587970442 0x8e24181430f3a 0x4600880250722) (w 0xec44338d2510f9 0x3ea012c011075e 0x21444280250282 0x64c43a40258022)) (q (w 0x8c21f801f019a 0x1e8441b860d004a 0x2140088881110a 0x2dc41038afa8023) (w 0x9607184088047 0x2ae41b2815b171d 0x7e40f1873f0e6a 0x16a42d1834c810b))))) (q (q (q (q (w 0x42066c45514d2 0x5841db40fb9b32 0xb74042861d0afa 0xf641318913010b) (w 0x18742cb82dd01f6 0xd7c64640fb8022 0x1bac39f8a3d135a 0x50401280d08283)) (q (w 0x4417d84750e62 0x23fc310801b0072 0x9607a800b0b42 0x134c452847702f1) (w 0x13b427c8015004a 0x16840ff826b14d2 0x96005801b01f6 0x15f40fc84a10f45))) (q (q (w 0x165c46d89dd077a 0x226c00887f70c3a 0x134c10a8a4881a3 0xf4c24e85c30782) (w 0x2a7423b83bd0bbe 0x10145cd89dd08aa 0x16840ff826b09ba 0x943fb889b01a2)) (q (w 0x2fa2012c0110906 0x169c2d78ca50512 0x10c00087550ede 0x601d80b70686) (w 0x1fdc44d8d8111b5 0x120c01280010077 0x2c00d82770016 0x7b401587b08003)))) (q (q (q (w 0x600580010f6a 0x2140f181030045 0x1cd41dc857d133e 0xb7430e83b70e7e) (w 0x8e2cb80e302d6 0x3704081810d078d 0x1cfc277899f1362 0x82012c3b70812)) (q (w 0x7e40f086e704ca 0x9429982df042a 0x4bc07a80e315be 0x25dc2768167002a) (w 0x16840ff826b14d2 0x188400d861d0046 0x35c17e40158072 0x2ac195819d098e))) (q (q (w 0x4400a82e70022 0x6005801b0002 0xf2c10380af0af9 0xfdc1b28271063a) (w 0x226c4cf810305ba 0x6c43187f70c3a 0x9ac1fb8b9a802b 0x1874000801503fe)) (q (w 0x33a2000c00b0022 0x401d83430056 0x23f43d840018016 0x563da879703da) (w 0x2362000c00b0002 0x1d2a011c8991b02 0x1d430e821d0ee6 0x1cc2012c4a30b2e))))))) (q (q (q (q (q (q (w 0x8540fc856b06a2 0x1d4012844705be 0xe612388e4804b 0x1a4a03ac3f715ad) (w 0x16cc03a82d5050e 0x430e833f0b72 0xc6440d40758022 0x90c23b82870c0a)) (q (w 0x2be1fb8b0a810b 0x16cc2dc861d15ca 0x1d42418059067e 0x37c008800102b2) (w 0x7e42b5801c8003 0x874223801d842a 0x187416e860508ee 0x398c00840758b2e))) (q (q (w 0x9ac008861d023a 0x1d6008807503fe 0x1d540f58b710edd 0x2c01d81390082) (w 0x160464d404180ea 0x13bc0c78339049a 0x1634175850f0592 0x18742be81e3001e)) (q (w 0x90418283cb05ce 0x44000834903b6 0x16841a18094801f 0x10401d8343001e) (w 0x1d40c580750016 0x2c00a800b0036 0x3184410400b81be 0x1f7419c82a70b86)))) (q (q (q (w 0x9406981cf027a 0xef46cb8c58801f 0x4243ee881b105a 0x6e400780391042) (w 0x5600880010016 0x542dc85b30109 0x2c0dc861d001e 0x1a4a007c0110002)) (q (w 0xe4200ac5b90b66 0x3e000800b001e 0x16e41b8804b015d 0x9542e1833f0b42) (w 0x76c0e780ef060a 0x44000800b0c3a 0x6f41998bb8804b 0x1641ef84a315ce))) (q (q (w 0x9430e84830156 0x2c0dc800f0036 0x398a000c0110002 0x3c4000400b88ce) (w 0x9040f983748003 0x2e6a008c1c9001f 0x386200dc1ff04d6 0x661a1801911fa)) (q (w 0x1f7a012cdf50fed 0x16e434940398422 0x20b201dc64515d6 0x1e6c41087dd153a) (w 0xdc01a83e08083 0x1814207840d0802 0xde23d861b01ca 0x363403e81390569))))) (q (q (q (q (w 0xcea03ac609009e 0x212a042c155029e 0x35bc09c8025804a 0xdc03a409580fa) (w 0x9841d5403781ca 0x53c1b581bf035e 0x20c2057c03700eb 0x2ba068c827180a)) (q (w 0x1034200803704de 0x3442d5808c806f 0x25604a80011062 0xba057c00101ca) (w 0x11c05f84550476 0x168426e82631ae2 0x1ed442581ad04de 0x344534807d1ade))) (q (q (w 0xdc27680af0b42 0x103420080010706 0xbc073828c805f 0x1e4a017c47b0c36) (w 0x95c3d7882b0402 0x1b8c37b83d713d6 0x3441a286dd0db6 0x20843ee8c0b0c42)) (q (w 0x20c440c881d0eba 0xde3048001104e 0x13c082832d0569 0xbe000802f009f) (w 0xbc04ac0010129 0x29a427b8850805f 0x16840ff826b0036 0x2be017800101ca)))) (q (q (q (w 0x1d74304846f006d 0x209c27b8001104e 0x9a01bc3830002 0x7f422a864d06ce) (w 0x1fb445f84070792 0x21c43bc88411122 0x43108037065a 0xffa013c12d0c12)) (q (w 0x39c010817d029a 0x98201bc5231736 0x13d205fc34f04ba 0x2e3c63087e90b16) (w 0x193401b8411017e 0x98c46d8afd03fa 0x1e3430481bb00ee 0x1fdc00088c3110a))) (q (q (w 0x9c42588311136 0x13c057849f005e 0x4e441340278002 0x9a017c8710ef2) (w 0x98c2224027812a 0x401382e7006f 0x2565e78a2e809f 0x261c04a85ab00c1)) (q (w 0x18840138001009e 0x1fdc1de89dc809f 0x2f3c44d82bb0afa 0xaea057c0011186) (w 0x230c42580af0132 0x62464040998002 0xf5c4f583010f1e 0x1e1c3c9872f0dee)))))) (q (q (q (q (q (w 0x17942f385c50b5a 0xa9c3268afd015f 0x226c3fb82bb08aa 0x212c04c87b50746) (w 0x13c461878d110a 0x13e24f80270002 0x43108987006d 0x13c2d0802705ce)) (q (w 0x1cac20d81f0806f 0x179c2e287f713ba 0x226c22a82790bbe 0xe0c0cc82bb15fa) (w 0x230c442878d0b42 0xa9c3fb40998002 0xaec44d84550bce 0x212c04c87b50746))) (q (q (w 0x13c2d080371186 0x41a01bc0270002 0x16ac0d88843054a 0x254548834b0b4e) (w 0x25346c68c0b00be 0xe430486210122 0x41415a84f714d2 0x9c01b81510002)) (q (w 0xde05a8276804f 0x25404b404f8002 0x9da048c04f0002 0x25c60580910682) (w 0x37ec43140918002 0x9c04b80910133 0x67c02640278002 0x26b411384f48123)))) (q (q (q (w 0xbc4026858900b6 0x43bc88710c5a 0x26fc2af852b0442 0x1fb4326864509da) (w 0xe0c448845503fa 0x21041658003117e 0x16416240b58002 0x209c16580b50946)) (q (w 0x181202cc0011082 0x1d2c05ac47d05ca 0xef42be853f0152 0xf7c27681ad0ed6) (w 0x20b4326861b0006 0x2fc15380ae817f 0x1f7457e84550c9a 0x20743ae882d1042))) (q (q (w 0x10ac16140af8006 0x346322857d017f 0x2be02c80af150e 0x16c1598b9f0af9) (w 0xa743b5804d077a 0x191427681ad1126 0xe44a688c90c9a 0x1641c18003015e)) (q (w 0x198432240af8c12 0x2bc40c80d103c6 0x1e6a057c02700b2 0x35e251882d02a6) (w 0x14a06fc81f0fe5 0x1f9c177845503d2 0x37d416580011ade 0xb2c06f821b008e))))) (q (q (q (q (w 0x2bc25185a101ae 0x333c1774053804e 0x206456980850592 0x16cc2dc800100a6) (w 0x14e01380af0946 0x128c2d081911059 0x128c6fa87f2810b 0x128c6fa87e681af)) (q (w 0x32341d783e281bf 0x11540fe85df0d52 0x5bc4dc845101be 0x18241c1821b008e) (w 0x35c25180030b42 0x4b402c808500fa 0xf542e28252808f 0xa9c3ef405985fe))) (q (q (w 0x211c41d84550bce 0x16842518053008e 0x26fa023c027015e 0x191427688910122) (w 0x14e00087ed0ef2 0x214415384d70fd1 0x16842dc85b30946 0x1fb4326819900a6)) (q (w 0x443887790f56 0x2fc2df40538006 0x16b43f440858c8a 0x2bf42c48baf1156) (w 0x36a432682a71006 0x2460cc87e70ede 0x15f40f18c5b176d 0x1914276848d077a)))) (q (q (q (w 0xa6c1338090815f 0x2f2c5598085015e 0x4022864509da 0x3a2048c61b061a) (w 0x1dbc433864d054e 0x20f43f840af8fce 0xa9c2e2868f0fc6 0x390c2f385df04f2)) (q (w 0x128c10d80af08aa 0x4940cc80910b42 0x402280530c36 0x7c444940918706) (w 0xa6c1338dc10b12 0xa2057c94d09da 0x2bf405783df13de 0x363401c81990c9a))) (q (q (w 0x14c048805f129a 0x1141c186090006 0x128c04240298002 0x31e40e2883a8073) (w 0x1143ef861b061a 0xbdc0e240538002 0x2cac2a88b4100b2 0x2bf402988430a5a)) (q (w 0x1f7c42088370f3a 0x11417386090052 0x9c02380390002 0x24a430d816c8053) (w 0x1da449480030e92 0xc9406e892901da 0x1fa2001c0470052 0xa4c32684d7035a))))))))) (q (q (q (q (q (q (q (q (w 0x1f842d0847309da 0x1904321884f0eca 0x93c58e80670a02 0x40018027012e) (w 0xe000800304ea 0x1e6c1ee8be503e1 0x441381090082 0x20b43ee875d103a)) (q (w 0xa0418340279042 0xa7c35b8c61187a 0x15402681a50416 0x692014c99b13d6) (w 0x1bdc35f81c30106 0x10601483d70dfa 0x157c0b98027025a 0x20844df8455055e))) (q (q (w 0x20741418383093e 0x209c3ee84f70eba 0x20a2013c82d0002 0x209c27b80271386) (w 0x20b2013c8310002 0x2f941f640478496 0x115402e8a9d17d6 0x1eac47e8164809b)) (q (w 0x445f804d00a7 0x1542b6805280ab 0x9c3f688bf1122 0x142029c0030002) (w 0x1084060815b00ea 0x302028c38314c2 0x7cc4df81950292 0xe0c53084f70fce)))) (q (q (q (w 0x2f2c0808051050a 0xb2c02984f700fa 0x1ed2028c003004e 0x236c026803d807a) (w 0x14c0d0803c80a7 0x14f201ec0011186 0xa41fc83d70df2 0xf2014c04d0082)) (q (w 0x1443fb889b1bea 0x211a013c003004e 0x212c40c87df050a 0x9c4208761106e) (w 0x170c02540278002 0x16841b482bd1616 0x355c32186410536 0x73c077862d1a22))) (q (q (w 0x9e0018027048a 0x4543d583f30089 0xf600087ed1122 0x1fdc44d83f30f69) (w 0x402280950746 0x40304041807a 0x1fdc0db84e28097 0xf4020804b0242)) (q (w 0x10d404a403d848a 0x212c3ef88471076 0xc000803d1082 0xc446d4403d804e) (w 0x355c2d0829b1616 0x11432086431a22 0x9c01e80ef039e 0x13c013c0030002))))) (q (q (q (q (w 0xecc03d8028807b 0x5a44df855f059e 0x20d425183df09da 0x11543f08765109e) (w 0x37d4000824f10a6 0x206c41a82830fc2 0xc01e8001000e 0x24a425e4029804e)) (q (w 0xa412281510652 0x15d2001c0270006 0x236413189bf032a 0x13dc19389151132) (w 0x20bc46f80011182 0xc1c040278006 0xb2c46f80271072 0xc3fa8849105e))) (q (q (w 0x34342bf802c804f 0x23c179822d043e 0x2c344df81950742 0x13dc46c81f31132) (w 0xc00088c1048a 0x13dc193831b0552 0x212441780011182 0x9c1c080030fea)) (q (w 0x20bc154800311be 0xc3fa88df1092 0xfd400186d6804f 0xc46f87f5004e) (w 0x1fd40da88d8804f 0x218442488810f12 0x230441788df004e 0x2362014c0010006)))) (q (q (q (w 0x446084f71436 0x145c080290492 0x230446f802710c2 0x1db2013c0030002) (w 0x3440fc80a9016a 0x232a014c4a30c36 0x2364014803d9416 0x9c44c83df09da)) (q (w 0x37d43fa40298006 0xc014882f1092 0x1061e881de8053 0x15f2025c61b1769) (w 0x186c0bb8db3092a 0x13b4133803d05ae 0xf644c88d90c8a 0xa6c0a784490c85))) (q (q (w 0x1dc401c803d157e 0xa601380030052 0xf66888de10c85 0x74c00b89050701) (w 0xb2c01e81cf10c2 0x21243fa80270052 0x1eca01ec003105e 0x21b4430800502a2)) (q (w 0x9c00180011182 0x1d2001c03d0052 0x5c065402784da 0xf62e280c28053) (w 0x32341ab835b0305 0x2240858130809b 0x18841a58383009a 0x16ac2578a6909e6)))))) (q (q (q (q (q (w 0x29427e877c809b 0xd3c130886f0caa 0x14e1bc881a80a3 0x9b413d8361066d) (w 0xe8417981490296 0x9ac013885080ab 0x9840a4405983fe 0x2984060805f811e)) (q (w 0x1e8c11b843880eb 0x1dc073804901b6 0x30c2eb875680f7 0x1a2437b872507ae) (w 0x18dc6478c370f0e 0x1a12042c62117ba 0x1d5c1e184590456 0x1b6c37b83d717d2))) (q (q (w 0x27ec04283450dba 0x20b44fe808580ba 0x1d7440e83830506 0x1e6c000882700ba) (w 0x4da044c8190fba 0x234c401833109e6 0xd2c538882d054e 0xc3cd805d0112)) (q (w 0x18843ae881d1032 0x1f744108001104e 0xf0c11a40899062 0xb441698686811f) (w 0xc2416981a28123 0x1ebc1d4868f02f6 0x23c2eb83e900b6 0x1bdc39083d70186)))) (q (q (q (w 0x30dc3c3872f0f26 0x2f743268637191e 0xfe401e40958c42 0x45c0048c030e0e) (w 0x1bdc38983d7011e 0x2541a286dd0db2 0xf0c493403d8c42 0x20943d78306812b)) (q (w 0x300a052c2d10412 0x254052868d076a 0x30dc39783fb0f26 0x2be3108bdd191e) (w 0xc242d1809d0f5d 0x1a1c2fe81110e0e 0x1b6c05280950122 0x2bc1a286dd0dbe))) (q (q (w 0xf6310803d08d2 0x1d7440e8383105a 0x22aa048c001104e 0xf5c04740958276) (w 0xea46018537022e 0x1e1c39783b50dee 0x2ebc2798b0f07f6 0xa9c469809d0662)) (q (w 0x2441a5882d0b56 0x1f743108089025a 0x20743ae88311042 0xa0c00188271032) (w 0x14402a40898002 0xc9c3d5830f0116 0x2104438812f0506 0x39c3a940518fda))))) (q (q (q (q (w 0xb341dd4055859a 0x23e1e280e708fa 0x27405c85a900d9 0x6a402d84590566) (w 0x16e34d86b90d16 0x21c434280c700a9 0x45a02ac0010ef2 0xd7402d80550012)) (q (w 0x132c30d830f011e 0x43bc88711176 0x26096864d0c42 0x824089805500b5) (w 0x4b4326893f10de 0x1b60008779061e 0xd7402d808b00a9 0xc3c096864d00da))) (q (q (w 0x14400480010ef2 0x1fb44488621117e 0x414188411186 0x2604480030706) (w 0x146097838300e9 0xc3c04589fb16a1 0x156165805d05da 0x75c2c980cf073d)) (q (w 0x1dc02a87b500f6 0x22143c6812f0706 0x2402887f71136 0x212a028c0030112) (w 0xe0c004805100ea 0x260448003025e 0x14642083471185 0x57c3b088370461)))) (q (q (q (w 0x2240048051004a 0x37ec40d40098002 0x352028c001012e 0x1560ca81e51362) (w 0x34bc1818723166d 0x8a44cf8c1513f6 0xa5402e81a105de 0x15422980c101aa)) (q (w 0x1f8416586210686 0x1d9443180ab10a6 0x1440148835109e 0xa0c0018009012e) (w 0x91400740098002 0x1460018029825e 0x904028820f0119 0x1d2a02dc0030002))) (q (q (w 0x1b0c029406d81b6 0x209c418805b031a 0x214202dc0090002 0x9b413d81d714c2) (w 0x14400c802480f7 0x2aa004c05b0012 0x2b840ab401988a6 0x8bc3ef4025906e)) (q (w 0x27ec2ed40518fc2 0x17404580b30276 0x114c3cf4089861e 0x213c05588530112) (w 0xf92044c001012e 0xebc43386b1014e 0x2bdc6ed83530762 0x1400b8cdd036a))))))) (q (q (q (q (q (q (w 0x9400080970112 0x93c04b807d00a2 0x16c00481cd0002 0x1642be40098006) (w 0x965e78001012e 0x223c07e839d1319 0x11145e780250af2 0x96000809705ce)) (q (w 0x105438282e318a1 0x16ac46988fb0662 0x1eac3268025054e 0x7643f68115008a) (w 0x1824173800110e2 0x11844fe40258c42 0x1e5c0268927021e 0x1d543f1860902a2))) (q (q (w 0xba2026c7e717ee 0xd5c39a87eb040e 0xf6c085810f010a 0x4ec326860915be) (w 0xf43d240519662 0x38459880510e9a 0x182417382d701e6 0xf60a88bcf0706)) (q (w 0x2ebc4018adf026d 0x22cc6c84051854e 0x1443a687a5012a 0x2cc41fd83b51806) (w 0x18845ee8609131e 0xcc45d788d309e6 0x316c3bd4051854e 0x80c07081510e6a)))) (q (q (q (w 0xf402881e303f6 0x940008045009a 0x47c37d8272807b 0x24a413f404d8fc2) (w 0x946fd81510652 0x960048003007a 0x15c589808117b1 0xfec397870b0d9a)) (q (w 0x130427985c90cfe 0xa9c46988fb0662 0xa2c4238bdd1c46 0x210431082e70706) (w 0x1f7c41b87610002 0xc000802504ea 0x6c07e40258012 0xf603b805f0092))) (q (q (w 0x75c00d80330b25 0x45e7803d04da 0x4d414b4051825e 0x1bf44d88c1513fa) (w 0x226c02e89fb0d1a 0x200c32688850f1a 0x11415388c3175e 0x212c3fb80510002)) (q (w 0xc9418b4051870e 0x94461809900a2 0x9600480030002 0x904022820f0179) (w 0xdb413f40518002 0x144194892900af 0x5440018009004a 0x72c17c40518012))))) (q (q (q (q (w 0x91400082d703e6 0x544095405b8482 0x24012805100b6 0x1402004c0030002) (w 0x223c0e3402586c6 0x78c1ef857d11da 0x93c033881b1262 0x128c012809704ea)) (q (w 0xd8c1c540258002 0x1f6001800900a3 0x19c40d8df50fc1 0x1f404b8275049e) (w 0x40018009004a 0x1f600f838a804b 0x960018009004a 0xb5c32185050029))) (q (q (w 0x164c2828b6e802b 0x16fc1ef80f90066 0x20600084a3179e 0x624089817502fd) (w 0x113c646877506ba 0x6142f3809d0b8a 0x12c32289ef10b6 0x1d9442784d70a0a)) (q (w 0x1934000809700ce 0x1912042c2a705ae 0x204042847304fa 0x19c42987e104ea) (w 0x40288097008a 0x2060018009004a 0x91400f80150c81 0xc00480250102)))) (q (q (q (w 0x1cc2bb81b28013 0x4bc1368049029e 0x1dc40018839004e 0x20bc42487f50596) (w 0xafc0d540158012 0x17c1d0826100e6 0x7d447c40258aea 0x178c193802509da)) (q (w 0xb2c09780151072 0x21243fa80011182 0xc0048771105e 0x940be8372804b) (w 0x21243fa82cb1072 0x237c00a8009105e 0xf441f040158012 0x53c01084850062))) (q (q (w 0xc097826d0dae 0x100416b80010012 0x243b88015081a 0x4682857c804b) (w 0xc608c86d6804f 0x12611e82130615 0x96c25989d11491 0x3141ce85710a92)) (q (w 0x52c12f80738146 0x100c212827b0042 0x4019857d004e 0x9e4c6812f00ba) (w 0xce02e89d11881 0x26ac010814b00e5 0x2a2c12f80630852 0x1a402480270066)))))) (q (q (q (q (q (w 0x26340708aad01e6 0x1b5c46c82a70062 0x1dc400a8003025e 0x1ecc44c805d004a) (w 0x5421680090fea 0x190200ac0090ee2 0x541b180c9157e 0x5600480030ee2)) (q (w 0x9600a800303ed 0xc00a82450021 0x212441787f50552 0x2446f8009004a) (w 0xc00a805a8023 0x8c41c040118022 0x237c4408789105e 0x4443080050f66))) (q (q (w 0x54400480011182 0x4443080050f66 0x2600480011182 0xc004801500f9) (w 0xb741b283128007 0x461a1832c8013 0x208454880cd0119 0x13dc5e5879b0fba)) (q (w 0x2400140158002 0x168c1444025809e 0x101c4ee8a13168e 0x56c13188bf171e) (w 0x9c4428841103fe 0x22443d587ed0272 0x21c43bc88c3104e 0xd9401286090002)))) (q (q (q (w 0x52013c04f0006 0x463108c270022 0xa5400d807701f9 0x2dc411481e303d6) (w 0x267c081831d040e 0x5644d87f700ba 0x9c00888310f6a 0xc30e82dd06ca)) (q (w 0x38ba008c025009e 0xfc02180870e42 0x35bc118872f137a 0x283c20f85a709e6) (w 0x18843048001016e 0x53407f401b8686 0x9e07e8035004b 0xc603c805f0042))) (q (q (w 0x164138885100f6 0x209c0048365025e 0xce4618827056e 0x9c4558827b0061) (w 0x241b2812f0b62 0x1c44081899e8063 0x1884018809b040e 0x20c43cd87dd1042)) (q (w 0xc6000836505ba 0x2ec03a802b0035 0xe1a00dc12f0002 0xcc018801b002a) (w 0x416e83650012 0x5600880030c3a 0x40c14a89d1072d 0x17402a899f0182))))) (q (q (q (q (w 0x8c442987e10656 0x206c06a884f0eca 0x187400a809710c6 0x4400080bb0006) (w 0xb741d380748023 0x83c00740158706 0x3e0978241105a 0x72c1268127051d)) (q (w 0x76c1558359136a 0x1c41be401b8482 0xddc11689971562 0x232015c2dd0012) (w 0x3c000802b086a 0x3e30e88210fba 0x265c42880710049 0xb740048377045a))) (q (q (w 0x5600780150002 0x400a8915005d 0x6c014400f801e 0x3e0018011001e) (w 0x79c01e82c71605 0xae417781e303de 0x187415688c305f6 0x65402e8133182a)) (q (w 0x1fdc000889b1362 0xa200ac7b51062 0x236c3fb889b1b02 0x20c40018011002a) (w 0x1e5a007c00f0f6a 0x40c1194015823e 0x1d340ab401b933e 0xcac00a801b1286)))) (q (q (q (w 0xc03f824f1ade 0x25c029812b0022 0x11a007c001001e 0x10d41aa401189ee) (w 0xc3ee882d04c6 0x6e4108831001e 0x132c5768ce100d9 0x28844a240258246)) (q (w 0x12bc19885c914ae 0x3415384c10b56 0x20b45ee80251052 0x1f7441086210036) (w 0x209c40e875d1062 0xc19180010c3a 0x6e304800f0376 0x8c2012c1870fe5))) (q (q (w 0x9447e878510fa 0x40068343056e 0x236c094800c804b 0x3c001801b004a) (w 0x87c2c0802c8037 0xbcc07b80b1099e 0xc8c30e80010742 0x9600181db0376)) (q (w 0x441388310022 0x2862008c00f0036 0xd0c15b84f712c6 0xa409488da8053) (w 0x6c0008011004a 0xe92008c00f0006 0x6c0ed80110482 0xc00783230376)))))))) (q (q (q (q (q (q (w 0x1b3408d81a68023 0x5c433f83fb0d6a 0x2bdc6478c37013e 0x152c410801b871a) (w 0x65c1278d5f0d86 0x2074418881b0fba 0x404b812d05f6 0x269c4438db4804b)) (q (w 0xa600b87e30f0e 0x5c0148b3102ad 0x39146478c37013e 0x2b45894029802e) (w 0x1ae436481a70106 0x26bc0b88d2f0e5a 0xe4c0f781e70302 0x22143fb82b106fe))) (q (q (w 0x6400b80290f1a 0xbec0128037049e 0x40088097025a 0x15a007c003001e) (w 0xc16a8bcf01b2 0x13cc60a83cc8023 0x4446985ab095e 0x13403f806117ba)) (q (w 0x25c09580d50c42 0xbec00080bb01a6 0x3944304800f0006 0x19e200bc003001e) (w 0x24a41d0839901d6 0xc7c10b81db170a 0xef424c80608033 0x146098145142e)))) (q (q (q (w 0x4ac04b827709ee 0x3c00b80190002 0xa4415040258006 0x130411485c3040e) (w 0x1e7c008805d0526 0x54030807f0c3a 0x6a008c0030002 0x1460982b10f42)) (q (w 0x94030807f0022 0x6404b812b002a 0x3c00182fb0002 0xc0078e51002e) (w 0x2774054894a801f 0x1fb445f875310a2 0x4fc4ea40119122 0x94400940178e96))) (q (q (w 0x4600880170152 0x4e30e82e115e9 0x4c00882df0039 0xf7c276829b04ce) (w 0x14430e806f0002 0x1fb46c088be8023 0x2c0a00bc8271122 0x24302803b08ce)) (q (w 0x1bc00b861d05ba 0xc00880010c3a 0x162414c4011801e 0x27742768169077e) (w 0x128c0a38645002a 0x404b8765109e 0x5c0cd87e0802f 0x1bc000807f049e))))) (q (q (q (q (w 0x206c001861d001e 0x4007806b0022 0x379c1b282f88023 0x5e30e800105ba) (w 0x1222008c0030022 0x25c32284ed0016 0xc00784a30002 0x19c03e400b8022)) (q (w 0x25c40d8007011a 0x12d458e82a08033 0x16842c3864107b2 0x31842f386050b86) (w 0x1154112820705ba 0x1f8442981eb0526 0x93c005861d000e 0xc00780010022))) (q (q (w 0xb740258e56800f 0x19141038473030a 0x1f8419e8293044a 0x93c04b861d00ce) (w 0x7c321401b8002 0x64003827d0036 0x440018001001e 0x2dfc0e240078016)) (q (w 0x402280390526 0x8a41ec8a448017 0x1914149804b030a 0x2c13e81470076) (w 0x5403f805d008a 0xb5430e8e5100de 0x3c003800101a6 0x7d405040078006)))) (q (q (q (w 0x237c00088c109ee 0x9a005c007105e 0x9ec03c80210292 0x2413885e31516) (w 0x4001800b025e 0x340018365000e 0x55c46c40098006 0x1e2400488611702)) (q (w 0x1fd400088c11102 0x8c400388df105e 0x2304440878911be 0x26003882f0002) (w 0xc009839f04a1 0x378400088c109da 0x2e004800707be 0x1ecc41787f50046))) (q (q (w 0x360018017000e 0x28c020846500c9 0x37841338c850b0a 0x48c0a5815d02c6) (w 0x88c17c83350076 0x187400082dd03a2 0x20bc16081d30ee2 0x2c00180070012)) (q (w 0x24c545400b801a 0x7040e8830504b2 0x2c0068771003e 0xc003861d0012) (w 0x2406980028013 0x1ecc190841c8017 0x23040058861000a 0xc0048001000e)))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h58 h64 h74 h84 h93 h94 h100 h116 h120 h122 h124 h125 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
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
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2373421 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4003,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u114 Z909 114),(R u101 Z1891 101),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z304 7),(R Z4097 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1149 7),Z2112,Z3319⟩,⟨(R u74 Z491 74),Z1355,(R Z2354 u14 14),Z3663⟩,⟨(R u71 Z736 71),Z1604,(R u116 (R u115 Z2627 115) 116),Z3925⟩⟩,⟨⟨⟨Z35,(R Z4022 u100 100),Z35,Z35⟩,Z982,(R u37 Z1914 37),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z332 71),Z4115,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1191,Z2181,Z3384⟩,⟨Z526,Z1423,Z2375,Z3752⟩,⟨Z777,(R Z1653 u94 94),Z2753,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4041,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u93 Z1067 93),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z368 71),(R Z4137 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1230 u84 84) u120 120),Z2220,Z3488⟩,⟨(R u74 Z586 74),Z1515,Z2411,Z3824⟩,⟨Z799,Z1725,(R Z2803 u120 120),(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z163,(R Z4076 u124 124),Z163,Z163⟩,Z1108,Z2035,(R Z3258 u125 125)⟩,⟨⟨(R u74 Z472 74),(R Z4166 u124 124),(R u74 Z472 74),(R u74 Z472 74)⟩,(R u121 Z1277 121),(R u101 Z2307 101),Z3603⟩,⟨(R u74 Z685 74),(R Z1577 u29 29),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3905⟩,⟨(R Z859 u113 113),Z1831,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4007,(R u1 Z15 1),(R u1 Z15 1)⟩,Z919,(R u101 Z1898 101),(R u57 Z3000 57)⟩,⟨⟨(R u7 Z314 7),Z4101,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3324⟩,⟨Z497,(R (R Z1364 u28 28) u155 155),Z2361,Z3670⟩,⟨(R u71 Z745 71),Z1614,Z2700,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4026,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z336 7),Z4119,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1196,(R (R Z2191 u44 44) u171 171),Z3390⟩,⟨Z540,(R (R Z1445 u84 84) u124 124),Z2383,Z3757⟩,⟨(R Z781 u14 14),Z1657,Z2767,Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4047 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1089,(R u101 (R u71 Z2000 71) 101),Z3211⟩,⟨⟨(R u1 Z401 1),(R Z4143 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1235,Z2253,Z3500⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R (R Z1524 u14 14) u29 29),Z2418,Z3868⟩,⟨Z803,(R Z1737 u50 50),Z2815,(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4080 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R Z1123 u94 94),(R u57 Z2067 57),(R Z3263 u125 125)⟩,⟨(R u74 Z478 74),Z1293,(R u101 Z2320 101),Z3610⟩,⟨(R Z702 u94 94),(R u93 Z1582 93),Z2468,Z3912⟩,⟨Z869,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2919 57),(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4013 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,Z1905,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z319 71),(R Z4105 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1175 71),(R u74 Z2147 74),Z3351⟩,⟨Z509,Z1374,Z2367,Z3696⟩,⟨(R u71 Z751 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2712 37),Z3937⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4032,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R (R Z1049 u5 5) u29 29),(R u101 Z1939 101),Z3168⟩,⟨⟨(R u7 Z341 7),(R Z4127 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1200,Z2198,Z3441⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R u93 Z1494 93) u94 94),Z2392,Z3774⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),(R Z2778 u50 50),(R Z3956 u120 120)⟩⟩,⟨⟨⟨Z155,Z4066,Z155,Z155⟩,(R Z1098 u150 150),Z2025,Z3231⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4149 u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u57 Z1250 57),(R (R Z2273 u100 100) u124 124),Z3521⟩,⟨(R u93 Z637 93),Z1558,Z2432,(R Z3897 u14 14)⟩,⟨(R u1 Z821 1),(R Z1760 u100 100),(R u115 Z2843 115),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z285,Z4085,Z285,Z285⟩,(R Z1128 u94 94),(R u57 Z2080 57),Z3306⟩,⟨(R u74 Z482 74),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2332,Z3635⟩,⟨(R u7 Z713 7),Z1586,Z2484,(R Z3916 u100 100)⟩,⟨Z881,(R u37 Z1876 37),(R u57 Z2923 57),(R Z3992 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z964 u84 84),(R u37 Z1909 37),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z4111 u100 100) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1184,(R u74 Z2158 74),Z3373⟩,⟨Z518,Z1391,Z2371,Z3745⟩,⟨Z765,Z1639,(R u101 Z2729 101),Z3941⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1056,Z1958,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z360 u136 136),Z4131,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1205,Z2211,Z3471⟩,⟨(R u74 Z573 74),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2404,Z3818⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),(R u114 Z2796 114),(R (R Z3960 u14 14) u84 84)⟩⟩,⟨⟨⟨Z159,Z4070,Z159,Z159⟩,(R Z1102 u150 150),Z2030,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨(R u65 Z431 65),(R (R Z4162 u120 120) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1270 121),(R u37 Z2278 37),Z3598⟩,⟨(R u74 Z679 74),Z1563,Z2439,Z3901⟩,⟨(R u65 Z840 65),(R Z1813 u100 100),Z2863,(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z293,Z4089,Z293,Z293⟩,(R u7 Z1139 7),(R u121 Z2100 121),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u74 Z486 74),(R (R Z1336 u94 94) u122 122),Z2343,Z3647⟩,⟨(R u7 Z722 7),(R u93 Z1591 93),(R u116 (R u114 Z2579 114) 116),Z3921⟩,⟨(R u114 Z897 114),(R u37 Z1885 37),(R u57 Z2927 57),(R Z3998 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4004,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u114 Z910 114),(R u101 Z1892 101),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z305 7),(R Z4098 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1158 71),Z2117,Z3321⟩,⟨Z493,Z1358,Z2356,Z3665⟩,⟨(R u71 Z739 71),Z1606,(R u116 (R u115 Z2630 115) 116),Z3926⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4023,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1915 37),(R u57 Z3110 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4116,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1193,Z2183,Z3385⟩,⟨Z529,Z1426,Z2376,Z3753⟩,⟨Z778,(R Z1654 u94 94),Z2755,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4138,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1231 u84 84) u120 120),Z2221,Z3489⟩,⟨(R u74 Z588 74),Z1518,Z2412,Z3825⟩,⟨Z800,Z1727,Z2806,(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z164,Z4077,Z164,Z164⟩,Z1109,Z2052,(R Z3259 u125 125)⟩,⟨⟨(R u74 Z473 74),Z4167,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u121 (R u93 Z1279 93) 121),(R u101 Z2311 101),Z3604⟩,⟨Z687,(R Z1579 u29 29),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3906⟩,⟨Z864,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2883 u64 64) u184 184),(R Z3985 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z922,(R u101 Z1899 101),(R u57 Z3002 57)⟩,⟨⟨(R u7 Z315 7),Z4102,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1169 71),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3325⟩,⟨Z499,(R (R Z1365 u28 28) u155 155),Z2362,Z3689⟩,⟨(R u71 Z746 71),Z1620,(R u37 Z2703 37),(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R Z3129 u29 29)⟩,⟨⟨(R u7 Z338 7),(R Z4124 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1197,(R (R Z2193 u44 44) u171 171),Z3424⟩,⟨Z541,(R (R Z1446 u84 84) u124 124),Z2385,Z3767⟩,⟨(R Z782 u14 14),(R Z1658 u94 94),Z2768,Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4048,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1091,Z2011,Z3226⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R Z4144 u124 124),(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u57 Z1239 57),Z2256,Z3501⟩,⟨(R u93 Z628 93),(R (R Z1525 u14 14) u29 29),Z2420,Z3870⟩,⟨Z804,(R u114 Z1755 114),Z2821,(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4082,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1124 u94 94),(R u57 Z2070 57),Z3293⟩,⟨(R u74 Z479 74),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2325 u125 125),Z3613⟩,⟨Z705,(R u93 Z1583 93),Z2469,Z3913⟩,⟨Z875,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2920 57),(R Z3989 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u115 Z956 115),(R u37 Z1906 37),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z320 71),(R Z4106 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1177,Z2148,Z3353⟩,⟨Z512,Z1388,Z2368,Z3706⟩,⟨Z754,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 Z2714 37),Z3938⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4033,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1050,(R u101 Z1940 101),Z3178⟩,⟨⟨(R u7 Z342 7),Z4128,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1201,Z2201,Z3446⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R u93 Z1495 93) u94 94) u125 125),Z2394,Z3810⟩,⟨Z790,(R u37 (R u1 Z1677 1) 37),(R u114 Z2784 114),(R Z3957 u124 124)⟩⟩,⟨⟨⟨Z156,(R Z4067 u100 100),Z156,Z156⟩,(R Z1099 u150 150),Z2026,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4150 u124 124),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u57 Z1251 57),(R (R Z2274 u100 100) u124 124),Z3524⟩,⟨(R u93 Z641 93),Z1559,Z2433,(R Z3898 u14 14)⟩,⟨(R u1 Z823 1),Z1765,(R u115 Z2850 115),(R (R Z3976 u14 14) u120 120)⟩⟩,⟨⟨⟨Z287,Z4086,Z287,Z287⟩,Z1129,Z2086,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u74 Z483 74),(R u74 Z1317 74),Z2335,Z3641⟩,⟨(R u7 Z714 7),Z1588,Z2485,Z3918⟩,⟨(R Z887 u50 50),(R u37 Z1879 37),(R u57 Z2924 57),(R (R Z3995 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4019,(R u65 Z32 65),(R u65 Z32 65)⟩,Z971,(R u37 Z1910 37),(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨(R u71 Z328 71),(R Z4112 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1186,(R u74 Z2161 74),Z3375⟩,⟨Z519,Z1392,Z2372,Z3746⟩,⟨Z768,Z1641,(R u101 Z2736 101),Z3942⟩⟩,⟨⟨⟨Z88,(R Z4038 u100 100),Z88,Z88⟩,(R u93 Z1058 93),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z362 71),Z4132,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1206,Z2217,Z3472⟩,⟨(R u74 Z575 74),(R (R u93 Z1499 93) u125 125),Z2406,Z3820⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),(R u114 Z2797 114),(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z160,Z4071,Z160,Z160⟩,Z1103,Z2031,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨(R u74 Z467 74),(R Z4163 u120 120),(R u74 Z467 74),(R u74 Z467 74)⟩,(R u121 Z1271 121),(R u37 Z2281 37),Z3599⟩,⟨Z680,Z1571,Z2444,Z3902⟩,⟨(R u65 Z843 65),Z1819,Z2869,(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4090,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1143 7),(R u121 Z2102 121),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u74 Z487 74),Z1341,Z2346,Z3649⟩,⟨(R u7 Z723 7),(R u93 Z1592 93),(R u116 (R u114 Z2580 114) 116),Z3922⟩,⟨(R u114 Z899 114),(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4005 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z911 u84 84),(R u101 Z1895 101),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z306 7),Z4099,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1163 71),Z2122,Z3322⟩,⟨Z494,(R (R Z1362 u28 28) u155 155),Z2358,Z3666⟩,⟨(R u71 Z740 71),Z1608,(R u115 Z2639 115),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u57 Z3111 57)⟩,⟨⟨Z334,Z4117,Z334,Z334⟩,Z1194,Z2185,Z3386⟩,⟨Z535,Z1432,Z2377,Z3754⟩,⟨(R Z779 u14 14),(R Z1655 u94 94),Z2757,(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4043,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z386,Z4139,Z386,Z386⟩,(R (R Z1233 u84 84) u120 120),Z2222,Z3495⟩,⟨Z597,(R (R Z1521 u14 14) u29 29),Z2414,Z3854⟩,⟨Z801,Z1730,Z2808,(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z178,Z4078,Z178,Z178⟩,Z1112,(R (R Z2058 u100 100) u120 120),(R Z3260 u125 125)⟩,⟨(R u74 Z476 74),(R u121 (R u93 Z1280 93) 121),(R u101 Z2313 101),Z3608⟩,⟨(R u74 Z691 74),(R u93 Z1580 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3909⟩,⟨Z865,(R (R Z1841 u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4009,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z940 u51 51),(R u101 Z1901 101),(R u57 Z3003 57)⟩,⟨⟨(R u7 Z316 7),(R Z4103 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1171 71),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3327⟩,⟨Z500,(R (R Z1366 u28 28) u155 155),Z2365,Z3690⟩,⟨(R u71 Z748 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u37 Z2706 37),Z3935⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4030 u120 120),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1023,(R u101 Z1937 101),Z3158⟩,⟨⟨(R u7 Z339 7),(R Z4125 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1198,(R (R Z2194 u44 44) u171 171),Z3425⟩,⟨Z546,(R u93 Z1487 93),Z2388,Z3769⟩,⟨Z785,Z1659,Z2769,Z3952⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,Z1094,Z2022,Z3229⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4145,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u57 Z1244 57),Z2262,Z3505⟩,⟨(R u93 Z631 93),(R Z1526 u14 14),Z2427,Z3895⟩,⟨Z811,(R u114 Z1757 114),(R Z2829 u51 51),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4083,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R Z1126 u94 94),(R u57 Z2074 57),Z3294⟩,⟨(R u74 Z480 74),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2329,Z3632⟩,⟨(R u7 Z707 7),Z1584,Z2482,Z3914⟩,⟨Z876,(R u37 Z1873 37),(R u57 Z2921 57),(R Z3990 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u115 Z958 115),(R u37 Z1907 37),(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨(R u71 Z321 71),(R Z4107 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1182,(R u74 Z2152 74),Z3359⟩,⟨Z514,Z1389,Z2369,Z3742⟩,⟨Z758,Z1637,(R u37 Z2716 37),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4035,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u93 Z1051 93),(R u101 Z1941 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z343 7),Z4129,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1202,Z2207,Z3469⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R u93 Z1496 93) u94 94) u125 125),Z2398,Z3811⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),(R u114 Z2786 114),Z3958⟩⟩,⟨⟨⟨Z157,Z4068,Z157,Z157⟩,(R Z1100 u150 150),Z2028,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R u65 Z424 65),Z4151,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1265 121),(R (R Z2275 u100 100) u124 124),Z3545⟩,⟨(R u93 Z644 93),Z1560,Z2434,(R Z3899 u84 84)⟩,⟨(R u1 Z827 1),(R Z1788 u51 51),(R Z2856 u120 120),(R (R Z3977 u14 14) u124 124)⟩⟩,⟨⟨⟨Z288,Z4087,Z288,Z288⟩,(R u7 Z1135 7),(R u121 Z2093 121),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u74 Z484 74),(R u74 Z1322 74),Z2340,Z3644⟩,⟨(R u7 Z716 7),Z1589,Z2487,Z3919⟩,⟨(R Z889 u50 50),(R u37 Z1880 37),(R u57 Z2925 57),(R (R Z3996 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4020,(R u65 Z33 65),(R u65 Z33 65)⟩,Z973,(R u37 Z1911 37),(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨(R u71 Z330 71),(R Z4113 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1187,(R Z2164 u122 122),Z3380⟩,⟨Z523,Z1393,Z2373,Z3749⟩,⟨Z775,Z1650,(R u101 Z2742 101),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4039,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u93 Z1060 93),(R u37 (R u7 Z1971 7) 37),Z3198⟩,⟨⟨(R u71 Z364 71),Z4133,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1210,Z2218,Z3473⟩,⟨(R u74 Z576 74),Z1511,Z2408,Z3821⟩,⟨Z797,Z1712,(R u114 Z2798 114),(R Z3962 u14 14)⟩⟩,⟨⟨⟨Z161,Z4072,Z161,Z161⟩,Z1105,Z2033,Z3244⟩,⟨⟨(R u74 Z469 74),(R Z4164 u120 120),(R u74 Z469 74),(R u74 Z469 74)⟩,(R u121 (R u93 Z1274 93) 121),(R Z2299 u173 173),Z3601⟩,⟨Z682,Z1572,Z2450,Z3903⟩,⟨(R u65 Z845 65),Z1822,Z2875,(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4095 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1146 7),(R u121 Z2106 121),Z3317⟩,⟨(R u74 Z488 74),Z1352,(R Z2351 u14 14),Z3651⟩,⟨(R u7 Z725 7),(R u93 Z1594 93),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3923⟩,⟨Z907,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4006,(R u1 Z10 1),(R u1 Z10 1)⟩,Z917,(R u101 Z1896 101),Z2999⟩,⟨⟨(R u7 Z311 7),Z4100,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1165 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3323⟩,⟨Z496,(R (R Z1363 u28 28) u155 155),Z2359,Z3668⟩,⟨(R u71 Z742 71),Z1609,(R u115 (R Z2646 u113 113) 115),(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1933 101),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z335 7),Z4118,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1195,Z2188,Z3388⟩,⟨Z538,(R (R Z1444 u84 84) u124 124),Z2382,Z3756⟩,⟨(R Z780 u14 14),(R Z1656 u94 94),Z2762,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4046 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1087,(R u101 (R u71 Z1999 71) 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z387,Z4140,Z387,Z387⟩,(R (R Z1234 u84 84) u120 120),Z2250,Z3498⟩,⟨Z599,(R (R Z1523 u14 14) u29 29),Z2415,Z3866⟩,⟨Z802,(R Z1735 u50 50),Z2810,(R (R Z3968 u14 14) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4079 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1121,Z2064,(R Z3261 u125 125)⟩,⟨(R u74 Z477 74),Z1288,(R u101 Z2317 101),Z3609⟩,⟨(R u74 Z696 74),(R u93 Z1581 93),Z2467,Z3910⟩,⟨Z866,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R Z3987 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z943 u51 51),(R u101 (R Z1904 u69 69) 101),(R u57 Z3011 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4104 u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),Z2144,Z3328⟩,⟨Z503,Z1372,Z2366,Z3691⟩,⟨(R u71 Z749 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u37 Z2710 37),Z3936⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4031 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1044 u5 5) u29 29),(R u101 Z1938 101),Z3167⟩,⟨⟨(R u7 Z340 7),(R Z4126 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1199,(R (R Z2195 u44 44) u171 171),Z3427⟩,⟨Z551,(R u93 Z1490 93),Z2389,Z3773⟩,⟨Z787,(R u37 (R u1 Z1666 1) 37),Z2773,Z3953⟩⟩,⟨⟨⟨Z153,Z4065,Z153,Z153⟩,(R Z1097 u150 150),Z2023,Z3230⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4146,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u57 Z1245 57),(R (R Z2270 u100 100) u124 124),Z3506⟩,⟨(R u93 Z635 93),Z1553,Z2430,Z3896⟩,⟨(R u1 Z814 1),(R u114 Z1758 114),(R Z2832 u51 51),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z284,Z4084,Z284,Z284⟩,(R Z1127 u94 94),(R u57 Z2076 57),Z3300⟩,⟨(R u74 Z481 74),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2330,Z3633⟩,⟨(R u7 Z710 7),Z1585,Z2483,(R Z3915 u100 100)⟩,⟨Z878,(R u37 Z1874 37),(R u57 Z2922 57),(R Z3991 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u115 Z961 115),(R u37 Z1908 37),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4110 u100 100) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1183,(R u74 Z2156 74),Z3372⟩,⟨Z515,Z1390,Z2370,Z3743⟩,⟨Z764,Z1638,(R Z2722 u181 181),(R Z3940 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4036,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u93 Z1054 93),Z1957,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z344 7),Z4130,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1203,Z2209,Z3470⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2401,Z3813⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),Z2788,Z3959⟩⟩,⟨⟨⟨Z158,Z4069,Z158,Z158⟩,(R Z1101 u150 150),Z2029,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R u65 Z427 65),Z4152,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 (R u93 Z1268 93) 121),Z2276,Z3550⟩,⟨(R Z647 u69 69),Z1562,Z2435,(R Z3900 u84 84)⟩,⟨(R Z833 u145 145),(R Z1791 u51 51),Z2862,(R Z3978 u14 14)⟩⟩,⟨⟨⟨Z290,Z4088,Z290,Z290⟩,(R u7 Z1137 7),(R u121 Z2096 121),(R Z3313 u124 124)⟩,⟨(R u74 Z485 74),(R u74 Z1328 74),Z2341,Z3645⟩,⟨(R u7 Z720 7),(R u93 Z1590 93),(R (R Z2511 u50 50) u51 51),Z3920⟩,⟨Z895,(R u37 Z1882 37),(R u57 Z2926 57),(R Z3997 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z976,(R u37 Z1913 37),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z331 71),Z4114,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1189,Z2170,Z3382⟩,⟨Z525,Z1421,Z2374,Z3750⟩,⟨Z776,Z1652,(R (R Z2748 u113 113) u125 125),Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4040,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u93 Z1064 93),(R u37 (R u7 Z1973 7) 37),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z366 71),(R Z4136 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1222,Z2219,Z3475⟩,⟨(R u74 Z584 74),Z1513,Z2409,Z3823⟩,⟨Z798,Z1723,Z2799,(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z162,(R Z4075 u120 120),Z162,Z162⟩,Z1106,Z2034,Z3246⟩,⟨⟨(R u74 Z470 74),(R Z4165 u124 124),(R u74 Z470 74),(R u74 Z470 74)⟩,(R u121 Z1276 121),(R u101 Z2304 101),Z3602⟩,⟨(R u74 Z683 74),(R Z1574 u29 29),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3904⟩,⟨(R u65 Z849 65),Z1825,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4096 u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1148 7),(R u121 Z2109 121),Z3318⟩,⟨(R u74 Z490 74),Z1353,(R Z2353 u14 14),Z3661⟩,⟨(R Z728 u143 143),(R u93 Z1595 93),(R u116 (R u115 Z2626 115) 116),Z3924⟩,⟨(R u114 Z908 114),(R u101 Z1890 101),(R u121 Z2937 121),Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
