import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2434379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981391) (lf 57349) (lf 57349)) (lf 7449468967) (lf 6376104027) (lf 17114833147)) (node (lf 9961593105864873607174) (lf 102816351084699) (lf 53332622934096) (lf 3211559)) (node (lf 121506840682637) (lf 117111747289221) (lf 136905372803241) (lf 12482723847)) (node (lf 10846892702916925472774) (lf 663631) (lf 69826572574823) (lf 109962706092076))) (node (node (node (lf 9463472261) (lf 136354475212896) (lf 9463472261) (lf 9463472261)) (lf 62125695672361) (lf 53332555817045) (lf 16980484317)) (node (lf 14026940557) (lf 1423205655862673436) (lf 15369789603) (lf 3350935)) (node (lf 53328528744465) (lf 43985364631560) (lf 16846282987) (lf 12482723864)) (node (lf 216195324652584968) (lf 101553901283135817486237712) (lf 9372022478413690945710) (lf 116560715481146))) (node (node (node (lf 22541666164741) (lf 139654620758136) (lf 22541666164741) (lf 22541666164741)) (lf 132503030833297) (lf 121510733455517) (lf 2089185)) (node (lf 46731190542357) (lf 1564849) (lf 1062977070778040516) (lf 3244369)) (node (lf 15235080355) (lf 745551) (lf 62129722466349) (lf 102265050841116)) (node (lf 10994736874783114616866) (lf 14698586323) (lf 1007715) (lf 15033983072))) (node (node (lf 1155085) (lf 417813) (lf 9298154428528259072156) (lf 3350935)) (node (lf 1269787) (lf 55530505183301) (lf 1071984270166769830) (lf 3342691)) (node (lf 95119098552483) (lf 6241787981) (lf 139104396091597) (lf 11274838056)) (node (lf 97318390292645) (lf 990909030104334484) (lf 8523800679) (lf 125357748158536)))) (node (node (node (node (lf 548883) (lf 17046683727) (lf 548883) (lf 548883)) (lf 12819243183) (lf 4501428942933745877018) (lf 17114816747)) (node (lf 13825851536) (lf 1126004372998078618) (lf 15101321437) (lf 3195179)) (node (lf 990879889489084556) (lf 8412634141899923931268) (lf 8855486620552901755048) (lf 1695751)) (node (lf 11745435815) (lf 1712335) (lf 69826438324271) (lf 123156845821996))) (node (node (node (lf 10000375941) (lf 131956697071716) (lf 10000375941) (lf 10000375941)) (lf 11216124826914795126800) (lf 68725987057749) (lf 572024230805094494)) (node (lf 11879587985) (lf 1432179320012783646) (lf 8634112179769926238370) (lf 3293509)) (node (lf 15100813469) (lf 128107668906181) (lf 9224444023324234498218) (lf 647192)) (node (lf 97318121824421) (lf 132506252353737) (lf 62129722499121) (lf 131953878499386))) (node (node (lf 40134926016521) (lf 16174686353) (lf 123709890928797) (lf 2040049)) (node (lf 5704491029) (lf 1515681) (lf 1062975421309026468) (lf 3178845)) (node (lf 2751766563) (lf 1695949) (lf 110016382146554406048989228) (lf 10469629980)) (node (lf 129204227498147) (lf 51132995510293) (lf 811059) (lf 15436636262))) (node (node (lf 95118293082253) (lf 1466535) (lf 53332690034719) (lf 3162383)) (node (lf 14631256219) (lf 55531042086981) (lf 128108608659657) (lf 3309933)) (node (lf 125905692598437) (lf 5167947789) (lf 139104127590573) (lf 13892911144)) (node (lf 130303739125901) (lf 1827015) (lf 16711884985) (lf 138551887888456)))) (node (node (node (node (lf 1597603) (lf 126458065109076) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 14832853147) (lf 16846119099)) (node (lf 5435957257) (lf 483373) (lf 6913040483) (lf 3244337)) (node (lf 6375612447) (lf 12027736546106338197510) (lf 7449976939) (lf 15435874311)) (node (lf 15503581351) (lf 1712209) (lf 132507192090855) (lf 136350985551916))) (node (node (node (lf 13221666949) (lf 131956831289446) (lf 13221666949) (lf 13221666949)) (lf 11879702697) (lf 68725987057693) (lf 572022031244836926)) (node (lf 1812111379) (lf 1564847) (lf 59380406698052) (lf 3342663)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 62129722712109) (lf 15301640216)) (node (lf 6789194545579406164104) (lf 8855378520966094717072) (lf 62129655382064) (lf 13422362691))) (node (node (lf 92918464454789) (lf 417827) (lf 139103053717709) (lf 3162371)) (node (lf 14228357269) (lf 581699) (lf 531485236082262054) (lf 3162463)) (node (lf 24741763391493) (lf 1794255) (lf 139104396091627) (lf 125354795368476)) (node (lf 1053944579064422562) (lf 414377900465750036) (lf 2056403) (lf 16912449603))) (node (node (lf 112711552966797) (lf 2039993) (lf 15101321435) (lf 3293455)) (node (lf 6241394717) (lf 97926681115943859833552900) (lf 136904835915977) (lf 3342703)) (node (lf 1026915284316102818) (lf 14832738501) (lf 9298240007368016167084) (lf 126455112319016)) (node (lf 1062944631225090188) (lf 16711885013) (lf 8389615723) (lf 15033172047)))) (node (node (node (node (lf 2483101701) (lf 139652204838996) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 14698569883) (lf 68727664902236)) (node (lf 2951695242168969035784) (lf 368669) (lf 6913024035) (lf 3326269)) (node (lf 53328528793625) (lf 40136939708425) (lf 15906726115) (lf 17046683655)) (node (lf 22542605918217) (lf 53331750363153) (lf 9372026984762366017742) (lf 13087752250))) (node (node (node (lf 319495) (lf 136355548954736) (lf 319495) (lf 319495)) (lf 97318390276241) (lf 105181121517887267174711324) (lf 1148555359906676926)) (node (lf 46730922074131) (lf 17114325179) (lf 128108474425541) (lf 3260747)) (node (lf 11476967587) (lf 647245) (lf 62129722662989) (lf 16912449560)) (node (lf 8560118009301034107016) (lf 5704933395) (lf 1007735) (lf 1695939))) (node (node (lf 92368641532036) (lf 1532083) (lf 9298167940976811344076) (lf 3252619)) (node (lf 2147688468) (lf 1630403) (lf 131407143526599) (lf 3318163)) (node (lf 55528088969221) (lf 1925339) (lf 139104127639725) (lf 138548935098396)) (node (lf 59926672416805) (lf 121510599237829) (lf 1728691) (lf 13422420040))) (node (node (lf 385041) (lf 4228341803) (lf 53332690051153) (lf 3244321)) (node (lf 86322065875085) (lf 125908377215173) (lf 132506789388457) (lf 196615)) (node (lf 1368103) (lf 14832738445) (lf 1957999) (lf 139649252048936)) (node (lf 4228259887) (lf 123709622493385) (lf 8523833435) (lf 15435874383))))) (node (node (node (node (node (lf 286725) (lf 16644694136) (lf 286725) (lf 286725)) (lf 7449600047) (lf 6241869907) (lf 16980599019)) (node (lf 1433745) (lf 138001260044443) (lf 53332622934048) (lf 3227943)) (node (lf 121506572181645) (lf 125907840311429) (lf 132506789159081) (lf 548871)) (node (lf 10847144907794593103878) (lf 647239) (lf 62129856897071) (lf 11543371820))) (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 62125695672337) (lf 68725987057755) (lf 139105000063196)) (node (lf 10805715081) (lf 1564735) (lf 15772475619) (lf 3178821)) (node (lf 10625473221738958618640) (lf 43985364615176) (lf 16040943787) (lf 548888)) (node (lf 22542538801160) (lf 123709085556937) (lf 1974385) (lf 123157785346106))) (node (node (node (lf 40133852209157) (lf 139654889193596) (lf 40133852209157) (lf 40133852209157)) (lf 11879653521) (lf 139103053766813) (lf 2072825)) (node (lf 1677893637) (lf 1564833) (lf 1062977070778040484) (lf 3342673)) (node (lf 15235113123) (lf 745539) (lf 68726792429645) (lf 10469531676)) (node (lf 96218878664867) (lf 1794259) (lf 1007699) (lf 15301640259))) (node (node (lf 9887797112474236461060) (lf 303125) (lf 9298167940976408625308) (lf 3211529)) (node (lf 10404224882845128286226) (lf 55531042054213) (lf 1071983720075411622) (lf 3178861)) (node (lf 125905424130211) (lf 7315529805) (lf 139104396091565) (lf 13087604776)) (node (lf 130304007577771) (lf 990910679573102740) (lf 2039929) (lf 126457259802696)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047347326) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452199) (lf 14967087323) (lf 17114816731)) (node (lf 1187857) (lf 1126004372998013082) (lf 15101272225) (lf 3309867)) (node (lf 990878240020267148) (lf 8412670172895966150788) (lf 9150666052579047833768) (lf 14227767303)) (node (lf 15503532199) (lf 1695943) (lf 69826438291503) (lf 125355869110316))) (node (node (node (lf 11074117765) (lf 136354743648356) (lf 11074117765) (lf 11074117765)) (lf 97318524526761) (lf 53332555767837) (lf 572024230805094462)) (node (lf 14027071633) (lf 1564859) (lf 1876069) (lf 3342661)) (node (lf 15100813457) (lf 128106595131529) (lf 1941613) (lf 1695768)) (node (lf 128104447402149) (lf 123709085524113) (lf 62129789829200) (lf 136351925076026))) (node (node (lf 40134926082057) (lf 8855234388183685070992) (lf 139103322218701) (lf 2040033)) (node (lf 5704425477) (lf 1450145) (lf 1062977070777794724) (lf 3195229)) (node (lf 55528088969251) (lf 1679555) (lf 110016824881924623630434348) (lf 13892812828)) (node (lf 129205167038635) (lf 50583239802948) (lf 679987) (lf 16107044931))) (node (node (lf 95118293049477) (lf 1564839) (lf 69825498701855) (lf 3211535)) (node (lf 1286173) (lf 55531042021381) (lf 128108608659625) (lf 3211631)) (node (lf 125905424130181) (lf 7315628109) (lf 130307497500845) (lf 116559507521576)) (node (lf 792728653582860428) (lf 122060287918278) (lf 136904768684216) (lf 139651399532616)))) (node (node (node (node (lf 13020446852) (lf 131955623329876) (lf 13020446852) (lf 13020446852)) (lf 16040452263) (lf 14967070931) (lf 9372081034554964132026)) (node (lf 3288604689) (lf 483357) (lf 7181475939) (lf 3309873)) (node (lf 6375858207) (lf 15503794375) (lf 7315742819) (lf 16107044871)) (node (lf 1035923583082487970) (lf 62128917192781) (lf 140203907735783) (lf 138550008840236))) (node (node (node (lf 13221798021) (lf 136354877866086) (lf 13221798021) (lf 13221798021)) (lf 132503030849705) (lf 68725718556749) (lf 17114718431)) (node (lf 369322658980069395) (lf 2089151) (lf 59380406698020) (lf 3162443)) (node (lf 2886000675) (lf 8560226109437932765320) (lf 68726792478821) (lf 15435874328)) (node (lf 8560118009301034123428) (lf 8855446076609906933904) (lf 16175194289) (lf 13423370312))) (node (node (lf 110510650499205) (lf 417811) (lf 121510330736797) (lf 3187075)) (node (lf 14228299908) (lf 680003) (lf 531481387455791142) (lf 3211615)) (node (lf 55528357437477) (lf 1925327) (lf 132507057873069) (lf 126454307012636)) (node (lf 1417261) (lf 50583239688212) (lf 2056371) (lf 16913031292))) (node (node (lf 918820095555379332) (lf 16711622825) (lf 17114587355) (lf 3326223)) (node (lf 88521223397525) (lf 117111747322053) (lf 136904835915945) (lf 3252619)) (node (lf 1026913085091496068) (lf 15906480325) (lf 8855504637150434525356) (lf 131952670539816)) (node (lf 1062946280693858444) (lf 15101272265) (lf 8389615707) (lf 15034081376)))) (node (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (lf 26941189365801) (lf 16846119067) (lf 16980599021)) (node (lf 9731940489) (lf 1024045) (lf 106993846205060452603936802) (lf 3211583)) (node (lf 18143888220177) (lf 44535120437257) (lf 16846266603) (lf 10469212184)) (node (lf 26940786663433) (lf 62127843385361) (lf 8855513644349823500462) (lf 109963645616186))) (node (node (node (lf 581639) (lf 138554572243056) (lf 581639) (lf 581639)) (lf 132503030833321) (lf 123709890978005) (lf 2089213)) (node (lf 46731190509587) (lf 140200551866543) (lf 130307497681093) (lf 3293515)) (node (lf 12013838499) (lf 630851) (lf 62129722662957) (lf 17046683672)) (node (lf 1400875) (lf 6107586579) (lf 974947) (lf 14227767363))) (node (node (lf 109960827576452) (lf 1466531) (lf 8265136760400524181660) (lf 3285391)) (node (lf 1677885448) (lf 1728707) (lf 1071984270166999238) (lf 3342687)) (node (lf 6778363941) (lf 1053962173398220994) (lf 139104396091621) (lf 139648446742556)) (node (lf 7315267629) (lf 990910679573217476) (lf 137454121795762) (lf 13893173320))) (node (node (lf 253959) (lf 4501284809600976371738) (lf 53332690051105) (lf 3277089)) (node (lf 121506572230805) (lf 117111478853765) (lf 136904835899593) (lf 10469212167)) (node (lf 25841275035683) (lf 15906480269) (lf 62129856929895) (lf 102266124582956)) (node (lf 7449485359) (lf 136903762026697) (lf 8523833403) (lf 15436734566))))) (node (node (node (node (node (lf 548869) (lf 16912449615) (lf 548869) (lf 548869)) (lf 11879702699) (lf 8255152219) (lf 16980599003)) (node (lf 1695889) (lf 855786745484361882) (lf 53332622835744) (lf 3309863)) (node (lf 720662262378037388) (lf 125908377182341) (lf 136904835670185) (lf 1597447)) (node (lf 11342766243) (lf 778319) (lf 69826572574767) (lf 13892943916))) (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 62125695639569) (lf 68725718605909) (lf 2089087)) (node (lf 11879456905) (lf 69823216705583) (lf 15504007331) (lf 3195205)) (node (lf 10625756950164884652048) (lf 119310502125765) (lf 15772442795) (lf 1597464)) (node (lf 26391030841352) (lf 132505178579145) (lf 62129856946257) (lf 125356808634426))) (node (node (lf 22541666230281) (lf 16174686377) (lf 123709890928845) (lf 2072817)) (node (lf 46730922074117) (lf 12416589985) (lf 8707908163813707907236) (lf 3227987)) (node (lf 8338730055520019054755) (lf 876635) (lf 68726792429613) (lf 13087506460)) (node (lf 102816082665643) (lf 1744981) (lf 1007667) (lf 15302418532))) (node (node (lf 86321394720901) (lf 3355738132) (lf 1826911) (lf 3326217)) (node (lf 120409073885339) (lf 46734143692805) (lf 132506789404901) (lf 3195245)) (node (lf 125905692565667) (lf 6241755205) (lf 132507057627309) (lf 109962437656616)) (node (lf 95119232770189) (lf 1777863) (lf 16712016089) (lf 131954818023496)))) (node (node (node (node (lf 1335429) (lf 123159530176596) (lf 1335429) (lf 1335429)) (lf 12819226795) (lf 14832853203) (lf 17114816699)) (node (lf 2214731785) (lf 1126002723126591642) (lf 8302034753247350751392) (lf 3178801)) (node (lf 990879889489035404) (lf 1630279) (lf 9150666052578913616040) (lf 15033171975)) (node (lf 11745419427) (lf 1827023) (lf 110620845065368920025317422) (lf 126455380754476))) (node (node (node (lf 13221601413) (lf 138553766936676) (lf 13221601413) (lf 13221601413)) (lf 11879702701) (lf 68725987057741) (lf 572024230804963390)) (node (lf 14027202705) (lf 12819325103) (lf 55531981545509) (lf 3211591)) (node (lf 123156108116112) (lf 128107668906121) (lf 62129722712165) (lf 14227767320)) (node (lf 128104984289447) (lf 132505178546321) (lf 62129789829168) (lf 138550948364346))) (node (node (lf 79791760533807327459983364) (lf 1466419) (lf 123709890863261) (lf 1974497)) (node (lf 117108525670533) (lf 104465954111648) (lf 1892455) (lf 3244381)) (node (lf 6778298403) (lf 1794253) (lf 110016824868412175078228012) (lf 116558702215196)) (node (lf 129205167022243) (lf 50583239802900) (lf 549504032302579762) (lf 16107724912))) (node (node (lf 112710479093893) (lf 104465954128038) (lf 12913153249393756454942) (lf 3244303)) (node (lf 18143888236565) (lf 97926090784102505085681668) (lf 132506789404873) (lf 3244399)) (node (lf 125905692565637) (lf 14832771277) (lf 139104127393965) (lf 123156577386536)) (node (lf 1062946280693907620) (lf 15101272277) (lf 2056315) (lf 14227767375)))) (node (node (node (node (lf 1089541) (lf 136353669906516) (lf 1089541) (lf 1089541)) (lf 16040583343) (lf 16846151899) (lf 2072701)) (node (lf 5436088337) (lf 1024059) (lf 6778806307) (lf 3244349)) (node (lf 1318945) (lf 1035941177416278210) (lf 4501501009324950700074) (lf 16643981319)) (node (lf 1384489) (lf 53331750395921) (lf 140203773485287) (lf 139649520484396))) (node (node (node (lf 7231862348606289805445) (lf 138553901154406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16174686383) (lf 68725718556701) (lf 17114718399)) (node (lf 1220629) (lf 17114325167) (lf 55531914428452) (lf 3195211)) (node (lf 3615787041520735256611) (lf 8560262138234951729288) (lf 59930565189677) (lf 16107044888)) (node (lf 8560118005452542083208) (lf 1728595) (lf 16175177961) (lf 1695811))) (node (node (lf 110512261111941) (lf 3959840803) (lf 139103053717661) (lf 3195139)) (node (lf 18143619751945) (lf 811075) (lf 531485236082032678) (lf 3244383)) (node (lf 2751766533) (lf 1794243) (lf 139104127639781) (lf 131951865233436)) (node (lf 3288703019) (lf 119311307530437) (lf 1859795) (lf 17046683715))) (node (node (lf 918828891648401540) (lf 16711622825) (lf 1144037465621479630) (lf 3195163)) (node (lf 88521223397517) (lf 125907840344261) (lf 128108608430249) (lf 3187075)) (node (lf 1026915284114751620) (lf 13758931085) (lf 9298240007368015970476) (lf 136350717116456)) (node (lf 1433647) (lf 16711950553) (lf 8389615675) (lf 15301640271)))) (node (node (node (node (lf 4630683653) (lf 126458870415456) (lf 4630683653) (lf 4630683653)) (lf 62125695688745) (lf 9224371956933029675162) (lf 16980599005)) (node (lf 10805715085) (lf 1024029) (lf 15504023779) (lf 3277119)) (node (lf 53328528777241) (lf 43985364631620) (lf 15906726059) (lf 11274616856)) (node (lf 26940786647049) (lf 62128917192721) (lf 9372026984762365821102) (lf 12482895930))) (node (node (node (lf 1122313) (lf 139654083887216) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 123709890977949) (lf 2089209)) (node (lf 5704425491) (lf 17114325167) (lf 130307766132933) (lf 3342667)) (node (lf 15235063971) (lf 745549) (lf 68727060930637) (lf 92369446043676)) (node (lf 58827831877675) (lf 12470404363979179180050) (lf 974931) (lf 14228676692))) (node (node (lf 109962438189188) (lf 12550824099) (lf 9298167940976811344028) (lf 3293443)) (node (lf 2147688456) (lf 1859779) (lf 1071984270166999206) (lf 3228003)) (node (lf 6778298373) (lf 1679437) (lf 132507057823949) (lf 94569274638376)) (node (lf 7315234853) (lf 990910679573217428) (lf 8523817079) (lf 116561655005256))) (node (node (lf 385031) (lf 105015911211163) (lf 53332689952801) (lf 3326241)) (node (lf 121506572230797) (lf 125907571875973) (lf 136904835899561) (lf 11274616839)) (node (lf 56627600613411) (lf 8707854109071898083468) (lf 69826572574827) (lf 11543273516)) (node (lf 4228243499) (lf 1117015867454554312) (lf 8255266875) (lf 16107044943))))) (node (node (node (node (node (lf 286739) (lf 16913129596) (lf 286739) (lf 286739)) (lf 11879702695) (lf 6376087635) (lf 16980598971)) (node (lf 1695919) (lf 1126004372998078634) (lf 53332488618016) (lf 3326247)) (node (lf 990879889489084564) (lf 7822338331541218279556) (lf 9150666052579048063176) (lf 13422362631)) (node (lf 127004935774371) (lf 909391) (lf 69826438324327) (lf 116559775957036))) (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 11215841098488869093392) (lf 53332555767885) (lf 69827243663455)) (node (lf 14026940553) (lf 69823216705567) (lf 15772442787) (lf 3227973)) (node (lf 10805813393) (lf 128106595147973) (lf 16846250155) (lf 13422362648)) (node (lf 26391030824968) (lf 114912724066449) (lf 62129856946225) (lf 126456320278586))) (node (node (lf 40133852274697) (lf 132503030800529) (lf 139103322218709) (lf 2072801)) (node (lf 5704458261) (lf 1515697) (lf 1044961022799544484) (lf 3277139)) (node (lf 1351717) (lf 12175328519692063703106) (lf 59930162339885) (lf 109961632350236)) (node (lf 102815948431523) (lf 46734814781461) (lf 811091) (lf 15435874371))) (node (node (lf 95117487743109) (lf 1515687) (lf 69825498701915) (lf 3244301)) (node (lf 14631010459) (lf 55530236715013) (lf 136904835916005) (lf 3244397)) (node (lf 95119098552453) (lf 7315497029) (lf 139104127590605) (lf 11274936360)) (node (lf 130303739125925) (lf 1728711) (lf 16712016057) (lf 136352864600136)))) (node (node (node (node (lf 1597573) (lf 125358553464916) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 16846135515) (lf 16846250171)) (node (lf 3288473609) (lf 9224227823600260169882) (lf 1859683) (lf 3211569)) (node (lf 4228128799) (lf 12027628456416746422278) (lf 1925227) (lf 15301640199)) (node (lf 15503515811) (lf 1958095) (lf 110621361574202983892762670) (lf 131952938975276))) (node (node (node (lf 11074183301) (lf 139653278580836) (lf 11074183301) (lf 11074183301)) (lf 132503030849709) (lf 53332555702301) (lf 572024230268092478)) (node (lf 7674638256168252833928) (lf 17114325179) (lf 59930162274341) (lf 3227975)) (node (lf 1335331) (lf 8560262142083443769540) (lf 68727060930667) (lf 15033171992)) (node (lf 128105521160357) (lf 8855446076609906966728) (lf 62129789599792) (lf 139650460008506))) (node (node (lf 79791760605864921497911300) (lf 483379) (lf 139103322218653) (lf 1144052860462170336)) (node (lf 10470203524) (lf 565315) (lf 531485236082262086) (lf 3277149)) (node (lf 3020234789) (lf 1925325) (lf 132507057873125) (lf 123155772080156)) (node (lf 1053937981860438178) (lf 46734747664404) (lf 2056419) (lf 16644595832))) (node (node (lf 112711552835717) (lf 1515689) (lf 12913288357382577569822) (lf 3260687)) (node (lf 2214830101) (lf 97926681079912863791333380) (lf 132506789404841) (lf 3285391)) (node (lf 774711505958748292) (lf 15906513101) (lf 9298240007368016167116) (lf 125355600674856)) (node (lf 1062946280693907596) (lf 14564368585) (lf 8523849851) (lf 14228774996)))) (node (node (node (node (lf 1409359877) (lf 138552693194836) (lf 1409359877) (lf 1409359877)) (lf 8781505959783715651750) (lf 14967070875) (lf 8389501021)) (node (lf 5436219409) (lf 8389091373) (lf 7181492323) (lf 3309885)) (node (lf 53328528793629) (lf 1646665) (lf 16040960235) (lf 16912449543)) (node (lf 26940786663461) (lf 62128917192777) (lf 140203773452463) (lf 12482797626))) (node (node (node (lf 73735) (lf 139653412798566) (lf 73735) (lf 73735)) (lf 11879686313) (lf 105181121531399715726917660) (lf 140204578824415)) (node (lf 1677893651) (lf 12819325103) (lf 59380406452260) (lf 3244363)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 68727060930661) (lf 16643981336)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 8892402629997261095088) (lf 1597519))) (node (node (lf 110512261177481) (lf 3959840787) (lf 139103053652125) (lf 3227907)) (node (lf 17593863929864) (lf 1614019) (lf 128108608413863) (lf 3277151)) (node (lf 6778331173) (lf 1925315) (lf 130307900350637) (lf 136349911810076)) (node (lf 3288703013) (lf 121510330785989) (lf 1859763) (lf 17047249022))) (node (node (lf 139271) (lf 1531963) (lf 1843297) (lf 3178785)) (node (lf 121506840682651) (lf 112713432342661) (lf 132506789388489) (lf 3219847)) (node (lf 1026915284316102788) (lf 15906611405) (lf 9298240007367613317292) (lf 138549740404776)) (node (lf 3288719399) (lf 16711885001) (lf 8523833451) (lf 15302516836)))) (node (node (node (node (lf 4630814725) (lf 131956428636256) (lf 4630814725) (lf 4630814725)) (lf 26941055115281) (lf 1810525) (lf 139105067180253)) (node (lf 11879456909) (lf 8388976669) (lf 15772459235) (lf 3326271)) (node (lf 53328528777233) (lf 40136872591368) (lf 16040943843) (lf 11543085080)) (node (lf 26391030841380) (lf 101553310987325458780586000) (lf 9372026984762097385646) (lf 13893058618))) (node (node (node (lf 22541129293829) (lf 138555109113976) (lf 22541129293829) (lf 22541129293829)) (lf 16174686381) (lf 139103053766869) (lf 2089201)) (node (lf 1946361877) (lf 1564857) (lf 128108474179749) (lf 3211601)) (node (lf 11476983971) (lf 876621) (lf 68727060930605) (lf 94568469331996)) (node (lf 10994520702001000833058) (lf 1745107) (lf 974899) (lf 15033172035))) (node (node (lf 109962438246537) (lf 417829) (lf 9298167940976811278492) (lf 3326211)) (node (lf 17593863929864) (lf 1613893) (lf 1044962122311188646) (lf 3260771)) (node (lf 88255274378863047984037892) (lf 5436448837) (lf 132507057823917) (lf 102265856147496)) (node (lf 3984712917445207425036) (lf 972894631594852500) (lf 8121147495) (lf 123158724870216))) (node (node (lf 385055) (lf 138001528610971) (lf 53332555735073) (lf 3326245)) (node (lf 121506840682645) (lf 125908377247941) (lf 128108474212521) (lf 11543085063)) (node (lf 56628003282983) (lf 1695823) (lf 62129856929839) (lf 13087637548)) (node (lf 4228243495) (lf 1794139) (lf 8255135803) (lf 16107823216))))))
set_option maxRecDepth 524288 in
private def p2434379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fe09380ff133919de33b8080935f127427141238102048c33bc6690dea19da469c8d303e526b62af89ab82d2132a4d4c295053a265a4d3c34906a21182081c615078a11740418127047a01a40818105082211641a783771096215246bc8d701012696377866e93470e7411285ae933b117442d899d01ee02240e2828b8516174c1424103883e02d40818941079a051c2e181f30a5618621d6c23f024e0eb24cfc1570f1526764bc845d133a267c4d0c37708b1267e42d897908ba267422c8379116e07ba4cec4111336041403588989337103c208828890b70d241a88458875b0eb442d4999815e0de40348460932f1e644328740866f00f419b49958c1e0d6a1e3c5c7078e12d24c9c52b099513160b4849d098926461c7838b09c1263e27c84ca931b0624136498b854626262bc862a930f103420583ea91e31774478498586e20db419749838af221ba4c0c2b1011125fe0ad814f0edd25f63b188650e79222e121888a909f0d3c427497b848602224bcc34b06aa11624bbc3970b6125d624e84da88c713dc260445d88c60d3422e48d580aa23524b9c49d093e16824b8c523039d25be171890692db05840e381ea92d7071c0a2496980ae06da4b3c5ef0c59194637a865100151a9e37986a692cb055c2594963818e03240914961894a176a4afc45512bb0efc1f046bd8d7a0d1a4adc157034d2566295862292af0fbc4514955877e0fbc1ee495387320c824a8c60f02ed253e06380de8657009c195805a929b06244a5c2ab04d9252621483cc928f170c1e6491585c624524a2c04b12870e5c191494184ca172c1e6493f82ae20ba49ec2cd127708f41168088909b089c42680809273047424349378c8e209247fc0b511cd227e300880b0fae24d441786070f5e093c05a861b113e0a4c3ad88ff04c924d630d860110161f5c0568819113e181c3d785cf05fe132446982910f2924ce1f883dc8cd719ac04049318922133a497c2df063d24b603881f0925701c4487492982f209b2493c505124b0fdc2f549238ada23b2490c18b04d9247e1ba84c8923b1394261491b818223ca48cc397090d245e35b8346922b1244258491385c612da488c179033d243e074810a921b0324485c42b12052426248853b0965241e25a85c7079d02b630080ad0c862102482c11d01b1240e17183d292030a8c13648f3823a0eca441c2df07a50ece02580de815b18043eb880b113e181c3d785cf11e602b430d83b3028e23fc441882e8767093c1d948ff828e056c0ab87950ef201c447dc23703e523c62ef8836908f173c27f84c2815b18043eb880b0bc60f14056831511f502b630d86010fd623cc3eb880b0c06211c322883d0bc6181c3d7824f078a227c2e78647104a0e5c47888fb061a0c7416f82e3105e13240568147078e099247dc6011016191c47d48fd828e099247dc6050c02174423a88f987fa0faa478c6011016180c2e788f1063a0c3426f84db04261672478c5cf05be0b8c47848f789d6130a47ac071021912fe06383ce87670994063873a815b1ebc40582910f2a01c4056837d05be12fc1e781f3016a0b2c08640ad8766020c056885491e718043ad86070c020a4c3d748f1898220ba477c18504d91ae617f84c882a305440d3465b868e196c35c48ed80e207ca475c5d105e60fbc1ed48e9841604fc0e848e78096036a472c5af063a15e418684e291c7072c0f848e1919205ac0da84c3098e0dcc013830691bf0e5c19048dd893a0c4c27484de91b70a1c142861101cd233e21f88ce82ef0964155828882e305c4006817691b30ddc28e835a91af19bc377869c91ab05ac0da48d382da059400948d185fe0f6a467c3c107c1233624e82f9119713a426348c982d60c1426348c788e20f0c1f546b38a42176a119c233011109262a7849f098108d612482350111194e32986b3068d231624884b291870a2420b863891830b5c16e84c8917f105c23a46318b960f3a317c6310b7218ba45ec157105522ee11b88a69173022415bc1c5056d22de0e28088916b0be426048b38b0216aa458c5cf0c4522be35a8346856f0adc14348ad83d20422185c7b9061522ae303860d0c9d22a612d8012914f05840d848a5838e0a32451c455077e0f72446c6070c1a210a185c88d09fe0c2a450c2ad0111225e14488970519227e301860506b522762148486913708ec0b481b8913309740094897841a022244ac49d09810c2e1a4838907160c2c198489385f2131a448c491096908261048088911f08c40c481b6911b0e241c58336911708c404448898626137a443c42b07a519d637b8674910b08dc122878e8d131bdc344488385ea13223dec7bd002522063cc801290ff02041a3866b10fb1bdc35a43d58baa0f54263487b88920f7243cc44707b921de18283e090eb13f426148738c0e176a438c49d09d61372437c4650c5121b61df85da90d71154311486987e217aa433c3c10bb52196226843d06b5218e1df83ea90c300f406e485f80d207ca339c6b10cc30204330867290bb01a4044485b80d202ba42cc1270111215e16f83ce90ab07cc0f7813903a1214e00580810caa1bdc33546598016196432b485180160d1c32b86f30d6d213e1ac8460909b19a437a868c909709f40f7484989de062c0db435786ae004a423c44308ae0d6a217c393085e121a422c2f907b5) (ReplayFast.packedGroup 6 0xe3c2d0431585b20c524b8c20f12e122fe1c688be915b0e341c489e8850b0a1445689b8936716044d3c49109a125f615582cc915b0a14456829d0e9522b614e82ab059a09bc13b82850e361cf406389a70eb617742f7871b018e1d243a186fb115a25f43aa48ad8bde1c6c06387490e861bec3a285e3078a19343a78429129208244cb83d3076a051c0ab852b06ce0b7c4568750934f1d243a186fb0c8218fc3a786570ea9269618984da931f2694040465788522732142c2850cae236614a879e8caf0a1439580c70f6a1c241bf838d071e09dc15582cd04de1da4337880b0bde17744c787f30c9a1ffc46c86570c2e1ada4c7c9a7041119be3068638850b0a14337864113820f1407f8285131e0b34137866f0c8219344df82950bde1e5c380879d0e421ea43af80c712fb195c35b852f0c2e25f235bc62b0b5a08744e54657818e17bc2be85850b02195c37986b713aa0f4c30c83671365275621289e68caf031c32b868313aa172c1298251097e002c0c18041003e068a4eac6dd0cae09940aa814902ae002c24d89cf877217324e5c6290b5a044c11288d791ae0aa24c7c2b1130201a4084810d01a603a4006802f06b227ba3ccc41701d119be142866f0bba26fc15982cd0c7e0a543d187a908522752337c66f052a1e8c21489cf1396271c3128798916f031c39747998bc60f143cc87970e021e7439087a30f5e1d7c0638429041225244f185ef07a6051c0ab83b50a560b7c1b387a5115b26cc265851109ee13944ef466f8bc6185413782cd0566193c14a898e850b03fc1e2827705560a1412c82cd001e1c143db872504de034c0638763021a041c03488b9011217b4306828303ea1f5c2ee88ad0c9a1f3445b862b0c52044c154869d0dde19bc0408045044a253c04a85ae916f15e42c0821703221f22456c60d0bc61f044558209115a22da4d3c1470f7225242e189970a56269a43ec46d068e21f436946558caa002a4c7c7210f46031c21489e304120f4c295814705be12bc4c787a493df07440f549ed80a206c2456c52b115a1f043eb89eb8bde265a4f4c48d0fe5279e219834693cb07240f649e388520a5445487ae932f10a430c48b7828e22dc0f6420988522502054c0a9041122662508144850b09644bc889913c601c40f2835b01ca0a1244cc9a71132265a4f1c10d13c300bc06949dd896627662e48264913301c444c4997932e043408481eb01ca1474069835b004626a61b780ae934f07b40f981c700d6004a4cac1c7050d226603581e911320a2c14380e51329265e45b81ea915b15942a9835b01ca22b414548658c1e0a1a375c1c902891ad61a3858d0d6a1bdc37540ff853603fc4328951853a1cfa432c7850efe107c4cb89d90e3e031c4ce8147052a1dec12c89a710ca254430780fb01fa0a1c10281cd0112004c05288830069269e4ec8997052a1dec12c899b0f0a269c4d449d9883e265c3c2877f0f061df437f871f018e0a543bd8259133627643ae89e110ca1904326850f0f2a27743c749e1883e1c7c4ce81570f16051c06387850efe1e0c3be86ff0bc60f1430a845906ba0dc41bb84cb13660f342f883b50b7a186429785110f1e18fc27b84e50f2a277e1fe83150c52276e23283ea93b309bc4e9c2cd138b045406c49a991161d724d3c41f0e3e031c3c287830efa1bfc1e2861508b20d744d985f10c3214bc11a878e932f0aac22ec2950ef503fe1e2861501fe269c49d845c88c30ddc1bc81ee88bb26e422e8615078a107c12c899b08c20ddc1bc81f3028e267414e871a909f174c136445d8c2a0f144d3884f08ba0aac4d448c182ce06c207fc41f01fe230411f8237045a08f4044864111b12306094841f13a60b34320864d04de236414a88c091b30dfc38487b50ffe202c3958769018e271445448c1887a03ac20f89db13b2031c4a0814711b2230420f87970e021e743d7875f132e143c4eec8a912fb14f44d948c181fa051c0758979051621944be81e902ae23043e248d9883e07cc0f5852b11b222a43eb49d98e421c944ec49db8f9a1ea44ecc97910c9274e14a82ab087a107c3cf8799130201a439080c71282051c0f988d903d525e612c88f98c1e072c14348a98bde186207fc0ff047a08b430a83c510b60222081c71d02ae1cc207fc8f90b4618541e2885b12f2107c2f180ff020627541668101024e193c04489d3031209b42e988a902ce07cc0f588d9041e275e205863893ab09bc4e9c9cf13a30a543d149cf9332031c14a87970e021e743af89cd9292170c30c89c58a7a14bc4d94999852a1c8247cc615078a216c49d8999083e040c4e289cb0bde0a543d4875f0c3214ac3d18615078a216c4bc841f0bc61c84063894112920f4c0a38157076a0b7c47687a508b2132c20584f709ca0c5447c49cb937e272631f89c7852a1ea24e2c26f059a045414a87211387031c06c41038c2a0f1442d8103130127062ee89bf852a1eba4cec0c71281266630a83c510b624ec07f48d382ae20a207fc615078a0aac12c899b08b20ddc20f88ed028e03fc166826f11a602d44a048d381fe11641bc837703de23b409c836d12f22674469899902e526f61158239011126664cc81f2845f090411780889377157c2654999804a26624dcc29d136f0a543a049b581ce0a224d9c941079a05540a483b9076e21424d8c3c70795)) (q (ReplayFast.packedGroup 6 0x1a8c32a83b9079a0f3c1b282ee8b1317ec53f8a8110a6049433b86790cf60a9432c862b0772162c2c486710b99214e08781110c5919de33b8124864f031c06c80c70bba288c5298a45049e09940ab81550292051c14885fb15020c9c4298a7594b229fc33480810cd629d434686850caa012c11483b9034a17341e68183084e125c3684327818e17745118a530bf6093c53f826502ae05540a4814705222a04542832714f629da540c387070a18a253fc2d305aa173253dc8e70e0d29de52c866b0caa0ee41e6842708f61b442be8628864f0c5c53b8a7b08ee189431188b10b9e174430284c3064e28fa53cca7f14f102660228225073a026253ec255150d29e62ee85e3018e093c1488265129e051c0a4815502ae0114540847707fa294c53e8a850c8a1e3c53c882894a717ec2358a52950f052c24a83c70b9928ae2d885ad072628aa542c5fb054a16143154a8394ba12dc17486d094ff17742f180c7049e0a441328147029205540ab8a7f1503191c3c4881b07fa29e62b48a7894ff17ec23b811914460ff453e8853854a19144294a7d862e29dc53c8a7b8ad21df43c186ff14e929e631188b10b9e0ca42614a778e1e1fd43e18a758cd61a9432a83b9079a0f3c21382ee90a718b4315838508f60f4c1e682df059e0ee453a88b10ad21e3c37f8852916322c42644a7590521c3c429c58510a529465288a738eee190c3ba4a6b8ed229aa538c539122d29ae00780110dc92946528883f14d629be324883a94db0b8c4a14a6b94d618f44214a6b84e21eb41278739102e031c4038a6b14da20b414882650f26051c51d883514720a8c49e4a6d849e031c5334a6b902e1ce413887ad049e031c4038a67105a0a4413282930f26051c3ac855712760b34158898100d207ac08681d114d300340694a6782ae0992528c64314a21eaa530c5810bc218a252ac6451071294640a8737049e200c52885cf0c06181430d8a0514c22952532c2930ead298640a873714c2298e063826494c3200c0a3814f09921e441ba893b03e5297e069810c94ab031c52a4a5d8a5a296e24984b294b30edc21083cc94af15f429685ac94a3205439b824f018e188c5288a55917a0992529c2a70c5929462b48a4f85221e42231c2f508c5293617a84e90981292e30185550c45282e0078a0a94930a443c04a4782320362507c00f141d267e0a7899e948b00dc06d4a4382a612ca520c3970b5d28fe23a83ea947b030421583cc9477127427384c2947317ec5134a3789f6249251ac26709bd28ce26d84df04261672518c2df096928be05e80cb10a125de110853b12ed28b617184b4945715f43684a2987ee13c42f54a278bc216043154a11801e2842502c00f14092896233846b10fd288e0228a218242037a50fc04b034d287602081a294371e143c78561142b003c50a4a19844a069a50bc3b90799244e29d89128d170e4c43f41c180161a2c0e04a1580221b82509c0110e4928460088880941f004437a4a0d8096237a505c0110f79282624785cc940f1b5c2364a0580221c12501c3830ce60c42500c153121127fe26384c306e60c1a4fec59509b527ee03481ea93f317441ee49f7860a00cc2b781f293eb071c432801093e7127c2ed49f184ba0d524f7c0e50c2205da4f4c25104a619624f3c9e308c207bc1ba83e093c70ddc1b983e093bf1774478818f0ddd275618284cb099200d42ea805f065a0f7a457c2590faf0ae430682868fa7119c35e865b0cda197c3e7c4950b991f363b785370ee51f2612e828c8f8b17441ef47c18bb20f823dcc73d02ae1d423dbc7ef038e072c00787bc8f670b5c1f0477f838a071c36e808880e700b4039435b83de07ac2a9855f0022003c0b9431587160c52188c38306210c3e1c1830e86230b44188430f85a20c3a008c01106b5003e007835a80271f3400947638f82004a3a2c7d300251c9639280128e0b1f3c00946f78f92004a37ac74500251bce3e280128ddf1f5c00946e58ec6004a370c77f00251b7e3d980128dbb1ee400946d98f6e004a350c70500250d561aa801285b30b6400942db85b6004a1a5c34b00250b5e16b801285bb0b74009465f8d42197a34fc6a10d3d1a6635086988d0f1a84343467f8d4219fa33ec6a10cf919963508664868f1b641a340818db20202005c6d900151aa636c86a88ce31bbc338449b8de6126a1dec6f307791a0e37986828d5f1bcc35746d18dee22ba32ac6f70ca91b2e37b86e48d8f1bdc36546a58dee1a92334c6f50cd11b1637a86d089371b7424d46bb8dc2126a338c6df09350ef636283bc8cdb1b1c1de43478d760d1a040c671010119a633480808cbb19b4040400b8cba002a32fc65f0015273624e85da9397096446d48e1801e238245cc25911712706063896e8d6b0e1c35a48c38c22230a262c4eb0989238e2ac88e2856f096415b489b89f2226a447c26f111d060e01c8182830300e40c043bd85a60ef224dc2d509350e861c083a085df0b3c177458d870e16322c7c3870b1d11be1c2846e88db0e1423642f1859e0bc2176c2cf05d9013e01b804e809b00dc026431180760c42187c03b061d0e7e1c0839e92e70e3c4b9466f857219ba183c2d7060d0ec61c483b0875f0e241d7459b871e166a23ac38d08e90c2616b83088b330e3c2cc459d871e16722cfc38f0b3d12a616e84a88b43) (ReplayFast.packedGroup 6 0x2842599c49d09bd2cc62ec83dc965f180c2ed4b2d88a22842595c3ef07bd2ca61f88862964f16f41dc84d30caa2c96356830e874b0e941be42478416091a591c15d04c9265612e8994848f04fc0e74233848e08ca590cacf09612c7e0ab89d902ae12d2339c4d1099e05fc3394b1d8a5a2142339c673061d2c6e1ed83dd163300c41844b178f8a0dc44fc4afb8a6a2bea58ac25b05ad2c4e17c84c7162317541ef4b0d8bca18f432587af0f4617bc2148b0d0f362c041cb87a509ce0c54240846507d60ed4587c0c712912c362f784fb16171e94584c5370c312c1e25885c707952c16325881c9607192c3c4489d873a048444e4b018a6e265a57fc23d10bd2bf61dc83ce95f7124c52147cf84aa1f3a12bc257139d2be610081fb033d2bde24984b095eb245c24a865895e71bec3a1887e95df232c572cae515de1e82578c23f05092bbe3cf829b0ef624ec1424aed922e2bae357830e95d312940c784dc8bff17fc1664ae785d605644834ae5852a232a349c66b01021954349822902612b8e349822895c3152456fc3470dd12b762be862a95b710cc56cc53d0c312b5e1c0838509012b563208808955b0b4c16783ca954b0e041c385aa829712540a54a8d8a56185c44184c8950f0ee40594a51893a13a426148cb833a1d7c4658a5094eb088c51548cb8ed61ddc322871d0eee1dcc31d86470ef21db406387610dfa1d9c14888cb14b217745298a850bf619ac334868d044e2ab4368857d0b5e18a423e80d89197048406c46c58af6133a2ffc85f1301054602081508b131284264457f808205640d343278b8617f42ff8a9f0d7904c60d38131034906765288327102e1eb40ce883b0afe193431f882310861774529457f90761ce440388050e2e031c127829104ca0a4c3c9814702aa05240ab8759047e193431f882d1046210c2af8a230bba17ec0f98a7500d22a1a237c183034907d60978744833b29441938739102e1eb4063824f04ca0a4c0aa814902ae11bc52380c7049e0a4c13281550292055c237819d03e911be4118641108617742c441f5818e093c1328157029205540a382910f26168c40287d10e2e178c23b8a5914462ab4327846f0afe2aa40fa86bd0ca6197c35183b905de12fa0faca5903e915fe3308a8d0bfa1af2237c0c71446093c1328157105a05240aa88050fa21c5c2ef857f155211bc3f4457f95aa19c2237c5df119620d40a3891111b907d65568aa90c4a07d43ac88870856047455282ef09061a8c362846e83eb07d4403857f0b5a14ac49d885f0111232e2de85df079e20d416f849d11952b565018a0c9507297454185390da12b4e05c80d8959f14e429684af0d7a197c1dc80b9079d23d64038011001e1d12193ca51064e1cb43d0863b15a20a443c3824f15a6191c40686230b9e180c3028a0b11ea09940a38157101e2b3c26448f5816a02fc47a874c95a720642ee8a8505221e1c12787ed0f761c2c29585690ada15644078a0b02ae0ffc13284b3016e030c24a86470cb220345298a2b044a1972568c64510252b3e16f82f5128a1f72505c7ef1415284e30286030e56003c50945619596158210fc21f034d046e022811b01bd2b362b1856d158d2b2e2ad8567158f1ffc008800f0025158641487f70ac2004400786f2956b158c55a4ac58f1e156c3c549a38eaa156c3a8432794a20c9c39080c70e4218ec3d785dd0c8a1ea432387a314462b1c5628221043a1dec4d186230a5615a43d28ac982ae2772563c72114461e743808a47158e087446b4ac78f3a1c043cf8ac70b0a2aa40ff85ad0f36067c295814702ae188c3d285cf0c06181426482f514212b1e5238a2311ad268e3ce87970e021e7c4d14ac58bba29645118ac70b0a291c562414b829612ca563c62b0b5a17b44ac4ac58f3a1e5c380879f145614ac31189a38bda180c302862b0c5a28442be835d14490c9e52883271586191c39785dd0c8a1cd45298a850bf6268c05a829101921c7c38d810d020e01ac03880e10812284c31187290df21c8c295856914561cc40818225150619aa509c72b0c06181450949a39586191c39785dd0c8a1cd45298a850e521be43918a59049e0a44132871f028e040c0a481550ad222c416f83cf07a60ee421386550cbe1af4335857d1345047e08f8486945716c4515839d0cd51b3e54f86ce958718ec39d4ac1833e00640d24abf8096068a55ec60501d12aee2108482957300dc06e4ab780d61bba234c469090524de31d893686c30d841af83d2956b15a4414469785b60b742ed419d833a036a005c00b0d2d2ace35e86530cbe1a8c558c2550f9e0bba557c381070a1212556c393084e16c4555c36707a52aa610e804b072e069410085ae954f11fc06c4aa58082007c0d34aa38c762022550c393084e120254fc3cd06ca0f3a367c65b0d9e10da503ca7b140d2a7634081829537191c322881e953303c41e64a9794f611b2549c2d3059e0f3a193c327018e02b45494a958c76191441e4a93849e0a4413281570c762a463ca882f151f15a43114a8d94fe29144738670951717ec544c85301b12a1e0fa8088940f263c5034a7b876e10041e64a79808a29de09080dc864f294453c83268133048404c4409876e10842338408864f1774063824f04ca0a4c0a4815502ae0c9c2c4c589008a036a2c4ca450b120362338c6690cd6))) (q (q (ReplayFast.packedGroup 6 0x2db2345c3810d1528961c28a24911309bc4444aed870a2bb24fac5d5167125ee137897a8ca30b3c328479d801a1e723a4c74915e506760ca819c91c309744fa48d591aa2382284c2730a112eee2758bba846309bc1184b73843a2dca4f2c55713c927b611c89ec977309cc5dc433389fe0cca48ec49d123910262fc8408949b127452644638aba118a501c03b1405286e5658a1a9723192c5e04b8d89da2e32566c55b17212b2e2ac8acc958b15545654ab5956a2b124fec4a313f928563c28a1494231e7c5084a0590062812108c60f042101ce1ba80728f5710c43d549e582ca2792607cab70219301e405800f180d1b161db83b90cbe1b12606c13f03251b1635886bd061e1b1202cc0a700b1302e1cb831c98130b9c0ae84b4980f202c00886ee980b09cc4934c03877e20520f0c067006600940f081e7051202bc1be80f701cd300614a8c0105561eaa600c29b059a08dc3c84bff84862efa5fcc56903e52c36401818b093a22242758bf9046213743828bbb0b3a2c3428b84ca8d67062c12d8be1094a0ac41df86b309c50f3e06382e3079d2fee1558bfa97fb107c24049ed82ce27b25fdc25904d922264458888918301544604bd997c606cc0b087049113062c27a8bd911112bb62338aec97f32f840b180a51301235627f88d497b3175c0c584f517b12fde27f84c097eb03344af4bf3860a1324458849f087e11440074b3389d62cca567cb1510cd215e24785c710ae131a447c14d159d08c6447818904622fcc01281b29697127426d8a33069e145c5a54bf38106016c44741b5814a016c0da494d84b2253259cc3db16720f725f8c26d0bb20faa484c15b12112c6643483bf07e213f42798315165228fc1a6840b12662c641ed490b8182242a5f7c46509012fb618483e0945b124451645098a1217aa5f5c2e105ce21425f4c5ef0c5106f62bd81bd0a292f9e01381b097cb0f7c1ee837106112f8e0d98025036d014611c805102ce06e25f0c25b11dd2f7e2ea83e08667015417e833297bb0a545edc2910f252f6613681b700ae26024bdc259055609b40c4897b17a5260e18989a513060faa5ebc5ef144d2f5601e81b897a721641664bd18c922f3e321883a979b19244184bcb86260cd25e4c643102d2f1e3218822978b11ac3164bc38a6e22a24d9c5e113652f06324881e977f015c0dc40438186010c06f487987da21e231ac25b05b102960d980a5036916ce073828c89b3032405f872c842b062c27984d90c6a08542d981b68d671acc2ce4bbd96c218d62eb84a304da18d42ce450983160f942844bbb893a05ac0b182d909bd08560c584f31322142426f85cf0bae12941368697042a01440444a0f8e96283a5dcc4f30bd52ede40185550ace28125c5c4f517152ed62148a8d17650846303861111e9083610682110289247e1bd891e9767251c30c4bb1975e099400e8650975f055c1298bad816e09925d5c3b916812ea61e78ba78b8e12c2567c4af159e0edc1e74ba58b9212ca5cdcb9b0f462e743904ba3872e120257ac49315e92e862e883e0973f16042684b9d817e24125cdc29d0c8e1eb24ecc3db07ba0b7c05a89d90969194632886a305d92e6625a84b306ce0bb25cbc6830cb92e560fd81f709a12e4e0a686589723139444a4b8f82ae12da5c6c591094626925c5c31309c12e2632287a8970f09bc0d94b85811e02442d84b83812202342424933877e24ca282c4f30a0a0c525c0c0c3016e19525bfc147098d2df627e85ea96f7139c2f54b7985c62c7a5bbc157033d2dd616f83e096e7160c2d74b718a0a2dbe1fd85ea96db16142be887e961b009c01981b490df0e5c459479d82ce01ac0f9861383d614740e8450989e61382218c4310c921ea2218c4310f3a1e82218c6430f5a18f43d7864b0f4609c41f885eb161a1e6c1cb843109fa13cc3d287a70a6e22ca218c64b0f4618f43d7827107e217ac58686430f5a17bc21884e70f4e0c542c085e110de218a218c3bf0f5a1ebc2f785a30f4a142429b8619083e10c41ed83dd0e8203341848b1511020d341a784a50c26176a586c6430f5a09c451b892709e21e943af87a7161714dc5a6479d84e21c8432187ad0f3a1e6c1fb8b0d0bd51e7632187ad0c961e8c214863d0f5e17bc13887010f2e1e7418b839716162db43d28adb0c3214ac297853f0ef626e45b5875f044a0874512848096db190c58087ac9617192c3d186430f5a10a431e87af0bde2c2c32587a30c861eb4214863d0f5e17bc30c864b0f460c5c32187ad0c7a1ebc13887210a5614fc3bd89b916d61d7c5b68147143d2db651d87a70b0229025b5c4fd046e05a40dc8aff0996009c02d4b6796ce1dea5b4c5e10b0224c25b3c16502da2202590c6230b9e130a4e0c2e31382053425f85c7076e2c825b2c39709092d8e22a8958969728ec5a584c096c30f9426f4b598bee2d62538c52d14e12d7e188831c96bb0efc1ed4b5b8b02289c31785f714492d662fc887e96af0b8418e4b5593d209925a9c43f07b92d462fc86288d170e743454b4f843216ba479c0bf11e52d360ab88c4945f10842138a2e969700cc1834b4985de2d1e32f86aa968b14ec2d64b43809603725a0c00b05412cfe1108a1e963f031c58f4b3d860a00bc2654b3b87de211259cc03105b92cb63cf843f16592cde0b2816d06ad2cd63cf85550ace) (ReplayFast.packedGroup 6 0x14ac0ef4b41900e0aac3038259050e0a2413b8351010a039c3bf80150e5603ac0e988070f6a1c245a0841f08aa22943f7899d02922eaa5a0c1d3100e1ed43848623151e14ac3fb814b175e2d02633c69505412e5e20f84550fde2674395413f87160e3c0a1813f09c52a665cb818281df03bc54c4c6594be0e2c1c68b290fde190c4038c4f132e190c403872b05361e142f182950f56276c0bc8271032a1ffc043852b0a6e1fdc5ea8a3718ae30343ed81ed04323102631c6070c4531863ff852b0a6e188c4034c5f9826245a62ec38d071e19ba62dc2e3079504d624a813497ab139c5ea4a5f8c961fca3ffc7ff0c92297a62bc16d02ca1b72624c38b071a0fb44314a5f94be1ffc6248769048a1914403876906a20d4c1a4829b052a1e14508829d141e315c60cc167183131660b3802903e5315e04286dd0efe05840f64c499892200a62ac38b071e173c2714c5380961f6a626c70906fe235a624c72b18921fcc62687ef0ffe031c6298785029e0824322880698a7031c3ff823f0c8a201c4e28284989b1ed4384838b06fe0e3443183ef0fb6012c626880711ce29e406e8119016e030c14d869304c6069c628c1f70345313632287fe989319343ff4a5f8ffe16d452f852b07160e3c62487f7189a1fec0ab84db091e12ca626c7f702ae23143fb4c498ffe0d442af8ac5188a201a5c3c2ab04b2181c1434a5f8ffe31343b48a5f18921fec2af87f7047614ac2da88c5028e2e1a627c35106a60e341a4838f0bea17bc6278a1094bf1ffc626855f0fee0d445658beb0ed208ec52f835306920a5414e8a11141e062c13782ab0ff60b34145849101ea30f2626c7ff0f0a191414d880697ab0e2c1c7897494bf1ffc1a8808706a62f545658a1b0ac2073c123814314bd311e073817694bf311c3b481530a56297c46287fa988f311c3fd8c4989de2642623c52b02b623125eac80717aa311614d878497ab31243ff8c45100e14ac1a883530692071c0f381e303d2157c3fb8c4d0c7e193440587f30bde265c3f78619053a107c5078c47022a0b2439588c504c62d3406f8bd50ed1313e337880a989b16d43ff4c4b83162642624c7ff0ff631243fb852b0b6a0e3c1c5899109b6062c24789650ed131261a9855f09ca091c4c84c47821a033436e4c458f3e0a544034a5f87160e3c27148a5883e115461687ee90eb12840b1887490bb25340444217830e071c42e88a50b32085a470c80f018e1cc22ccc22f0aca07ba10bc1c7115e22941a785990556071c42e893b03d604dc45284610152003410b885914bd229600688a505562382621c157104d310602581a4830f02a442e81c7001a229449d818705562384069846102191f5e0c3800d114a071c49d885d01521f2430a87d714bd2f9614288208faf118422c4187801a22940e3893b030e21740f5835b028e2f94054825d0fae1f24097811502522164156899511c217b41ae8c41188620344e1872e988707ac0a381ef0a56310c4cb872c9887265c40c880f132e1fb438587bb1786108c06c80c3016e197c52e86bc9883204c40f8735187f031c10449db84e22fea4decb6914c20c344ed496b818e1cda2a6c3470dd215323e4c0a9001a22940e3885d17ca09dc09780eb127625b40f787c903d6051c0f7852b03a6205c38b87d1105a1ddc61e8b8f0b920bac13282a1017a002a0c3c18712d502a600688a50556238403880a9137a25b261ec1ef03d614ac0a384b28153071c145800d114a238403889950ba202a449d81ef06b622ac1b983ed01f5234e4698772987720ac41c8537107d30e630c85c10bde12cc4174be582ca08340f846b982ca15ac35c40a9877e0fc4054420d8aae083242ec00d114a01c403480110c1e22e23e4c56d0ab200421adc1ef0aca0d6a106c56b002102a600688a504ba02a461a8011094e183c2ed40fb87b603ec1ef40a9838e0034452825d187202a40b284a1041a1f2417f80110aae21740f847c9894205941ed84c908a6155c00840a99872071c00688a517ca02a41ed845301f61f2400840a9838e0974006830906e60dc41ba892d03de04f4054810904fe176a61cc1c7001a2294470845300e20f6c1b9893b03dd30de29b84b6986b0bcc22983da98670bec06683de986300cc16b4b8194f2036c5c0866a80eb041c085809d00e930be2b486050c452296072861113e22292447c0c71646223c1324c2d818e0f32062c0c515cd02e605c8a169857089410e8a24985316942c28487090204845124c278bf2119c31485a509013096311860718470b245774c219742188a173c04b143e068c46284b7029608741738a9d8caa2a7260fc2ad051530761718ba8983710a41e94c1980d607ca60bc62d040618a23e4c60f0f9130562a784c2917f07140f548678c22039414448658a3a2192032c12700ca0432147c259077e2ca451f88bf0c22219c205828f028627d2609c15502921962608c55d0a9e23d24b5c25d094a05844b54b17962e08425f5c5650aa623d25e0c1cb0aa616442944b6d8baa1302593cb1109811f4e53f87d295db0b4c59349f7860227da559c2d115d91426279850890f30efc43c45778c1a18243058a108ae315c41a785768fa70e143e94a93859e2aca35bca810d6d19c65498670940f0e145034b278b8e2c9a5b5c27516d527de01689f696730b3c5f54af3870e)) (q (ReplayFast.packedGroup 6 0x109403187fb0b02289c530811308da1b4c34486d10a5e125c2d6851509a207e413c81d5026606fa21ac5ef0ffe021440180610c3214fc1a4878481fb101c25e836900c20e2c1c7843501fa1fea25ec7ef0ffe168c04286250c2a193c23b880301fe22b221ac7ff0b02021440185dd0e56101c3f785a30c4a1854327811502521d2c060843507a60f3406b85c70632133a203c7ff0b46021431286151892193a1b4c7ff0b46021431286150c9e200c0308389071a1fdc29b88a905360a7420f87850e9608dc094848d050a0fb43f74349846e0a12042c13f010a297a09fc63d101502161a4806104ea1ffc1c5838d16521fbc0428b7d0fee0da409f408587160e3459487ef069201843ff808507ee1f6c1b487f709fa27ac295853f0f0a05a411b8b6b099601cc0f943698a6e24521a4c7ff07160e343fd8bd50fee18f4405864b0fe62ca43f784291785026604c87fa80c301843b4419380c2312c3b4413f924e1f6a031c06100c61da207ec4eb12e902660308769031613cc4c84063831613ac4c8406180c20d441a9834900c60a745074063827e0aac1c7838d0cde018c03087ff010a0a2c04c87850efe01ac1b4812901fa064c085814718ae107c61c85370fed0da6031806118ca200c0828109019a03fc3f74193827e02643c280850556018c145877f00d60e3c1c6866f1016018430a87ff032a03f4085841f10b622a4295853713aa1fda07ec7f3010a04fc1558063051602643c2877f00c21ffc1c7838d0cde202c62780cd0e561fbc2148adb017203f209fc8d900c103f606387ff00c21ed4384837f115226741e6852f18260edc48b40b386a60d441a48a11071a0e3c2bb82af0c71018e1a880e900c21ffc39587b50e12018c04c80b30f0a051c62e880b1152315c3fb8baf186e052c4ee83650186031c173865080c7018407e806318ba202a07ec7ff0a7e1e1429b8c570fed018e03085ef0c4a1ffc29f878500c603f43fd813f144e0a8c4ca413f832a14ac03087ff0a6e1fdc29f87850326319440185ef0ff6289c53081130b02177413b85a306d204fc285861709960b7c1e986dd060a1fba1b4c72b0b9213440ff80db008a31320c9c72b06a202141a98349016a02fc0638a0f0fde1b7403589d4827f0c5c3ff80610bde289c53081130a6e1fdc297853d0a561b7417e813f091e132209fc7ff0b0201842f78c65100617743da837f099e1734559840710f903f639580610ffe14dc3fb849d099a3194401880b0bde17742d1838b06a60e3c2718a3302f213a43ed804b034a089410e85a70b5218ac31483210226280a059cc651006018439587ff00c6317440585ef0bba09dc07086150b461c241c5835106a60d241c780990f0a0a7450782ab04b21adc4ca85810afa1b743fd801500d603f42718a3302f204fc2e480b3033e068c1328219007a02d40f98035097a15ba059c5c70b921ed4384814902ae098c35d80b30cbd04fe1c5838f01fa138c0bc813f04be17341da85da827f068c259804b0fee13a43ed40fd891e12744b287f681330a6c030406380c23114632880300c21cac3ff8277069215dc40585dd050617b42e985cf0e120d441a980990432018c0f6852b053a283c03586dd028a063c35b85810ff5026603087ff04ee0d242bb82830ba6173c3848085013207c409f85370fee130c264802d00e603f407a86dd025e05140bc81a51582012c3ed8a5105f20ca43fd87ef115a2bb4587413f80c21ffc13b83490aee202c1a883530b5a0a742c08a0f0ff601ac62a818f0db9026603087ff1016173c30a85a307160d4c1a4852b0ade16b42c087fb18aa28cc0bc84e918a60692031c7ff043208840f5878480c331944018807027e180440585dd0ffe173c031879f032a168c1a8835306921cac54281930526093c1488a0f0f0a191c3f98a5301d20da4097806104ca051c0ab87f70ad2132426182df0132309417c850b031e315204cc41f08aa0f4c3f740618ffe1ed4384837f016a031c06180b70fde196422a865d0216018404c43698c02202c63288030bba1ffc3cf8a5305221e141a4835106a60a4c507824f150a173c3da870907160dfc1c786dd06d200540bc84e30ff605f453c8b810cba06645d686588327064c3fd813f18aa063c0bc880700c61e7c1a8835306920a4c1488a0f0f0a0da61a9808703a20d4407486dd00d60da40a3802f033e042c10c861f10a90da60f881eb0ad208645bb87f68327319440187ff100e04fc300880b0e5617742e885d300c61e7c0ca85a307160d440438353071a0d24266858114720a8c1368179032613444d381370b8e1fdc1f582930522283c3c288a50ad22c8445883290a1504fe39588070c7604fc40541df8c8e1fca09fc7ff18ca200c031879f0bba2a1440387b50e120dfc1a8835306920a4c1278291141e1e1432387f314a604fc20f8455114a1fbc1dc899d018e304c511865c827f1ffc3da870906fe2a3c3fb8157175e099406380c318c22e3c0a582e70ca219641b480990cb9018e40387ff0f6a1c241bf8351010e0d4c13b863b0556181c12c880b05120a1c0dd8b410f0a073c110814f025e067c0d380e701d6191c5cb87f30e560114031813f0ff616040bf85ad0a822d6a031c7ff029e08840cf81ff034e201c3da870902a201146268a4708d6046405b84850cb20e4c33380630c46) (ReplayFast.packedGroup 6 0x102c2448a3e8d332ee413486bb0d32107c1df826917861ddc22a843f08a21cf453586030946176c12c82930ebd1aee32586250bc209a41bf83170d761dc41398b188d7709a41df83db0b461aec25582df0b76197c27984b10f9a1d2e32187768d7709a434cc65f0a2b13cc273876e86ff1a641c4851510d204cc1bf87648d331dc43f1827316e114561c4886902661aec3b2448b8ee2209c1398b7c871313cc278876484d31d2c34c85dd04d2145445e8389091602fc14a829b0eae1eac3c8844108a60aac4bc8a048d27069c0d181f714f2037408c86928eff02d451883e08ed320e4322883e8d33177428a8389078a178431283190d320fb4410874b11e6077a3a5c5dd07121454134882b117a0f1460185bb0b7e12d416f86dd07c11cae16f895c8d3317741c4851504d222f41e28c030b7e0da40ef853d817e09921b4c5bf0dba0f7218cc83f078a300c41987e707de0c64223836907b514561c485e10a7a145434c8bcc8e13128c3078bc08dbb02d413246bb827e0c4c51a45158a7a09a42f085bb0d76310c28a88268d770e2429e86998c961774312827110d20a3c344c2950f5514f65e8853d0c962f1a29ec3890c4a17841fa853d00960e5c34483f10cbe11dc2ee828f0f560a4c1df8477078a18941998a3f09af0c34506428f87e2276c15584d7051d1a261f88b5d0ccf0b7c191465f84e221a229ec38b09e209c45b7438b8c861fa2134c5dd07161eac14a85dd07161eac1348389078a20fc29e829303bd14fe3018605140914f62ee838b0f5617841348833093a0e241e28c03149e15a45478a4b0c0a281417f86b907c222c40178704871717842ee8269106612741c483c5180609642ed86070c1e184441f8a050716114c14e875687170bfc24e83e1053a1d5c06687050d720a6c3c8426987120f142f086250a7a192c138838b077e0fc44348a37062a2ca451f841508160a7413483db0ea6033425c8ace8a7b09c41fa838b89ce21a21c4c5e107160e244088b0506a20fd225ec0c70a010fd6321883487130e2c1c483f5097a203c5e4851f82ae16ec28ac537096512f6312838b07ea168c1388a2909ce2dec21ac3e516950e261fa85a3071618942df80c7071212742738435062628cc26d851711fa28ea21ac3890716139c1fa85a30c4a2d2c13883e516f50e26063838b086a12f42808389103514062df8a66897b0e2c25e8b790c961f7a25ec38b0c96206a21ac0c7071616fc132815706a2190c416440784e217aa1fac38b0bc22f341c58643032a16fc13884071026031c1fa8b7b11a609921fac83b07ea207c1a8c42906a1101e324838b8bba16fc40a80c70716101a1c7c5bb08690e2e1c785dd102a0e2c41f85e1106612f40a388bd093a15a42648a5103e600b448f8306897b177440a80c7091716fc132438f8bba20541c788210bba0e2c323883e886b14ec521438f8bba20541c581950b7a0e3c3d582910f2230b4030822d102a107c21588cb10b21d5a1c7c5dd102a031c2df82ab071e25e4203c791029e09921c7c5dd102a0e2c41f85bd071e28f43ab438f80c20aac12c8607050e08144f78a0508ae0e3412381cf17f629a41628089013e04321c5c5dd052a0a7414d87ab0eae1e441c5838d80c224ea1c5c5dd018e16f41c5894910410e2e03082ab12f227bc5028071042e04a4226810d02121c14017802303d607cc141836f015e22e21c4c4f107ea17ac1bfc26700c20fd418988c709e2138426f851f094a0b7400782f707460cba1b4c87900620c4c1798705118e281412d84a5165d0d4e3038a8e86a316f4616433386b210fc0ea43199066300c40a87e7062604fc4318a3f082a102c2ed83db07ba0c2e0188b1484f32ad43c9855f107509a6499881083bf20543ab8455107d075640b875908a6110447a41bf88aa10fc2288a0e832716ec5cc413f894a175418983ef10c628fc20589f4813316f42df80c7097e099416f8b7e810b20cc280883080c301840428803027e178404c408580c2021440385dd0c76202a099c2730bd5047e12c8286810f107c311406180c2200c0428643100d018604380610566202a031c39d023d018604382a3010a201c03087ff0f6a1c241c5837f06a20e3c099879f14721fec03180e90326062c3fb84f509c61f6c24784a50e56302436e829313821d2c3f78455019a0b0c08341338556021a06bc6990541021e2f18085100e01843ff838b07120e3431d826f10162f8406b87fb0b02021c2e985d10c0e09b43cf8179134e1fdc1f582930dba1d2c199864707fa0c145fa40878ffe0214403863b1016018413780d70ff616045f0838b0712021c0bc89a709a213543fb848f0b8e1cac13486dd0bb60ccc1df87db0fde031c25f80fd8632036a043c7ff010a201c31d880b00c209bc06b87fb0b022f841c5808706a60e245fd81d10dba03f43fb833302d61f6c3ff8085100e04cc10c85af072e077a099c06104de06c4166803d022a037439540fd80c21ffc24889090f0a08dc0b38c3d004206c206bc06107160e3c0c5826d0bae138a059c0b70186197a042c08510160a540594085871601841b4838901fa0ccc042872b080e1fbc3ff85a30c4a185432783f3061600f425e81150252035c060874a81fb021440184070fde0da43ff85a30c4a185432784770bba17bc3da837f0fb62b6c07e848b086a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c1df849d066a26e24bac13f0152017c2ef8975103a12741df833513a125d609f80a900be177c4ba897b132318fc41842ff860a0bfc4c0c01105ad25ee24e83bf0c7e176c12c89c692eb017c09f84ab0bbe25d41df88fb0fc60be41f780fb052a05dc3d3497580be04fc054849d00b212ac1df88fb066a222614a879a871f2aa44448a0c827f02a402f813f0c76208c416863f107604bc28080bf0eb104be075882d02ae0efc15985df106a21742dd85a30a0202d41c784b509661e4c16f8367025e1fa42868a0d061a27f40ea83e0825f0b7c0ab85bf01d61c5c3e8831707de0c4c5d8886307c604bc2328473083e07541ab848312f201ac08a80e90209225e008800f0ded04fe054805f0bbe04fc31d88350eb212741df83350fff0a4c3d6413f8bbe03ac31d8823106a0acc24e8059077e176c3f4863f04b620ec3a28397060a03341f0841f03aa16545f786388153017c04285bb104a20641df813f0b9e225c421829d0eb61ffc41781570a020a6c05a8795096a0a5416f87af07c202a415589ef12f2114c00786ee8fff0214421829d0eb620641df88f1095601643f588fb107a139442183f7052a157c3d784c301521ffa47dc04b0bbe16e41cb8aa9141a0c8c18882df0d5a1a9444480b501860f84178841f06ce1862444ca2311120eca44bc3bf0b7624d430e889f105e0f840ab8a30827f021402f83bf104a23c440487d50e3216ec44b884312f604fc3f5804b12ea20bc0ab829b18122ebc349413f810a25ec41e805f112e210c14e875b077e23c409f83ef062601642768a3f105e137c220850113be02d447d497b810a017c44b8843077e23c428f882f12eb127449ec5db04b226fa44bc085152a02144ba882f02ae23c449e87eb0faa1c6428080bf016e225c3ad4975810a23c41df849d0bb609643d7829105261e543ad8455151d24f61df813f07de0c4c2ed8a3f04b610fc01886ee80bf2174410893d00bd2596344883e927b031c042885d108216f431d8949107d24ee57f851480bf017c042885d0603210431f883880bf217449d805f0b4616ec41588bd187612ca02fc85d102a0c0449d883f053a0a5414d87570f561e440548705060a03340b6806b12ba00d4229844100be28142ab8afe8603021442e8841056620541f7893b060220fa49dc08510ba18ec4204301853a0a5414d87570f561e4405489ef12f228143828453060123ee17d83e2866b18344564059877e0be427483ef06260cd41978c3300b1236600886de917303341f048ad84b2176a452c25b0e09228617f83e0912f2d8c173488b905a2de440b48898232280a43ec0b501b1216605a82df10b121e624e8169098d217631e885d010a21e242ec63d10ba021443e8351103121f6042865f0bca18542f18295053a0fdc3d5875b042e0aac4f78979180e114c18086ee90f3192c412485d8c7a0214321884290b718ec4114859883e0f8a405c97f133e1d72403c3050de9200e00882da8fff05b437747fb815a227c30e89f910311fde22487f3877e2cea030c06110b9085e03082168b3301842cc418780c2061a3ebc0610fad1fbe0308888841b0184106435b80c20d6a2ffc0610bfd1f2603087c88153018405447db80c22f4a3e6c06117e51ed6030897a8f3f018442c423380c208ca3c2c0611279003e030800e8023018400846bb80c22602117c061045d08d603082348d33018444b451580c222e2284c061114102260308088891712742af88b4891316f42148c5a85ef015417b8bca880f156460343f78f2a0a6c421437f80e207ac230802f02190da62b583688603033418083e286d305b418184ca83bf01844cd81de86330a443d5426985261eaa0efc00f0d2d05d614a8bfb0f5502162ee808502ea20fc0ef8688842b009c18441b589d606d20bac5dd010a178441982690eea062c10a8175107213bc0ef87ab048a2f6452741df842a0da20bac5dd010a178441982690eea08540ba86250b462c3441580610bba02142f0883304d21dd42de8889079e1f9a0bac6250bba178430a8085102a0c6418b883304d21dd40ef821502ea0dfc41c4175831613bc12281b503662f645f18175094a2d821bfc5dd010a08541b487ab0bc220cc134877503be189440a85a303160a4414987910eae08dc1f28bd90d661c144f68167019a06c4195895e86d3177404285e1106609a43ba818b17f508562ee808504d209bc3ba41df810a17742f08815180620cc10a87ab0bba021452a85dd010a2054134877504de18942f0861506320c5c60188330b462c34149882b102a18540ef83db06d200c4184814702b60dcc1ba88fb0f2100c61ed803107b909ce030888a842b096430385db0946129410a83db07ba00c43824215887e1144502408584d21784042877107ea01842f085dd053a0a543a9897b0f5502161bf84f304e602142ee83f70a1208543d584070b460a545e84407831608c45de437f80c2190c1348777053a0a5414d873d0ebe1d7413889db0556064442c893c842b062c139850909e6253410a8b60836b12745dd88d5036902162f0837f010a2044134877104e6122c2de8927079e1f8a1bfc269177202143b585bd080e0e241e785148267159c311408586fe09a42f085dd09121dc40428132891309a41bf8bb90c921dca1bfc6bb0bc209a41df862506fe0c5c34c83151652) (ReplayFast.packedGroup 6 0x10d44788295086217ac514863d0c961cc4393828f09121cb2478c0590e7110d631e82710c92139c5bd8a3710d210d246ac7910aca154c50247f78fee1d5a463c16b02c61c12453c56b0aae281243dc00f00221bca42ec44105fd08e64f68239114e1c1242dc56909911afe0c784de830f27cc17f413f89d62352042c60505fd017e39d85e10e65016609f864100be04fc02c808504de23c40c58bfb0f5e11dc49b818680bf017c09f42f78ab228120bac4a513e904fe02c813f02ea177c35f82f7027e01640c582b304de2fec31d8961018e09cc4e947f78886115c50242f782ea0bdc2ef8059027e1afe31d88350d7e1ed428f463785321e322ddc555099105d642e813f00b218ec41f826f053a30040ba875703121e7a17bc13f0b7618ec17b88228b7704fc31b82f780b2062c15982f704de2fec0da82730c7e16ec14a82cd0f521e9408a853701b2098c259463780b204fc31b818b05660bdc137826d04e618fc3fb47fb8bae062c26f8be30c691fde2dd82cd0c7604543f4882d1076036448c80b504c6107c51887c08c6f13ac24e88c903160acc137850104d90bde0c583bf07de0c4c27a8b8b07d6137c4fe84730c6e175c252869705ee003a29ec4eb093a232429e46b388a225222dfc0e5129114f62ed8501831618d459944bd878a06fc0ea438f85be233a1a8c2ff098d04fe02c885d010a2104478818b04de2fec3d78187010a04fc40c80ad10ba210402c88f1031609bc5fd87af0fde1fac2de8291185a0f3c20f8a90827f021442e884100b223c40c5826f17f61ebc09f8187852a210a09fc059010a2174420826f11e2062c09f85cf0ba6180c13687fb0c8a0ac41f2859d09c504fe322808510ba210447880590fde1fac0c5826f036a20bc5fd87af104a16ec41e839705261d6c22a82730c4614ac25884b305be051c4af81b1019a00f43778321061a1aca054c3bf07de30d202cc08500b21de4320808500b221743ba80a9053a1cf409f81870ed50b9e14a875e830f1de415985df0ee20a6c14a875d0ebe25e430689ef030e0adc3728a6b01120196066845300c904fe02c876d06a202a602c80850ef218ec3bb405980b2190409f80a900b202142df882f02ae0e3c17384490a7a1d6a173c08510b60b9a1c7c085027e20bc25e881885cf021442e884111e20fb41c787f7118e0c4c04287eb02ae1f5438c864d0a0220f405b853705cd1fde0428c07010a0fb40ab87d50e32193441e85370a0202d405b83e305ce0bcc3f5413f80b219040548059027e17443fb485b855626fa3fbc08510ba210430a87f710320a743ad829507ee04a43d7828505560b1c3c247f7810a0a743ad83ed0fee21ec47f87ea827f02a409f8058871f021430a829507ee25e43d7413f810a21744208615027e206414e875b052a0fdc09487af050a08f428a413f810a217442088f1093a0efc49e40a980b2190402c80850c8e210a02fc85d010a190442040598b7a016409f805f161e25ea02fc38f0152017c42d4949801e00443b1405f815204fc02c805f0c761d6448d87e88133107c616405f80be02a44e0809900b104fe09f8059018e277c280881a827f016409f89c9018e21744a487df05361e241d981151469272602f8059027e27242ef885d13be207424e84e9134a165c3cf829b0f1228d61c68be493bf01641a8813e929316f44a449c9818e02142de8949104904fe09f838f80b2031c1c7850110590e3e31d80a8827f02a442d80a900be016406385df138204fc31d87e90c7e0e3c41d49c18bbe267e31d8834827f02a402c80c7078a16f42df84e90c762374189819113fa1e7c1328c2d097e051c0a7841f05be132c3c9819d0ad627bc47a40a980b2031c04288430152140441740a980b20214412805f018e177c05487eb071e2a52054c8f101331274274809880b302a409f86010c1a01644b0c193102d1afe19a883480b302a409f80590c1a18044b086be93231d3c4b8c2930f45258630689b88d7f1eb4097c2930eb1016602c80a9027e1afc09748fb822a2d0a35fc6bf0ba216ec0ab8501096a02d416f829507c2114c2bb46bf8c1a16e614a87a4825f0164054813f0c02017c411812f0c7e20ea02cc0a9027e1834300805f0bbe016441a851f852a1e9a02cc0a9027e1824305860d0c0217442e7805f0a3e274402c84ab0c1a17442dc89c88d27003c0b745b991f6222228fc2ff01d61eb447a81d507c203343a286b917b504fe054805f027e203428f874d053a1a4a28fc63f102616e4407851f0d2718ec40b45b98bbe204431f88130b7212ac31d88170d261f740258397071e283419180c306221ab435282f106ce10b430c4693893a13a446e8313134a063c4fe819313de22bc3de8a0b06d225c20c9c2950f4104fe02f85df027e1a4c0c98335853a1d4a0c9c13f066a1a4c35f80a9032618fc40f46bf853a147c3a84693866a04fc0548693103618fc28f881e8d270cd409f80a900be177c34988270a3e2642349c13f066a02a44b08193832618fc41488d30e261ff43e587e50536140402580c3016e1a4a0c9c5bb062e0fbc189863f10c620a446984650a02030c53c819309661a942a186170d7e25d61d0848092c3017c09f83350a3e0efc4b088fb0fc1258628f83bf07de30cc379825b12c10cd609f80a900be25d419a497b853a1d3a19ac5df053a)) (q (ReplayFast.packedGroup 6 0x2d41e483e11021330e28d856b112e184428f4cc194960c14467800e997f05a411b826f0ad230642ff81ed0f3e070c37b4cbd841a162265dc1db03ba287a65cc121008a121c04b81a696570be45954cb7818e267430b89dc98bf100c2e64b41818e26740ae814d18be0ba450b8b4091ef127447b4cb580b2093c2fd85cc996713bc3fd8920945f0874112898e85f703940858a2f00d627c2179c2fb05e504be4dc812e9963096c0a24caf8022003c656c2d705b60f6a655c1830d530bb435486848b07160c0bf84d4995308940d24ca7829e067a652c07102160a0c2cc4a77808e29da651c52b183132860ab81a2993f074c4428c18981f183c6074c9d8be214cc30c4c9b8d4e1b0264cc2170e3d325e182895c871f14ac2ac8b8f071e277a64ac21700d61eca0ecc1d90b5d1f5e21f87d6981b151430c457b8af63032649c1cb071a07ba60fc79f038a307a648cbdf099126ae27e89aa991f11543f941cd839a0a1a646c02f019d322e1a683590ae5322616f83f116b931361108c4c97e326cc5b48a2714c205e418682a308ca2fc25acc6290c5e07e45ac4c87830a22ea642c6430f212af63038abc99070b8c48380bd019631942804c81877e278a09bc137027609b263fc15715ce2d522a6c5af0b6214442a64c7d805e00ac0824c7b821e037263cc365096131de22981de93ef01ac01a89f7039607aa63ac5d90782240a42ec3df10ba0f72599c557166531ce43484650a0a2ca2638c537101d0bde2b682f696eb02d45ba4c1585fe3052637c163036531b627e886898170b441678c0b0f6131ae2298441129131a620f87f2972705745c94c65884e10841e48c2e98c300f406d4a1b91ce1fa22a8cacb143615443c74c5f818e223c5d44c5d8c32316e2e084b296a7206c3ef8b790ed92b162138b528ac32b142b085511051315e3d385150f1907d60fa865498ab2cbc48145238a46083c2cd4c53883e0672627c3b7079931360a9819e98971d6422688229893043c06c48a7914e1e4220bc41701cd311646180e6987b050c2ed4c398a46091a61ac08f129d30ce54085ef100930be57a84b4985327144654a2f821601c40348a2e86eb173c2318210860f0dd4183455d85ea15724c0c03107b60bce1798980984b085c37b455d8aba132a611c60f13e530562ae84c0982318442ed4c0f8c220bfa606c497099d300e0bc89b2980303340864bf5807600dc1904bf3819a1d8a5f5c30907c52f961ed803105ad2f6e24f8c1489730f6c25c85da97ab03343924bd3807600e42694bcd8d0e1bc24fdc27d01a600bc4fd4abb859e0b5425a87c2895314940a184a89207003c008869687a30ba429c83d083c30d340f041bd8a6206f2362c16512051b0e56b86c28b7b16f43624aa995762aa25e5c57d185119c601b86708d9f17bc3674395870e0e525e0c19518452a661c08a9895eb0b5457a4bbf842e303a0dec5fd03792bbe0ca8aee90f313ac43c448b89ca122a5dec443185d1ae625086b88d67111c3594279895609e2199c3c50665158e2b18bea9773156c608430986ea0c225d8c6b502661e2a367c5f70bf2170c3674bad8a3212a2332c04d0cca0e7a5d5c5671429236600788d888df180c3028a0e826304c42374503859e0b5425842338a0608cc5d5818903652eae2818233177e02225d3cbe10e090f465d383d097330b4416a84ce972f091c4dac3590c1e26d20d0c04d03412e060cc80de860f00b4183422f82da08ba5bfc20f10a904ce22b81328d9f1b3c4a34b7d966e16ea5b1c88701be006c027461d8c3a06724bac0c714b202e462f46c38cc228943618974812307fc268404f87a6121c06f809106c20c6c1d0804f0ccb19943614b6185d627a242fc9e9077a1732120c5150482217a5a9c2e907a52d2e2138393090d2d0652c88509677115c22189de9667127c2614b2f88ae238e2b686228f9318543e488e30e4919c600c80c702ae011402581490ce12c862fc84670c592c6616982cf0f7612fc3914b0f86ca0dac25b4b0d8a56318a548c5d10c22183c54845bb893e16ea57ec3c116a52b7e0658b22959f02f457e4abb870e0e143174ab5845622fa35aca1514961e2a1cac68b0b1a1ad437883950cc12a661b18a9895532bcc5ac862a942f02f450b48e38c0e2a3c221845700d605b4471800e94cf05645334a9995be152a359c43f0d652a4617f83e0861300b41844a698bde2b6c5794a35812628d2533c2eb0969297e0458514865f0be427b832e946b025c2424a3188ce2aea517c2110d3128a641e89090f2927f60c481b08f670b6c3d9422f8abe08bc0f949f584b20a1c13689b18416303249ec457180d240e2b485888d7f0b8c0ab84b50a0225bc2498495145d140617189b11205019660b86b50c51017e25286be80b3016402f85df00ca1cca09fc5d7031604fc28047d788a2277a032c93d0c8227d402f893d00b21ce41598295053a0a6c390871b0e3e18344f787d712f20adc4ef87250a2a1e7c1c6828500ca1cb24fac63b1279277e00780110e49272605385b6938300e454c49bf822a24624afc2950e7124f602f85dd00b21cea02fc05900be1cda478c60b08e618e2244c8a50e0a063c1364435860a0a3e0b684c880bf016431e805f00b209c4321864b086a0a3c1f887390e621cbc3968a2909121c9a147c64b00b21cbc321805904e2) (ReplayFast.packedGroup 6 0x11f632e8a4710fd0cd65ce873281a311f441a833508fa20d4068881100f20a6c3c6851f042e325c37b447f82d2216a23ec07901a2204423f847d0ea60a64547878c88ff17444508cca88fb0344408807914960fd43c682910f4e181c09988971982039403a43f594962ef454782ff17410346068875300f20fd43d382910f1a33645258bbd1256225a1fac3f50ee203443a9847d106a292c303813313de225a23ec02510621fe43e3871119ae195a1fac0d10ea61ed43d38291052a1e3465f8834875b09cc16640d18c6e0a4c3d3829d08fd01e603c83ad10220fd441980b508fa20dc06887710a9a1d4c34a87a7049e0a541328835188602b4547469590222dac31d838d050a20d22a6c0d10ee20eb44088079016a10ac14989410f4e0a7443e447f86a620d2068c3ad01a211f441b83ad07ea20cc408807908fe2dac1a4899e88ff20dc3d38295133d11f61d6881107ea02d4012883114b201e40e988ab08fa2d2c34a847f090e10ac3a9854d104e23b4621877100b202d452c802510621fe43e387110f6a1e9c1278a850e66037c4478a2b12b3023c42648ed8ff21f1c3888a5d120e245c1758b548a9b20d40e987f90f8e12ac1a98a8f0ad215343d38ccb0432093c47e88ec88ff0eb402c807907ea00944188811115611f434a8835169611fc05a8a590ff21f1c3888397073a11e41e98a1705be25643d38a850d1619743538a47104e0bbc36280150ded291e5c98a5c92b320d40e9827706a6209c40887c70e221ccc068899d01d62e4c6334695804a11dc31286150c9d11f623f88ab075a20441fa8833016a00944188a5900f21f1c388811508fa1ccc0908695050a29a45a74695875a204423f847b0e66267408e8a1700f2074c3e38711106a256413b83530542209c5c9869492b31ccc09083ad102201640128831016a11fc23d83d308fa04544558a5900f2074c3fc87c70e221e9c0ce8a85109a28ac2d78367179521f641a8353188511fe45583ad00b2204405a8025106229643fc87c70e222a8443e847f02421cca23fcaf30c522d644a3847f0b5d21f60128831075a204402c8aa1115602d452c80790ff21f1c3888483090a10a4215839d106a1d4c57986290bda17ec2fb8a8f0f4e245c4138c7f10f922ae05a8a470e6522765c98916822f10ac08b4079875a20441fa8025106202d423b87f90f8e1c443c6889d0f4e22ac14d88350c7620dc4ac873300b22964523807914ea315c2c28af31456109c6124c578b5616b423c8c2583ae250253acaa1184901e603c8a74984b2bcc5ac85ac96d703cc60f489d85221e321fac3ad1022009441887c70e221ccc06886430c7a20d441b85ef08520a6c3c683f50fc62f0c4138adb0c3222745d1852b0a5e2f2c5b58a250ee20874520487d8f6a1dc21fac3ad1022190c41a863d07ea09c451b43f5906e17bc0128cc910610eb61d687a710fa20cc14a83f4925b1284477c25b0bb521f639983ad0f4e093c05a8293052a0a443a988350f1a099406686f710fa1dc46218a4b177a0bfc362487d804a093c132814705221e3414a883505261d4c2f18237197e061413788bb036600f428380df00ae0454432c6bb05990eb61d6878d10ca0a6c41a48658e660eb43c680b50c0e188c43e811d0ea6033437b825d0a560aac4f7854510ca225c3b88567029e2774413487d90fa1cca2a2c25d055623ba1d6c3ad0ea602d44828732875b033461240258ff21c44662892d0ee2055c322883505360a743c68753047e0a543d380250fc6320c40883ad0a56334c6618515842e114c22086f7112e01ac64943ad8e223314496877102ae1fe401287e30c8a20d45c7814b096617cc2498b39175e1cca012ccc5125a1dc40ab8645106a0a543d3829d0ea60a6c3c6863f106e17bc2558545075a099405a80250a56154c2b28619112e107c0728c1f020d0096662892d0ee2191441a829d0ea60a6c3c682950f4e085c255854518ae009457f43ad842e1dc40ab84ab0b9212cc29582410a2a00960b980250759336614a883499af031c399492d848a09bc3248645106620d414e829b0ea61e3414a892d0f4e0aac15b87da998b33144134c6f830a31ba662ccc50c8a20d2662c29d05360a543a9878d0f4e085c6628cd580d61bda662c55f047e085c66281f299a71e7c60f81c501ea07ba42fc05910bd334627b88b4999f174414345f38be6108c30c415184420542666c025015d332e3028603112d045e08b8482927310ac49c461d8c2a1872664cb01104d184e1c6808900d2184c57f4cc7906a0a6c14e82950f1a1d4c3d381290892330e10b86f7180301ac60048ef84de23ba61fcc1f021124b6496877105360a7414a878d0ea61e9c10b8c3f1986059c37b4cc380e208dc4768ab503d60ddc3cf8283021130fe308860f112d24b630a854505360a7414a878d0ea61e9c66186110c1e225c6638811194a30fc3cf8147038a24b2663c2170b9e303c2648cc582da1bda61fc29d0ea60a6c3c68ca502521ccc61f881c994b0e341424545832a20d44138c430a8a331441885ed05360a7414a878d0ea61e9c308860f0966186444b85c9083e099405a8ca48a8b209c41a852b0a6e1514418878d053a1d4c14a87a7047e085c308860f112e01c447681ef02e60714141879f18f933164138c430bda174430c8c370966107c16f85c904ca))) (q (q (ReplayFast.packedGroup 6 0x36408a82cd0f0a0864653878881df208c54d8937101a1db4137872f00b2031c06c80db022a03bc04688530b861e8c1558259059a09b441b81a9035a05e442b45c380b21c343f88293150a19da077c7bf0fe2170c07786ce90af16044d984d110ae206a0eec1dd03ae16b243bc98b04d916ce56780cb15e915d6023895282870a540a187a88a37068c0eb81a4857f1ea40a082be86f7071c10b85b2857f20ec1bd801302870a7414d8755042e1e3a0a0c7a906f615d443b86430c0e146c2958013095604f40a08143094a0a1c462850905820afc46981b30362015c28348779052128400945758f520dec28d860710d9146e12e801286f70dec2ba851b023d15d61bd8b87055621dc014802f10fa0d34425857490fb0dec5c382ab051621dc06680e690ef0a2c43e88770bb21f044f18411158d21de14385d110ed212e1c681ea86f714744258607112a2a6c12c82ab02ee0dec56389ef0eaa2e7439a437b8a3a0d341bd856d048e039c066810d059209b244ac451087e2b1a425c51d10760964155884b053a0a6c3aa878f038a1e7c600487d860a0dcc2b7487793c62b1c2b7899b10ed15c606683050066009c2b8838d13ed212e1bb899b158d0a0e24e84e7098d0a06638881283c30db41bb806b01ee0e341bf81f310960714141828103c202223f1c46b10a6120a2f2c6490bca1f8a43cc3ef07d5133611085ac895313342544523899a148a012c8f7004921c6659802482eb05d40124849899a2eb241bc921004920d64388024827f04fc01247fb8ff60092244c489004914f629e8024906721e4012405f80be00921c4c389004920c626689b08917122c01241b5836a00923f7c7ef00491c263848024904f260c012481d97160092408cbbb00491fe64d280248fc728cc01247c7912a00923d3cb8d00491e3648e80248ee32b34012475396f60092399ca4d00491cae52880248e2328ec01246f795d2009231bc9cd0049179e4d78024898b131401245a1919a00922cfc8e50049166e46e802483230644012418f831e0092189c3130049165e2cb80248b2b165401245918b220092252c4a50049062e0c5802489cf139c01244ef89de0092275c4eb004913ce279802489eb13d401244f189e20092274c4e9004913b627680248b2713342cd44e389c60092270c4e10049137626e802489bf137c01244db89b600922c7c5930049147e266859e8947128c012449d893a009228ac4cd0b41141e2668506862b133418a450b90920092272c4e500491096266850a87a310946274353833e023c0d1401f918a007c258433581862c8a17dc353178101e65e6858e804b0bec40880791066009440e8335106a0a743a98129053632943c64335804a191c40e42fb804a20743238cc680f32c14012c73300f2107c01288310ff21f1c38882fb07a20cd4408899d07a6051c12f82df0a2a1d4c2218457112e143c2dd8b41104d145603c82fb07a2241219ac07905f60f4422a851e85f701e420f8835053a0a5414d87530f4e1e3417d83350a560ddc28a88110882225c28e8557071a209c0f5814718b9145603c83350a5620d420f80ff106618f44548836866b01e441a82950f4e0a6c3c6829d0ea611dc28a881101fe20cc31e83350bce27bc22c45e780f220d414d878d053a1d4c14a87a70a2a204407f88330c7a0bec23b834d06e20db44d586f7062a18dc2f385cf0ba213042f28a3e8c6f0b0c160850903e602bc0b6805c8bcf179c4d589f48bcf085c2f386368def085c27d863786d21bda19ac83700f2107c01283351061147e4828752823f0aac08f447d873a08942d843d1817e031c40884550ea50cfe07b8c1e866b2f0c41342fb842e3352068c2cb0f3e05b445f407980f20cd441a83d108fa204203cc3d110220344413807905f61cac25b42fb84c60bea19ac2fb04c600940688831104e0bec29b85f30ff21c4461b8c5d096600742168af5016e1cca17dc3d11022009441880d1066a1d4c41382fb0a6e209c14d829513ba1e343d381471886330c3b8879f183e03d455a42fb906a147c1e8881105f6034419a8753104e01e423e872b067d189e62a855910d511f619a875301a2209c03c8025106214ac29d878d18c621ac665860512550cfe012883100b21fe43e38711171e12dc57b84b102b6170419f8397064616c42d5808f03f628945b2885310990cfe4ab87e285f70f444088059004a20c406883350ea6209c03c87f90e220d741c985390b6216ac0fd833f085a2c3c1b2883502b6310c665878d10d6156444b82fb15fa1e9c31d883714a62134047832307de1f8a19fc0d1104e00944188539072616c42d581fb067e0f4440883350ea601e43fc87110902121c08880930cc21bc42c78627140618641df883511460f841f782df063a1f8a1e8c025106203444138cd708fa109c1e8447d81a2209c012883110b618dc66b887d029a057452c87f90f8e1c4423e8ba9159e2c7223ec3350ea620d40a380d1104e056c3c68c430ee208dc491802500f220c43fc87c70e2212bc25688a10ab2225c17d87a708fa1cca450c3350ea6248c665862288fb01642fd8a8514a6095c23e8a2b024230d243ec0251062296448382e911d9216e21485370a9a098c62e46378c6e1cca34ac167156918de012883101a2209c063854d0a3e20d22a6c4290a6e2eca28fc63b106d) (ReplayFast.packedGroup 6 0x16aa355c383070219fc3944691870a0e1c5f4467f80960c8233cc4070fd9156e29b85aa880f0e141c0842909010d063218800867301fc325880082bf0ce41c18381080e172424884990d2201fc2ad87d9063a0c8400d815f0cf20bc435386cd06820ce41c2838109022abc078843882bf006c16f8339070a0e04240841f08521fb417883bf0d560f8433f80b50e520994025829b02bd156e2ad87ed0cf31a4403f867915ae10a434dcaa31009156e20384910fea123c1c3838105f2156c3fe85af0b5614ac5fb84c90ece08843c1816d02ca1b622adccd10ab6157c402869585361e0a348cad50cf3016420385c11501101e02c81ac842b191461941e38c7e20220d6c383070e133a077c86b165e101a068cc491789024e44e8ae080ff03bc34d8215103e08fc03f81e3053a0a543a787a3042e228c3848c6b18021d8a03fc6950eda06b43ef872f0096037438687f101de1a543b68215172220840d687df0e5e012c03f817f10461d3c2ef881f0c7e20942f788530cee024c4ad80d1103501fe34a876d042a06b43ef872f0096068c620869b03a61efc38688e7017e02dc609867901ba024c120807f024909060498691045106b60f183ef0d2a1db40d6881b04820b7c2dfc157112109060d6881b1142090440d88c50a5603bc34a869b052a0a743d1874f042e16fc0b94241842a2284462852b01de207c0f1869b052a0a743d1874f042e09045f987c491431a540ab876c835b1a6c10a881f0abe078c27b82f903590346077829501a21e8a411c0bf01b506b659381e30d3603bc14e82950e9e06b43d142158b46078c34d80ef0c2a0a7414a874f0f46085c5f98823071a08543b18571871a30043cf8cd30ae207143e08ccf07c1208e34d80ef052a1e8c14e874f03c631ac406c1cb0c1e047a068c1e30d36034463581cb0aae2cdc1c681ec81a3078c34d821717e6325408680d11045078e077897b11421e8c40688250c1a1a6c457893b11421e8c34d880d104a183415789950ec601ac457884b038a072c45880ef0c2a078c47289ef134122c63cf838d117d22be45087a3101a2094306869b055e26543b185bf03ce22ba2dfc69b005e0e340358cd3021a31f40f085be901b22843d1869b11da2034458874f05560e3466982cc901b03bc4bd88a10f46096445087a3101a22dc40f869b0556237441080ef0d2a1db447c8867129215ac40d872f16a623bc58584f091df2374410892511db2374138882091cb1a6c035810d187e008c07280891352252246ec8b701de189430a85e30c9d233608a89c2916f168c45b8b91104122de07789d10d3622c411f874f101a03bc4518af08b7f1a6c0828c930b7d22c614e80ee915713cc434469581de25ec34d823711421e8c34a88ab104209d44be46958d36085c3cf8c1f01ea1a543b148ab81de1a6c10b8237050a20343b1816700d630040f581cb18d5228e34d8cd3183e15942a985be91430a54077489784de0b3244ac0690d75208e34d82170ec51e260e5855703e10e7e1af82ed19360e7a359cb97023d1a6e077829b0f110f5617c8b1307aa0f8210ac74f0a1201a410b8127021a30fc5f989fa81f7127443640ef842a03bc3c4829105321e8c4f7874e81df085407788230f1203ec3b686b30e9e1ed434d46b381d60a4c3d18607188d03ee07d82590d3503ee54d8221029e1cbc50f87df05221e8c30381770c0e0efc1f780e701f621cc435851905e51a6e14887a28a1730c45f342c78ace058c2c4421581de208c34d86b30c8a142c3b6881f058e021440d8937042a22543a740858ad222c40428a8e912b09bc14987a304b20aac43ec837180609b210acbc7104603bc32282c70d361acc285876d046e248c4a4860507822ef4435881b0a56085425882df119e0f6c5f9832d84de06140d881b3065a141c42bc4a511dd085641180ef0d36142c3b68237058e248c4a48bbd103618141e086b3091e1244137818b11de06c40d985db17e62f9419682150f810b1e07788230a160b1c3b6469b8c06215c2ac860310d62642285c50b0d36180c435874f12e2180c42bc1cb023d1a6e3598c630c461e8c302824f12921a6c1328293016a1d3c0388abd02151a6e35986230c0a051c0ab881b05fe22c2285c52b0ad215642b6881b12920bee0ab8b8f09660b7c2e486dd119d0b1e0b381610ec506b610b8bf28237318428540ef901a208c49b8a9b01de046c12781ad116e09920d6c8b70e5e06b441182c70b02215a163c72f00b22a142fd870d0fe218a431582a70ce232a450341ad85221e244118157103615a40a38059150a17ec3868179032e066416382a7035a18a42d7872f129e025450341ad8af2160424e872b03590b1e513862b093a1cac2bc81ad89c613243ef830d125d046e397880d178e208406388230f46181c49b80ef15360aac0bb81ad058e21f408d814702ae053c40d87890ad225e417d81f306f210444a4411b8b02031c02c870d0fe2267413285c50b92172c5138a6109a22a7c62481ff14f60aa446b869b02361b1c21b487d818e016438687bf10ae036406d8045033201044ce826513d203c42e2867910a604920efc37903bd215e2e18789018e239c3ef8857028e055c40d85690e55215e06380db008a036402c870d0fe226740cf826501e208742e288530ced170e1108ca6835b0964155826d02f2)) (q (ReplayFast.packedGroup 6 0x13bc1cf47df84b61bba3ecc46b08ce289429c8678807f089401f81a68f8b15e43dfc49d09d21fe22c8c509050d0e7e25185910316137218dc53b02a608840d384b70b622e1400d831b073d1e9e5bf81ee825704ac04447a38a6e3172364c4390ca61b223c1c2910f411bb6376858c8a9f12742c88bdb0492153c3078529027230c21a8cbdb06a11dc61e0843b10891db60a78b3e8ecf1194355c3bf0d551d8e17686a7035d1d3e32c80848127023433b4087810e024a2d9c0870b65195e04386568e67021c4e0472f810e28ba394c08714e11c360438b588e13021c63246d9810e214236ac087185d1b3e04386ce8da3021c4ba4671810e19c2362c08715e91afe04388d68247021c09145bd810e16f235ec087111d1ad6043884c8d2b021c59c4693810e2d6a339c0870ce50c9e04383268cf3021c5154677810e19da335c08710fd19a60438a928cc3021c570465d810e2a0a1a3c087068d194e04386528cb7021c32d461f810e1b4230ec0870d79180604386608b3f021c4c7458f810e19aa040c0870101101e0438668835f021c48b4085810e1972012c025028e021430286030c0e06bc5058a11049e298c50941af835e021401281470c0e0854203858f09b21c6c063874c8b1f099412787a10e8212262158940880f051c30286070c3a045420384888af711bc3d5448981b21c84237c24f04c9101e16182c908ae065405a8137067203a40b7802b02150e064b588148673115c49541af867206ba1b8c18b106906be2038025126a181430185ed0ba6173c0088a6b1862130427584f9035606bc5638901144d0ce6012833902d6058c1a54339804a051c042876b0c0e1d7c1278a630e390c0e3228734804b190c01283810c0a173c5db853f0992130c17a833907020dc4151853f0b9e18145db84c90606009404287750c0e11bc2444371870214fc2e78605176e13241b8891f0c0e1eac12785ed05260a443ab879103e607c416581bb0212038413d4025870202143028643176e211c01283150c0218142e8821507fa11d41f5446f8592187220dca8514a60e5c18e857b06450e0604389350bba178c30385cf0c8a106c2b3891f0992130c16f82f5042a0e0423782910dfe1e3c3c0839714a62a1418e83230b1e10942c0819512b216ba2c7c4eb0eba15ee0248a0288df1e6c3bd87a9072e11bc23fc3970b0221bc0ed85ae88df13ac3af85c3044205e42cf441b8c0a180c30385cf0022003c50882d7052213242b48a1487030e340f942c788a20f82042c08509e215ea042c6030c0a0bfc30385cf037e0b1c264808507010b1e301860505fe17440df83e1058e106c05a8607028e0994127872111ce1d7a163c6030c0a0bfc2e881bf07c2173c23f846f0ace0b1c264802f0de911fe301860505fe17440df83e10b9e11fc303858f09920e062b383811669163e066816311020a44370457b8c0e0a4c39044f1973a085220dc6030c0a0bfc20d86070ba213c41f08293165913c62e786030c0a0bfc20d80eb09e2323426444f18c06181417f85d10ace187c00780cf07c1106e30186050c0e12ac0df841b0ace2cd42b482910d69106e301860505fe17440df83e10c0e173c264802f08361e6c36f86c51491106e30181bf0fe5101e30286030c0e159c59a856907030a4450a43418a5621ba19cc64508490cc60088692835b0eac19841758832106c2ed415f810e1b5436986af0da20c3c2bd40878682021c0af86410359021e1a08805010e1fb42038175100217743208808835b30cc40441758bc60ce40afc341100a021c33c413b89e217aa043c059010e163c09d86950ffa0fbc2ea83db0bae173c0af86bf09460c4c2768413130a240a09dc58f02761fd41c087fd035a0fbc0ba83130f4e261c179458f8b1e021e04387d88d2b04ec1c087f48b1f04ec3fa83810ffa057c384880909da163c3fc413b810e1f64634813b010e1f6417c815f09d21274260852b0682201430c85ed10d904ee04387d902be168409d86d9010e1f640af85a1068220140b68694835b12440d644138816104c1ed4709868230ca2adc3bf16350e1e274849d11690e061a08805070e0e042ad46bf877e021c0af87d90d570c4c43c43858bba18a21a0c341042a0e1420f8ad6870b2a8c2ee86450ffa2a9429583850c45179631e85e48d370ae46224691810e1afa327c34d18290fd622a83f4825f09dc097448d89f226b223bc4770c9d0ff623b83fc825b11dc096445f88ee117a22dc47708b5116623b8458875f11dc1d7447588ee11d203fc48d00fd04ae095807e88e311c403f443d887a01fa21dc43b00fd0fb61f6807e87e70fcc03f43ab875601fa1d4c3a900fd1116222807e889b113403f444b889601fa1d1c3a300fd1126224807e889f113c03f464d8c9a01fa223c44700fd192e325807e8c83190403f4129825201fa1fcc3f900fd0e161c283870bda180431488088c8f159c39943838626137a10ac64700fd021e043807f00b2191c402869115a9078e0b48024810f01640f18087042a1ff2043c38507022a942958c33150212042f6808683c7078c16f838307020c720f1c6ab0ece057c38487ed03c61fd4275849d1192131c0b186d883c70e1c1c081e30ffa16ac29b869a8e130e0c1c087090fea0b8c18e47098d561d9c0af84eb080e201424e838707021dc426087fd0a56) (ReplayFast.packedGroup 6 0x1d21a6c78701361e54163878b069a202c1ac845510d614ac25984b7091e172416f8265016a1f044364359858e1cfc149877b04b20d64311852b0966123c436435984b20a1c228843f142a1494436434d84de1e2c16385a317c221f42ec82590dc21dec149873f08aa033443587c113c600b42b9810b06b203a2163c5d3069a00943c582c7101609bc43e42c78c06181450a84510b9e17442e988730ef6093c012829304ca1cfc05a82c70aef0f84184890e869b2f741a6875d0f261dec308860f142a0a7439f8453106a02d42bb871e906b174454883e10f160b7c29b8b8e8aef0d343ae8793053a1cfc3bd841d8c22183c50a845311d610721a6c79317ba0d343bd409b8136211c3da863b106a1cfa04dc09b108a1dec31d87930aee28544f789508aef026c3c3863f108a15dc3bd8259077e27cc405878b0f1e1d7429b8b8f0f460d94320884990921c7a423c8450ef5026e423877b0c761e4c04d834d8f6a254204dc7870c761e4c31f878f0c820d741a7834d0eba0a7439f845301360efc42482ff0fe60f8447f878090931d7437f878b101613be29b84ee908f0a5431d8792908b18ec5ee4835853a1e4a410cbdd0ef51fd63278a148fdb05e44d3818a8f230fb45ae44d3861e0806267820109a51a56179844507b508061008180858f1744301860505e60b1c50a455589421fd227dc787014603fc3c9841f09f61cfc2218457089e28542aa871e8adf119c2fc8a31182e02543f181228aab285c287877d0dfe031c4ce8a5907a6051c16f85bb0f162b145c981ae89f71e1c27d850b973a1c7a27dc0a301fe08543c94413862611d443141cf85be264a09dc3fb0275028e051878f190a1e4c0e7871f0f22104c3c384290c7a09c43ca8295018e0a743d5873f0f6a1d745e1878b146e1076473878088271e44051878f190a1e4c14e863d04e21cfc3ca841d17861e2c20984fb16dd10760e7871f01461e3c6428793053a1cfc14a87ab0f6a1d741e286ff083e10b430b841d0f16202c277cbaf07d212cc25b814b0ca2172419a441d990a1e4c14e873f0fe6104e3c882710c7a073c20e831507e20efc4348b2908ea0d6420a8413130e217418584b8883b09c4273886887d314dc5d7814b171e29742f9869484d30a4c3bd42398aaa2eaa0e7cb030f2106160cb85ac814719243c8409b8e3e015614d873880431dd404d8055004206241378645047220fa010c7750042026c02a81cf102a062413783e9107e107405182cd077e2e9c3ba805503121e7c3ab802101360614277825904d113be0b3826f0fda02741b78bf90c3621242ed441d83120fa441f826f01461f6c20e82590c0e1aca20ec3190f210fa613782398d120aac11c432b859a11dc095426b852a0b3415587aa839f09ac0e7883f031209bc11cc29d059a1e7c3ab41cf8e6e031c0c2818904de08e43d582ab04b2181c3ed8215059a022408f82890eae0274215823b039e0cac5fc81f3095205d417b432b828e250211dc2ab04b226d211cc18503121c1413b82910f221e7453240558eea008402a823b04720aac4b2405584b21eac1488775013609bc12d88a50a16008412c87ab17c6015419585d7118e13243c8856910410cae28386451041015645282590f5601540d88167149d08ee137826c84731914051c2ab0f56028c41c420f85561a22051c2a3056628e4420409b84e61dd2019c03317cd020e13786bb04e625a2010c7750476008441a8790804309bc0c5823701061aec41b88a502ce06c401081f304de020c35d8837114a08dc0c58167036213bc19583f70f5620841378837114a08dc0c5816703620084011803d0bae2f8427784eb105613d43f383f70ab20bdc0f588cf03a2083c40a84e305c60c3418f40838b4613bc275823704de062c04189ed114a09b415987050472058425286eb0146026c053859d09c60f9c1f483e503e615bc17b861b0c4205d420e456f8ade11dc1bb807e89df08dc137818b17b108ee3ba818b107213bc422823b04de2f62422c7910eea20d61fb83188cdf2b3c38444178c1a0ae412c82870512105c337422b845627f2337c5230c7219bc30488e8904b170426848238c9a20e240fc81f0f65208614a883e87ab13fc1ea481f82d60c14648481b86ce0d8c18e480d87f20c2206bc0d70c3920261c6878e8f131c8438d8c9917a91a6635781ae8b330914166451b857e188a04ac483012a1202270c57909c108a60d2851b045115c62fd85dd0c5a119c315857914a61bec3a18a2703162a142be8aa914060e5440e8b570e8d024e06c809301b50fde137818b17f50dfe30a8295053a0fdc3d781e10eb50dbe11e806703e50ab60e58557093e1e240f684c9047a01ca0f2c1970b61078640681e1071a07945b582ad180e18440728c3f00d201ac4f88698855b085c03886ef005e0dfc01181f3038a0dbc057808883cb07841c68217177e307c0948cd30f3e03d439d80e5038a0ab445886ef180e16640b6856d107a20bc4218571101220620f0c1e106ee27bc60341e183c20e3440d41e18556078414581e5103d078607281e1180d207e1c68cd3103d078610b81e10ddd207e10b8105005e1bba40dc217156e07ca402c429018e2012404c429018e14dc402c947132d05660ac8a1c9003011465447fd888624f23fac4ff11251fc65258c068fdb1aec4c68088873f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eba20cc0b508320a440ad89dd0a762e2220cc0b50c0e21ac295815b13b90eee0ad84b6869b0e6c2d842c7852200aa134c6bd04d109ce52c86d884d3031c60e41cd8c1e09740e6425f84c602dc62e84b3085a1b12125c11d123108e61df83ed07b908d61fc8770840f04642344137993a18642a1861c814703c406c4097894209742ed40758b5a025c2d5402b8efa1bfc03a802b04de1d7438f80c7026e1e4c1e880a30172089c0d7852f0f1e19341048147040e202a113c4331555081e37f877d00ea00ac137875d0e3e04dc3c980a3017214ac02c80c70a5e17c428985110f1e193431f8a23183610a43ca82df0fc618ac26580850122139205cc617133a02e460940a3814601d4015871f018e016409b879307a20f1427d826f0eba2f0413b877d0dfe2ecc21984290c9a19043c78795033217bc56484bb0afa16140d7868303520816128825f13d2060c50e41a980b209940a48c130936273a09bc02b00ea0f1427d826f0eba028c5e0825904ee016438f80c70dfe085431d86450c0e1e543c78177026e2b243c58623047227bc20c86370e7e160421589470d6d04de015826f0eba028c03a83c509f62c345e0409f828e2a32015c71f03521dec5fd8179013e081409b802b0f02051c03a86e1157e1d740c5816b145a1e2a102c2ab0ef606a604f81470e3e01d40b8c24f14c500ae015871e827b009431b402b83520654102802b013e051c03a8171018e08243c98025027906a6102809f0056051c03a875d14c609342e5826d147a06a40c487db0e7d081616182b30f2a0aac3bd85fb05460b1c15580a300ea0f14041875d09f62bba015c207013e04dc370802b005e01d41e282150f2613ec14e873f040a043204fc227013e0acc155877b0d76022c15182350c8a2f7211ac7950bf6028c2ee80750efa1bfc3c78a27049e18b43158a8514a6119c2bc8af3010a167c2138b4b0cf6285c4b18265158a304c3c583710eb9089e04f820785561dec10a8bdc813f04f42e9826d046a027c39f88db04d1027e09e85d304da08d410282cd040e01d41e284fb02f20eb43ae8227016a043404f8088846b149c12342278432065403a80590bda173c3be86ff1582067c4058149004a1e4c14a83d1176a1dec326864105161e3c3ca80e115b62a3435b825f0afa2a1c36c420580ea04544e1871e827b04f439f82930ef609643598bfa827b01d41e2877d0dfe04f43bd825902ee047c070820b059a086413982050eba089c11a824b0f2613ec3c7809f021a02d41e886570c821e542f78adb04da05e4123819f1582143c0a481af0db227a45434227827a1dec12c820b059a09cc3ae821913de01d41e284fb176224a45bb420b823e09643cf820b129504f614a827700ea0f1427d871f018e036408a83ad1195026e08a894e80eb1e1c04d8075027a1e043ca82ab0ef62f7411386450f1d089e15182ab0ef62f742fd8059144e085415182ab0ef617ec315857d0c5a2a1435d808b0efa1bfc5298a2508ce280c203881b0d1a19e41138a0d0e3d04f63ca82ab0ef617ec12782a3069a04f45138bdd0776202c14982650e7e02d44ab43bb80b21f14315434d8f2a0aac3bd85fb0546020c163ca27027b1e3c32282950f25020e0c584f5010501d603a878f027a19143c9413d827a0a7439f87b508b904f6163809b0f2a01d43c787870eba04f43c5880b053a0a5439f877b13de0d341dd87810c9a104e1f78412877714cc2a185ef00b21df437f864d0c2e1f8c38f804b143e32e40d181f7144a1afc4b3434d8f0e026c03a8795058e04f4405875d0f160d342858780869b124429985430f1e026c3ca85ef00b21df437f83170c2e193438f8cb90fc61b0c2c58672827b1e3c295875d0c2a0d3420e83bb09ee0be466884cb027a05bc59e83ef16210eee255852b0bde01643be86ff0f020c541df871f009614943a786610a920ffc37382950ef6142c611814702aa304c17f89e907762824264474f86ce0d8c1914525877e17bc02c85130a221344315862902fa05fc089846507d60fb44738a77018602dc3a7450b8efa1bfc38f804b143e068c0be817f11ce037406180b70cb2090220ec49d09ca130414a877b181e21b2163c09b0f2a17bc30a80750f0e2f7414e877b0e7e186412c8867083e0b1c12c88670f6a1d745a6878b083a0efc496818711721b8220eca91016a107438f42c781361e542f786190c2a01645ee877b0f1e1e1c3be86ff07ee1d74292878b1016142c0a58b0f096618a42e4849308020994163861c8a4b139424e854f0fe9142e3ae877d0dfe1e2c405814b09662be42e484930b1a099437882c781661c7a03ac09b0f2a01643c380750f260b1c3c58537052a22a43bd841f09760fdc3ae880b09662e3c58785c905be099405a83e310920fb225dc5ef0dfe0d665eb858114c2044c1ac42c7813601d43c98787069a0b1a1acc6b70b5a16ac0fc8097812e1ad21a6c25910410b1e3ca82c7053a1cfc1df892d13e61b8418280cd052a0f8463b877a833317bc02c82950d6d01d63c3809b069a0efc3ca82c700ea051c49686e1060a06642eb825909921dec11c8293119e033439f419980b2176c31b848f0b0213440bc826d04de1d7438f819904c6036a03ac2c700ea1cfc285821480eb12ac22a886b02662ec41e089ef0ef6093c13280b507c2330425d8b1502ea) (ReplayFast.packedGroup 6 0xc0c39084ab0e3a093c081829304ca1c6c05a845509f60d02181c4ab0c0e0aac12c817712f21f5c471862c81f705a438e82150e4e03ec398838f0e42181c155825902ee0c0c1cb8419005625e43eb8c6311c614ac316c9df02ea123c08184b2871f0f143ae82770e4e03ec39881690e3a093c081829304ca1c6c05a83410c0a0ce45094341965e0e3c43540fb804a03ec3908291005615a4435859281f7009412c80fb004a096431d873b042a0c0c1df8c230fae0d043114169848e1c841e2862d0e6205a43aec0490b2505a601281690ad208dc54787cd03da1f5c0e487248c5b0c0c12387210c761cec2fd8215032a016437c872314a62a14148802b0b2611543ae82a30d7618b4315808b0afa1ad43ec475d846e09bc5f0887d059a2f543e0879f0e4a30c4013822a8b270a4c38d413f810604fa117c8c306aa164c0448067045d1cfe547802a8a7b0efc29e455f8abe00aa2e0c9f10bb5111e223862283f716c40fd85aa8b07177c49844cf8b020e5c1c9845d092e18a42e085f7099e187c59244978b020e5c1ce839308d619cc24b8a251566160a016c16d099200b45fc471f819a1bca19fc217067e049c3cf8c1f16d6071407a884b18621f041f085d10b211c364cb838d0a56334c142469587f21a5443d444b887a112a37fc649102505960b2802a8dc3004400782d8894b129416e46c382d200aa359c6490e691a7e14e871b0d2f1ed4346c295086114162828868889f0d2c1aa84588897113c2258c4a889f23d42278a0e8cf71a2c2d541bd892e06f2330c5df104904fe09f883686e30dc40c5813f10ed18be0fc80910b5a13a44c9461d8c3a1a7c154410f8a7214b42ee839700960c8c2578a1f0b4e30ac1128b650c5e043c38645fd8846309c2f945f18bde17742c2862b03f216ba2c5c42d15b115261f685488aef305c04a858e8ae712640be8b9e8ae326ec015428f851e00aa0dac18b0369155628b84da847f08fc0154549877e26f2298c095182e1b0a293c5d90ba20f0c14389950d2e072c1b4800e80af015c3ab82950a4b190c3ac4057825e015c3a842c78f9e196202bc26f052200ac11b863b042a1d6c29282cd0a4e015c163452784de062c5f086f513da04b2292c2a30d76022c2b842c7936605e40d98be302c21bd202bc64500ae149416387548a4b015c27f8025042a0c9c1378a3905460a440158237151e1494166841f137e1d1a02bc215064e1784529864504de015c414870f0ea2160451c8a8505462f8437982910a0f06540158075046e328a02bc5e30c8a141c18b824f042a0c9c2f085fb14fe091c0ca82910056149c3aa823704de14c415886bb0f3a015c64380128a6308dc13782cd17c21e7c00981891181149e2f0849117a6294c2c08a8516d2117403a830f0d5e1ca2196c29317350c9e322863b048e1ebc19382930eb50c9e31d883d00b2091c3d7824f0faa1c6439d8215032a0b1c417852709220cd42898265028e0534196881914b209a456285bd0b9a0c9c2fe8687035e2bac10042c7858e1496012826f046e05a42b48a8f17f204042ff432d8c7620bc11b89230c861154292852b0c3612c407782df07820f6c467832d019a1bba292c4550c4630642e8889f09f62fb2289c0b5018e098c40c83f508aa20bc46288910a5612a616f8c20848f09bc12c82ab0c0e047c13684a90a26091c24f85248953181c08f83f709521492293ca29105d149612c860702ee082c28ec17501cd144e5478259055605dc105899b01cd142e1f68862897714d42a3861e883b10742434181800e060222ec46716a11076200848483af076c0eb88c4839f10841e541a787960ee41db86d88123080c04840b383fe0602054c4290412051c5d981cf183501260598455009200ac05481a7004a292c099845d083a330417f83c1125a1eca22ec0cd0dbe004414889ef0f35069e3f0863b0fd619143f2815b0a7623140d38765052211743cd40a9815202cc25d895689f71744301860505e60f8225dc02b191e12ec30386030c0a0a4450844bb8c8a033443585730a320d5c12d886c8943058c2aa40a9815202ca24dc3fb130102ce5688049016600aa0d3c2210a76069c18d40b38166203c484863b1032085429d849b0ed608840d3c153189a052c2d685b1034e12dc2c28393003632aa24dc2910f421176303820a81671f74059802508b911a62a085aa88bb082c3c140b38c76206405985790b021efa059c76b044216b42d780250a56188c20f86430ed618ec40c8215073a150429888150442177438587bb0e5a053c0cf81790b36309c0be817f0c3a1a4c34580b318911066110853b0b61050610d8a9c8093050401584190ed6053c38587bb0c76191410a8819102608841cb8291034e29042d887a100922be42be852b0a82181c5128bfd0c45106610a863b0c8a206420c8812841709bc105843385560eb220cc29108fe0fdc3d0414188aa0c5c0a0841910d6174430380250c0a15da20cc455190210646608a4b083a0bfc3d983c10c3624b220ec4551982292c467880307c110663228c8b08aa15cc4ae851d062e186c22a83090216047c0744141819a00ac0a082dd05222204303825910d9050631d821500561064148843310d614ac322841d028110ce3038432883b0e5c2d8822104b6107443784a5077e21b44398433804a1e9220ec7790a8a)) (q (ReplayFast.packedGroup 6 0x1c360ab80590df61d0c3f18771035e1b643a489e90e191dc65908467182e1afa3aeca3501011c360bd813482230594088470985b60fb45f246eb848a09bc08d46b986fe210a067c37f0c8a210a014c029019d14a64b985b6894f196408c8084879b013c3b941c9894e072429443b989f22f6a05dc3b901760f321b9c21f0991069e52e84b7120e12d429c8709092a069a091c37306ee0f6a015c123005508be117802a805b00b401541d38e1a00aa024c1d30091149e293802a845708ac01545138a2600aa0f0c1e100551a960e98bdc855b0ab401546978f4e00aa21ac43500550dbe1b7802a86f70dec01540ef81de00aa19cc33900550cc60e9833083c7078c0154691906600aa262c4c500550fd61fa802a8c4f189c015467b95e200aa245c48b005519d6600802a8cdf248c0154663935600aa316cc87005507ae0f5802a8c272ad401542f785ee00aa2ffcb3300551236246802a8b873064015459383a630e22b7cc5900550da61b4802a8ac7158c015420d841a00aa1adc35b005515b64f2802a8ad72654015456993da00aa2b2c6b9005515662ff802a80a301440154557966e00aa2a9c7850055150657f802a8a0f1edc015438d871a00aa230c461005514064f3802a850b0a1401544fb92da00aa204c97900550ade15b802a87cf22ec0154395913600aa034c0690055019e033802a83d307a401541c3838600aa116c22d0055072e0e5802a83930724015438f8ab200aa1b8c5570055079e0f3802a80d701ac01541c7838e00aa11bc237005505be0e9816e867b215401541f183e200aa0f7c1ef005501c6038802a80df01bc01543038ad600aa15ac56d005507b60f6802a83e707cc01542978aa600aa11ec5650055087e2b4802a82cf059c015416182c200aa0b6c16d0055085e11e802a8417011410f404f809e1d541a082470f52013c149875483d7129c375404f809e20ec0f582470f5107ae1278735009e20ec1378291005622140f58265016a031c4098455041604543cf8189077e0f8406e803d036222ec61841eb8e6a013c41d8291110a00ac13b826f028e098c4e282cd0bfe1aec158861b159601a430981eb04b60f0c61e420b8056221416688950219013e0278813053600ac10b89c6809f0c0c41c804f0c2a11dc094834884130a443d4404f809e1ea4306820a809f18ec41d8297009e09bc44282b30599013e39a8195022a0dc441d879f02520ad400c881305360cf200cc0c7041210a44a78019009d0cf6137833d138d0dc63128a94842f09dc15f8217193e004a1a4c29b067f0d240154303867e0c0c1a0c29d10750c0e2f18302867f1d5434b8bce867b00ac442833f05990c0e3218838838b071401540ed83d600aa071c04d0e7102c61db84670bf20cf42ee86290b0a10243f1857714b2073c5d18095090602143528675003a03b405886591562038a163c5dd0b0218a2111c3b708ce17e42ee86290b0a102459087e314b2073c04a86bf010a007405882c683b317dc56e41bd8286004a091c5570ad62b1a088ccbd0055040e3f487f3102d03ee295856901f616b2040c08115c503ee110802a809b085437c872300b203ec39686450e6a013413782470e42040c088863b0e7617ec5428a5306e21cc409182a30d762c84045865d0b1d048e02c826f06e21cc437c8be10fde1c9c39282e30a02005433789068223013419386450e6a085402682470e4209bc02c86f90e4617ec5428a530b0228e4530845d05462f843928111037a1a2c33d85af0a82088c5124111848e1c8437c81d882070134123872104de0854322873501f61cb402c86f90e46040c0888a8514a6160451c845d05462f84392812303b3141c2c94123837a1a2c0ec867a82231cb41938103848e1c8410a8ac30bf6062c0a3826f00b20dc4398815b005608dc0d981b109ea00f45368726809b0854322873501f61cb402c86f90e461c740268147020600940aa814f029200ac2b4863b151e1cec20f8a1718261954356808d093a1cac264872705be0e5c5af408d8b02133c5b985af0902121c11281110109013632287350e3a03ec3968215009a0234015822100b21be439185c3052205e43908259024629042d787270b3618ec267873a8247009432287350af218ec39d85810c6e0f9c2f3408d804a016410a871d0df21c8c31d8a8f0e76107c1a0871b0ade0c0c3e485810afa16143908a53072a121c091808d14310d0606489408607085431d873b08ba0094547841f0df21c8c38d87c916761c842878a8514a61a2c2d78487044a048a026c04d158506861108b44809b085407d86450e6a0c0c303817701c21cc4396871d0e46102432e86630d0201340158a0108320884489853b073a16b425b814b0b0a0bac0c181a0809b0c0c39880fb0c8a1cd4396871d009a045e0658ae6809b085438e87230df21a440e9860702ee0384204865d04ee297430a811714be198c026858f18a2256a08bc46b1542045c06b43038e621c8407d872d0c8a1cd402c821514ba1c7437c87230d22093c149826515be02f41e3870907960ba456183cb0bf615bc33440fb878a03ec024871b053200aa0b4c625082503ee07d830302d21cc2181c02505f22a3c5be87d682d305a407d84ab02060c0c29583410e420aac4bc87d718c50d06127829304ca1c6c05a845509f621aa181c16901f6) (ReplayFast.packedGroup 6 0x14ac039863b0eb6085411084cd0b6216041cb86370e8e27c42d0802f19810286039829104761d02047c741052201ce1c6800d0eb2087c046874d004a1cfc25e849f086a15b437a400d801a1d5402c80730c99003630a812f014214ac013808f0b460a6c02c80730c2a19043ad8bd70546039c0dc840906a602343a681df0dea00a400640e78d8608dc13781ed038a0caa050c277011e0a6c02c80730df619043ad85ef06b1023e4db829b011e02343a682050bb20f04117837b100d023e02c8073011a1d344db860f0c22303c50784450f2101ce046874d09560a6c0d487470aaa26dc15680e70e7a01cc2af8303141e0f0430880a1011e1a4424e83050b8102860d48747053601cc2af87550a560e5c2d585790aaa26dc1568303141e0abc4784073853626dc073873d046e15540d487470c2a02343a684ab03be078c0f981ed038a06940398523011e1834157881f06f2275c22f408f8eaa0e5c0138757011a1d0c37d875b0bde22cc2fe82c70b0217c42c5852f0b5e289438d81af0242023c353804305e2250a039c23703e6123427c80730986028431f8528834b0a6c073873d046e15544db808d0e9a077c2b786f481cf06940d48747053626dc295855f0eaa088c437875b055e039a111c29b136e1554046874d055a0c0c50786110782081624e88ac825f04bc3a041a5834a26e20efc589038e09746078591042e07b20d2c55503521d1c14d871b009602343a682ad032a077c0bc81a5043207cc0f68029038e003437a41df84b202343a682ad032a081400686f5038e2262006c2590556003421a830506de173c2ea83e103be2752102c8ff0e3506a60d48295040a02d420f829b04461d041e5875b0bde1f8c0dc808d0e9a0a6c11183870e360be437d84c90996123c27b84ff0eaa1cf45eb8581144618bc35f43cb8c1a0abc2b586f5005200bc1a9c38d03e5088e046874d0a56157c1818371141e06a420f840b0822103c111422f811a1d342ea83c102221bd421a830306e2283a102c29b011a1d3430a82f907de0812111c8a90c321d6c2fa8741055e0a2c31c81e70a461682102c3df16220f0422f8111060610d41a540e78812096430682b70ad60a2411780e6835302343f9874c8333157c3c640a98bba2a12046c35304461d6405483cb0eb617bc56d808d0e861bec39e871b018e0f4420d81af0d0602e4564819903521614102441b8a5e15f40cc41a9835206ba1e5c2230eb202a404687430df61c6c06386410852195c60d854d17660a6c39e82df0ea214ac26240198032045414240a981521cf41a9c08d07ee1d0411182950eb1095e0e2808881531d541118759011a095c272871b018e02a43264257832a088c3ac87510f721c6c12ac0c71592185c4a042238a4a088c046860702ee096412a849d0a390956111808d07ee1cf438d80c704ee18543a186fb0ea21ee40628a63159227a429d8c66844714943a08215011a088c39e826f00ae04fe09f81b48447023431d80270eae1d6c2ee82230ea2009424e82910e7e087c12a88570dea05b4264872b05be106c3a34255883e023424e83b5081a0f2c16f8111099205b437a4223804e1d5c2ee8a53150a17ec3a186fb02ae088c32e8254844710841114255811a1bec340858f06a6060c53e825504c9023604687590536095c0138757011a1d642b9833e84af1c6c046875904ae17bc39e87430df6031c1e885b50eaa16040cc852f15b602e40d745b5818e009c3ab808d0eb2271433d425784ae1d043ad860d04b2047c0bb869b0c7e148a12bc12f011b095c3a08291011a1cf412b8741046e18ec322875b0eaa17ec51382a304de0b342b9c8cd0e350236013808d0ead095e0138757048e1cf4046c257004a177c3a186fb0c8a18ec10a87550eb6160407d8623083e285c046871b1826267212bc2570a4b19143aa44ef8a960d1c37442578ea2124401387570bbe1d0c37d863b042a1d6c2c0845d09de1d0402b85fb0e7a095c267857314ce196439488b289df009c3ab8751042a18ec3ad87430df60c940cd871a864b091c39e419b8bbe16044d984cf08ba05fc2d788b3044a066c29685390d2631ec33540278a4a18f438d86490eaa009c39e875b064a1d4427785ef0a6e1ee413886fb0c96265c3a6813b07d21d1a192c32509df009c14a874113b60aac12c883111b50c9613880270e7a19243aa84e70ea61554141871b09de192c1868325141a1d1a2aac29b037305b40b286f482c709945c788590c31009e13a80270c921d5402b87410ea20aac12c863d10fa1d6a013c64b0a4a13f413a81630aaa1d3414d8237037218f43ad89eb0a56198c43a80270de9155613a8c6c89df12743a985e50aaa1c420b1c16302d61bd21ccc399157e287c0fb8080840701643f184ef1642119c22e8203012a1afa277c1af13d201643f1861f0aee021c4ce87d280a31c344dc829b052e0a7411e8a0f0c2215ac1ff855f0ea214ac38d86fb056e0d540958089002a13bc39e826f0b6a0142386c9b905360a5c14e823d141e18442b583ff0abe1d44295871b0df608fc166864d04de0d5439e801509df097c5644173869e12f422283c506ee0de420f835d0df630342778755047e05cc0f944ef82ae13ba0b9c41f069e12f42228c0d02ae0a545d7819509560d7411f8461037604e464e8cb902e60054386863f0eb5))) (q (q (ReplayFast.packedGroup 6 0x3022292c3ed0985148e31186030679147e2b587448a3b03fc50542dd801e1b8400882dd09c5145620b841310f5144e07281768a0b2e7402644f584de091443841c38782070a278c071067913b6034810889c318c4132401d80d208ea00bc01d002e250a267c0cd05b50a360e3837b01ca0a32261c3bf096f048c2ad4499849e125e36e8932891f031c3688940813f2ecc04f894088b70394083410580e207ca075c0eb08b50036082800c82130424006410b82160032083c10700191136226800c887b10f4006406980d20032080c101001901ae035800c819b033400640f381e60032093c1270019115622a800c80e301c4006406d80da0032229c4530019115e22b800c81cb039400640f781ee003207cc0f9001903d607a800c88ef189423b44758c4a11d2242c6250a3d11ce312851488bf18942ce40298c8200a2225c59500510aee15d8028857b0af401444498b2e00a2159c2b30051110e3198028888318fc01444218c7600a220dc63d0051105e30580288827182401444118c1a00a20b1c15702c5103e3f185768817171c2de4093948a024a1facbd30ce50f7e2f084ce87a3178424b401f8922007a0a9c2dd02a500b610f802c879713942a743c38bbe13420efc16503bd0ede1678762839f0edc0e743bb8a760eea1d4c23f101101e60b2807886f709741bd437f8c922352111c4ab04450de627b855c8057157c0154373809e234a1b2c7e70c921f92086c10d00190d8e14887ac86b31acc39b42b9857200a21a9c34f0c9d0ce652c8265120e2d840d7433789321342197c47300510ae615c840886570ae4014432786be0d8c25b43258ca212d2124c23507f20be41d484f7077e0cbc12481b90dc10bc602c85f5049e29fa157c3ef09da1aac1898465090a03741c88336855b00dc01c81a2821b11243c840518fc20e5c2d1873100b2065438782470c761e941968029055a093c5428a53001a0a3c1328237028e19bc178852b0c42186c4378051055e215c407871f02190bc611b826f0ab2170c2a0879f00b608aa028c0a100a10abe2e88623071e0f0c43d42ad8fc220a41478247065a003405a88e1021b115408685d90ba20f04313410d84de0f8416f83091286043401e82c30f3e2f84618822a851f0a4412387a484d72e7439841d38bde0a740e940b1884202c20e9c1d3001908ee086800c845f0a7400689ef0d11088e2b08bb91075081610a883a83c70e3414241e18886003209fc13f0019070e12c8c10837f110400641b9888a23420dac19109b906ae11b82cc83530bf414741a593de00320c6c26d032202220b9c2e305d20bac334415385ae051c0ab83730de504fe075844a826708dc0b380ec825f059c309412d8eea04a632483cc81df142414540e9877e2caa073c2f9046a0442067cc170dd90246048811300e902b6135829b071902ae2828b28814304845c2894e813b009439f40498532012400640298d7200a43bc809d048e09bc3d780a1031613d4041829104da08dc3fd409d813a20bc3f580290ef21f5438c80a1048e09bc39d87af019e093c14883cd046e0cb4134800d10320efc0558603113e181419c8c06815700a43bc818b01de215c3778033019a233a04ec09d014300a41938778813b00a43bc826f0369023e137813e811b11240064079831a070c44c402980f20034046884106fe210c04788190e76031c04e802903c21ebc577824f083e1ff453183d3028e055c16f85bb105d00a603c837f10860034322883d011e2064056814f00520a444ce882f0f5e107c09989ef0fe1027603c837f1086003404788cd1031023e1e28455009207843d7824f0e7602741fa808f105e1e7c16482c302ae0efc13283e10a260b7c0c88b8f04da14ac2e9886a813b02d444f82650e7e24fa047c4550cea1f7c39d81e10f5e093c1fa8107105e055c132851301d212940ba408d8c861ae203cc29d108613c439d4073920a085202bc129001900a6110853b02a623142d680278a76054c6268af915f6052c03c8182801b01cc3ac82150c761d6c312871b011a1d3400680570f721cf401387570ea200a43aa87430df6066c04787470a1a2afc5068397021e05e418684e10b55023e1df83ef0d56104c20589d880e7003402b87b90e7a1d440148755011a1d0c37d8b0b0a6e30dc3d1814b09660d942e48265003a1c6c5d7806f8caa19443408abf143e08740c1405780521d5400680570e820aac0148755001a015c3a08751004e0fdc12c826f048e242413682370312105c19540518d6a16c2014c0a1047e18fc039808f0e8200a439e806f0c9a0fdc13784090b322fec0c4812d0a2a0274055805103e606ac2db406f811e0aac3a04029801a1d440ab80a1047e02343a6871b025e039c03789d902e60f8405a89dd0a5600a40f94173801a1d445d78157011e1d0415580a1047e18fc3ad80730bde168c046874d0e861bec16f84b5171e01442e484930a86185c0f9833504062032037c0a1011e1d041558409047e02343a685d1078215ac50786f5047a01bc0f940e78142023c3a082ab011a1d3464680e718622572097c0a1011e1d04155840904b218fc3ad80730bde00343a8808d0e9a266c0b98a0e81cf071c4e540a1853601ca047c29500e719143ac400d811e00343ac8325011a1d34050800d0eb200940df86230ace283c1e084ab1346) (ReplayFast.packedGroup 6 0xa340e5821700d2049c1a5828506da1cb43c4823a851306fc563428788361cda126c32b047a0b320e5c289050e03940e589de847b0cac093823c82f7049c1464177852a1e2201ac421006a156c01440358a2a178c02883d70842009c0148739006a06540ab817704ca02d41268441107605ec18b8abf128a2834286817905be0c3422184df097a2f7a0bdc15700b229741328335175e1f4438b83c514f205ec0cf81a301aa0bcc1768495029612d42d4841d076d0bce1c98b0f090d0bb60ab8a5d0ca21b645c785a9083905ee3f487d10e2e0f140bc82ed02f61964179834f065d0bb652e8a9d092a052c25a8539076e0bb43518407040e101462f42f3897a1f4410e8af90b5e16b41c8852b0e520ffc17988f5066f01c41be424d8e7201640bb8335175e055c3e88717078a23144488367088220ec52e824d0ca2195436c8abf143e0e5c0bf8225083a04642c7424d82fa0cdc2d3819e82ef093412787ad051a049c0bb403588421ce40138777046e0acc1378be1051e045409380890312036406e8745016a00f401a41f5897a1f4438b81150242046411d858f00d607d2221c4a308961372197c6ab0626110c19784e3094623d2064c15701910f5e013802900a2108438b87d1102e110441d8739018e0f5c3bb82b3138a0a3a2aec2eb0a4b093c4f48c668a33078450545158836108441f448994de20fa013c29908420144244851505361104013883a8a2b108414d87770d4a03cc3d644d5940220ea244c05108421222079c32b04de03ca244c90908c30a6c139c441107502ee21580c1017609ca22dc29b0eed048e17181cf160e109c091403380661f0218ec2e3072e073c4a1831d008e0c4450186af0e5207ea22cc2eb02ba22421eec25f13b900d60358167006600d212ec2b504b90f5e0ab899d018e2974213833886b70cac1ad40c9819212221adc0e505110ca60728a048597231402842bd81a608ea15dc79909d90a5e20882e6851b0aec044426b83120af212ec38f14d5090e10a8738847b118404441638b920fb40b1412385c630742d984b081df10442c4405180a220b414e80ee81ef09bc155828f129a04aa079c94d0112049c12182cc81df03bc028829b105903be028882d0b720f7422c826b00a203bc16182cb024e02240e2828b01ca03dc07a80f309aa0d6c499847681df0f7422c826b00a2048c23b823f052e0334379825d038e0a3430880ef047a01c40f7429788b2158407781bf08b503be11f887b0c1e072c14b837b03de0f5c03480ee824711640918329037e114c43d827f8c1e072c08f412388b209740e3828d0ba21844307887b00e2114c13f838d059a07bc2f4812289ab04bc27d86f287bb1164028882d07ba0b0c1658127011216e4230c4110ad6071415d828b01ee03d407987c1186203b21eec051105a16e422c8411065615ac1ee84590ac21454195856b065206fc204887a88b309ac40784d508b2014441681d30b711166028882d04d6203c4158731052a1eac22c82c30596049c04481c5051603d428c81ee88b30aac1388552889f01a411d800d01ca1164230836d038e113a28cc52b10091356028882d088220a42dc826b00a220b420d882b101e10a43e1870f0e6223844ce8bb30cae051c295876f067e08dc093825703d909ae028882d04d616e2147c237112d09ae147826b101e023402b8329038e15ac0e685d10c2221ec34a838d00e214940f7432986520f7606686f2851f09ac407808d00a220b402b85b904ff1424147827f09d909ae02b826b00a2078c41643298aba08ea147c06909da08ec07280cd06f61bca135c64b10550146028826b04290146028828f042a1914028873110521f0c387876f12fe2cfc0a88049032f031c531899d09c20944129842716910146322882908421cc428c87a50b2a203c22a81970ede08dc137805101060b3408a8127077e02240c480d901ba02d401e83e107ba0ca40db41978c8620ac10a84210e62191441485190f4a02a402c8a53049e1f0c387859704ca288c30086b111ce16d42c083df061e16bc0cb84d48b6b108410a87310b2a165c47387e1101e167622a83bf12aa05a4066860510ae0d522cbc595101e115410a87310c8a20a405a83bf07c20f7416f894507de1f822cac6431056085421087310c8a20a428c87a501520164529824f0c2a1f0c38780c704ca16443b7823704de01444e98083854628e404140518c8a20a40288214820318840f9810100d221922c8c0c7078a288c0aa81490ce202144a78659022a314c50b45198c0e096408f82b70a260a340e58089071a1bcc43d8069024e115c082802f0475145e28c85170ff1162612e828c820b0ad4082457781ca13b408485090ae707a4145456f80d202222b0c45300e208ea049ca890125157603586f28a63049c04442bd857a09b215dc411057615721ebc0e510f61bcc0e5806b03dd0e9e3f18530830f0f5c1828b15030d0dde08e848286db019c1bb836d199a07ca0bbc069042e0acc39c825908121044146817701ca1d1447a81a10fd20dbc44580cd097a08ea1b7c16d06060dba0d0c053074e02ba013c027034115760e282868ab72e7439c451f80d201ac284851e8ab30fe40468057162e08ec598828d00d61d122aac1470bc611dc119c2330fd1153e1fb87ac8a9b02341f680570a832fac11d45298b92)) (q (ReplayFast.packedGroup 6 0x29c02880010bde055c29b8163096500fe01f819e81c301440ab8abf0072099402881570b9212d4167801b143e2afc1d98c0903ee27a4120403f848601440538157003600045d78abb14ba0b141fc803f042a023402b8717043a1eb42fd824f0152099419a80b507c6041c16f80e1096a224424a8a9d03821964400823d04f50876046821507f20aac2ac8409057607c42c4403f862e01440538001175e055c2ee83c5017e0a4c10a82650e2e17142e48251096612d429c8651007e15fc10e85a70c5618a408986be858b014405381571576090c00d82e3058a0bb405a854c85db006c0288a4504ca1724292824f18121e6a162c057011a08543f488ff05890b8e05380bf11ce08543f4416193f2162416440a782c20fe4053801b042a1ddc14a829d0ebe023402b82ab081207c42c482c9019a1b920f8c5d10c2226020b0c0a700c2000410a877700a214dc454841f053a015c14a875f07da006c0288541016a03344ee86e5028e16240e385d1096e2c6c03881f0814f05840dd80a6859308ec1f1806b05ad05860dd8160858b08ec2b082118422147a15dc0cd0e8906ee00d80f682c30184196808d00ae000400d826f042a0a3c3d682a30d7617ec1278a2709da062c070856904f61d1425281bb02c232c2157cb3106162d72048c0510002177429b85ef003612442c08bd701222982053c3ed00c2000402885371152107c14a82af053a006c02b826f051e062c35d8569057601fc05383e711010abe00085ef0a92014210dc2a3051d018632683cc8033021c1e6812d003608fc03080190e390186043812d079a006c11f833f003209bc14e8295024e018439041d783a61c82043c3cd010e075a0dbc98702b711d41f54087810e1ddc077c6450799021e09683cd000201442f1801b110a03bc18b82e3121a073c56783fd163209bc32287170e72056c06383cf023625bc5628183076a0c54043858707d611941c240ef8036000409683cd00a2038c06380ef04de1bac5228b1908b21914292855504c9060e00d80010bee17ec06b415b82460142096c00100a2011c2f7815b025a2c043b5415b808e1854010812902b6060c0db83f712c106de028853710de00020c1c15b180a1f720adc0510a6e27ac000404794e6006c0288237004204a413a804709e6190c40b815b0fd20b8c1cb8323007a062c0db415b8042086c023c021025209d40288643102e1ce4023890b124e1fa2023c01b0e72031c00087d10e2e160402882750306245429c852d008e0abc02c800114a62a140ad4047808e2882157c7ab04c30aac4a6820b8a620a3a0c1cc050fd105c622b851882b7117433540d581120714145401b8536006c06a805102b6244c0b88977063505c602880d502b6244c105401b83060354028853b02b605c4110831b049a1064193895b07762e1400d8664841714ec46282910092153c3bb418382e2014406a80011402088429d84cd083216141c98b7712b6052c28183bb0072006c5648a9d030602f4354417180a2082c3f4876502b6091c024879b02e21c9a105c0d500a214ec0ad88c504c2012410542a7842a20fa109c7f90a2e0e0c109845e827709c409d426181aa038c028815b0a76093606389dc8437190c105c7ef0eed081635686b10c3e18042fb846b14c1076e3b3876483af191440b40ef818204742158b6281ab0a6414d80ef058a03540cfc64d04090356028815b05222bec06a883b0e261f2c3d487350c0e075c40984550a3503560cf80010bba0144148815b0c8a1c5c3e887390416035450f8abf1686086c08c87330d7e163c0a58b2109750356028815b0002177457d819f0c8a1c5c3e8873903ae2ebc105824d0186098406a821b03b6052c62d82a70caa2c3c3f1858e81ab1c5c39c815b15f61f440eb824d0fd2205c4ad80d5055d0a9e00080510bba290c62d80ce849b056c5d78ac904ca151c0ed85c904a215fc19241d7818e2b14126419f80a200042ee8afb02b612445a6889117a6151c167819f09aa1cd41268048833f01440ad8001112217745a682a700921ce465d8baf169a151c2488bd302b6075c0cf857f02fa1942162c2c5079a19143bb83f706c50b161e6864d01de01441e680010bba0a9c024877704de1a943d682ab129a14c42cc42a78922056c1e288c50a8e14d45e98b190c8a1ce4126c0c70671033e00080510926125436287d30cb2033c22e423d854e0212077c29b01dd072e066801281df2f443b440358dfe2052013c59f0cd90006000829d006900060e58051006a009c01480ef047a055c12a8295049a14dc3d18c3714ba0db42f9842d0076000450683b6849b11043d4824d102508f622083cd056608f412c828d024e154a11ec2950ebe1c04147836d022a049c0a3808910c208aa077c029006a072c0288027059214dc42d85f301de055c5c78ac90f4629741b680c3085a0edc01c8abe81df00a401a8051004e072c164885b052a03bc162826f0ebe08f43b540f581ea0a2a077c029006a014401381cb0592216c14a826f0ebe1dac20880ef04b20d6c15c8a6b05da1b921b6c5370be627741a7c0c307b90b261958157052a32dc164832f88821ea4409841101de09641ad82b9158e0bb4009432b88820f32126c38d04990bce066870485db03342b0428784e200820e5c287006a009c14e82b3052a1c8420880ef04b2) (ReplayFast.packedGroup 6 0x27a405b8265028e036c0f9803d00d618b444040038922000c60484d2803f01440008023092217745e982950bde108c2168617003e097c06880bb070a259c60b85870c39010e00d80430dfa029c14a87008087000403185ef0bba014400d82950086028c30c8c9d079a14ac2a1823f017a1d7c06080c500be02dc064825311f903260f981ed00d6071c37240c58a520cd2060c0230002076c1d340bd8036029c00e839f08a606fc508404380a200040118063052a17bc2ee841f003a185c02184930966098c06880bb12ce305c35f81211706037a05dc02308f60362021c001004601442168423052a17bc2ee865b0d3a010c4b38c1700ca0aa41b682631891010e01180510c2e108c23d87670eca010c12f80d8803b000401185e3003611dc27a86eb0d760b0c05a801c8163008c00d800108ce2c8424182a3022a0a3a053c26f04c1017e028800100460a542f7801b115232742a18202801b006c11b821109f60aec0068127011204bc3a2400d803608dc27d827500be0b3400684bd04fa04cc1ab40a182c615840df8a04810f0e340f7407d824e0e342848089038a03d40f740778c92006c02f85610511017e00d816104760fec03583090f66017c1f04063809a018c39c801b00ee257c3c4407780360a5439082ab081200fc093838d01120adc0e285d10c2214044ef406380321cb2030c023072e0144190894306220b8434c40478c2a00645e48814807f00ec2b0810701ca277a01dc453037e277a00cc019007600fc3e886450f9500fe01183c5003200ec043807700460f1400c803b010e00fc062804c807f008c1e280190076021c062873880770f1458c804700c200040288023007e00ec03d86fd16d21fbc18e8706807f0184000803f0bba014401180b100fa10ac08e80c1147a221c0318947085e172c17587e301422bcc31586bf03fe07e40fe8a570b5a02ec25781348143000401f85dd00a2008c5298a850162011c00d86b514ae19aa03ec07d004600fc02880010162011c03085dd0032006c0638269158a02841268ba9028e05340ae84ad011602f457980a7150a01d205ec051000200fc2ee8023158a02c4030811903b1029e0288023003600fc00085dd008e048c3cd875f01622bcc03a85ad172a1fba045c2ab0c0e091c2048513071a0414535407d8b4600fc2f1802308ee0002022c6810b1e01141128130808f011c03bc0510192008a023c05102ae045c0378abb055a011c2378023007e014400080b10bf6177405e80cb04c629741e38173034d01be12980bd04c9011e011803f0002014455d80b114ba006400d81a705d2035a01fc019007e011c5e84061809a0182023c051004601bc1e28019008e00fc58f82eb05d2031c32187d10e2e055c03b8a5d16aa06ba03bc02300de031c52c406f807e190c030c0190e7100fe01180510e6e00fc1e28019008e03042158240807f1cdc01183c50032011c00d883f0702014445e8b790fce15ec30380830b120aac289808908121c141c68069024e0684502403981162aa200cc02300a210a400c8157133a014401c85e3004610a400085ef16120d6201cc03f004610a4028800100322ab445485430a6617bc580806100de00dc01c807700fa068c11484af0d1e073c30f406f8032008c214805100022ab445485430a66123a030c0230002006c14a81d6807f008c00c8429078a01440ab83811281006600085ef078a008c0288b010031008e01f802300c2192c40a40238c9601bc0308023014e028e00085ef16120142011c061004222f4037861500a2193461d80a30922008a051c4b300a1008e028806100360614051803f00ae107c0b1873700422c7c16f838d16f21f9c069806b005e008c1f9831301da06b412b418580c21a2403741638476041c038806b01ca28140c2870480df06f4030c051037600fc03087bb0e1600043968215102e193440982811152058c0a58157175e2e3c2598b0f0b920cd403741bb80c200fc3b581bb007e018410a8960847b0aac2a9406184f60144030823d0c9a0dcc12a873484f708f4000805100c214dc4548b8f07922b2211ec23d00a201840ab8abb048603160288157003603140638a63148a1492108c0710421024e2ee86cf012509a6028801b0d7a172c2ae84be8107181c15b406180c208f402b801b03c501860308083042a1dda041c00100a208f402b801b042a0a3c07b82430e2e1f443d68083049e09a43f4423d814600fc14e8215102d028e14e80510486030411e80a30483055c4a040a384860304051423d842a006c3bb822d81ee0cb20eccc4915a6076436c421d806e00e465041f191fe08e202fc5d107820dea01fc03f047a015c00d808d00be0fe410e82950f56058406682ab081207c42c4851305e60b6c24d405f807e017c053c64b1045017e11e80a7043a00fc02885a3052a1eac585801b0556102402b808d014e0654325850d00be1584194810680bf006c155840900020bcc0e386f700be0a2c22f83e501f2130c11681ee847b0a7410ec03f037b192c15341858c1e0dea0b1c05100021604462818513650386112834c807f006c01f8163053a023402b80e10c9a0fe40a182c9019a06f2070c03f053a0a540b180e10c9a1cd2070c0e10c9a1ea20e0c0690d75038602b801b011a029c15584090c9a1f9407080b50ac2041c0728ac682c7)))) (q (q (q (ReplayFast.packedGroup 6 0xb0c2b9810a801b055c003400b857e318c3d4400780a2006c5d289dd09660cd415080b7092a002a001c0510006001c41f8489001a007c3bb8157004e0b2c02880270036000c00c8007102e20fc244800104e214ac01a801d0fd210c41fd85fb17e1009e02880030032001c40b883f00c61224006801f0eee055c000802302761fa450f8219004e10c412783f1077e125c26b81b6806b008c001800709120e5c031883f001a007c3bb805102ae000438b85390a5a287c6158480803b0aac00e84090979007e01182710032205c5b887e9072e2fbc055400d80a2000c003883f0912007c006877702ae0b2c02880030032001c40b883f091200343bb8157083e018c09d87e9143e086401384990861009e41f82710556096402f400d80b200041388019102e003421885fb004e16046398628804f09c4455401f883e014400d80030032001c40b883f0002008c244852b06d614b436485f908ce007c3bb801d0862093c02881570032125c40b401f800209c400c881714c222aa003c003000e007c013805100322c2c01a402780a2001c00f8b0b0006006c14a87ab07520aac013864904e20afc03e82cc804f006c41c822f06fe0aac2048040803f000c013801f00060a5405187ab0036010c15f822f06fd010e00d82ab081201f4020864913b601dc0c781ca808301f441c80a1047e0bcc0e3828b01f207ba00fc003003e009e00c881504e20a543d589db032214c4056401f80a2007c003815714ba000c00380630046000400f82950f560aac12c8059085a108c2f7865b0d3a009c0208967182e0aa403d80650fce09c402180ac80cb01440ab83e900450106011842d000601440038063052a1eac155825902ae010413889db02f22ddc10c805f859a010e093818c8083008c00087150fce30ac50f4027804600041178168803f0144003800302ae018c011842d084600042f7861714b6016400081af0d5e01940118479003e0c4433f8364803f00643b38034800f00042f780510006008409485370c32000c0038001004204a42c085ef003e2982003c003004204a402c80010bde001c2be8629003f008c010812900a214dc23c85aa800f018c0018021000e006c37e80a70d19001e0118423085a06bc20f8051003e02dc5c98006803f008c21684230cb61a7401080010252014429b80590bde007c4b38c17052a3124154401f835e1abc0108023025a0a1c000812908d611e418881fb0cd615d41c48868800f0084011812d00a204a46448c368007018c011801b000201442ee80030e2e001c0ab801f1972009c0cd8b4d11220d9c02083450bf2119c2a586cb081d01060288b4d09222ebc011801b0002060c3f184ef0b0e13440bf817d07ea02140628658804f008c028800700c6000c0008157003e32e438b85dd0082009c1a285f908ce11741038c1709021dc430080330de2171c2c685a5096501060288019102e008c193848108ca1aac3f4804b05c20c8a013c02300a2001c03180030036006440b800102ae007c65c8baf0e2e17740c187e30082143c24981d5096614ac288862b003a1eb465a82a5004d010630f8023000232e438b8019102e17743f1840f0cd6119457c862b0d5607e450f87e8803f0144001801b000e055c000802300c61c5c2ee8b0f003e0d142fc84671642100c02182c7182e12445a6854b008217344f486e6803f0144000802302ae2c3c5d7801908721b2436684930bee12cc288838508f6007c42f404380a2000401180630006006c00c8817000e055c587841f175e1c5c2ee83ff0bf2119c5908403182e0a8c01987ad08120074295856302962b245c7883b016a030c32881f516c900ce0288baf0032008c0008a53049e1f3c65a83350caa0114067401d842201f411d838d0576071c0f740078002018c001801b0032205c2ee80510eee08dc13780a70f5a17ec00e80070a1e161c0ea862b0fda0a8c1368be1057600cc3a2400780a2018c0018777003a124401185e3000209bc23b80430bba02c42d1800700be2314258814705c208ca02fc01b046e008c028852b15320d9c2438891022a051c14781c103e5007601185e3000211dc00c8817003a0e7c25e4007803600042ee802300c6000c3bb8019008602c402880a70f5a093c19a85e304de11dc2d185fb046e1c5c32983470c3e1b8c342840f0a961f4c00380b7023609942488555096203f4100404380c60144001801b003200043bb80a70f5a093c19a85fb0e2e177420f801d092232d4201804308721b2436685870d06134431580b3000e217a021c36b18f1000e03180230002177402880190bde000c38580910ed6055c5d78043052a0db402f40918032000c00d80a7032501ae034833c800700042f7806300461774028800302ae2ebc14a82ad06da010c02fc619193a1f8c65c805f0a861dc4335857f03ee0562021c0510046055c15684230c2e0d3c564404180a2008c00d80410afe31ec3ae401f80820372001c0010bde018c01185dd00a2010c2488bd3052a007c3f1806b0006119c04a8770800701440008063092217745e982950ebe17bc00f86190a8614ac64e801b01220f3411f8137035e1a1c357800300be27a405b8265028e0322035c0510002018c2f7801f0c32150c2958c9d003612442ee8bd301220f3411f829504de029c0588137035e1a1c357800300be) (ReplayFast.packedGroup 6 0xa5404841a38536002a0d0c00b025a14ac3f7810f05361ddc14887ad038605b4004c221099a15e4004419b80960c7a013c027009d0666019816b0e89025e3088096832f04141094187821e137c26d81910a42117a000c187000106361b78000800f001c0cb409f813e00020c2c3790001060e1a98000830306e40004179849200020b9c1a9000105b6111800082d7077c0004169877200020b3c1990001059629e800081d303a400040e781ce000203cc079000105860b6800082bb1b0c00041598aae000207dc0fb0001055e10f8000829b229c000414b898a0002016c02d000104f621a8000805700ac000413b841a000209bc1650001040e0818000813b02740004135925a000204bc097000104ce293800082631284000412f827a0002096c387000100960128000825308d4000412386a20002090c3d50001046e1e580008233191c00041178bce0002088c4eb0001043e24e800082171f1c00041078e560002082c4e9000104062d0800081fb166c00040f998de000207ac4e5000103be088800081bf139c00040db8506000206cca910001035e2ff8000819f123400040cb98460002064c3750001031625c8000818727fc00040c18b76000205ec2ff000102ee3f98000816709e400040b186d20002056cbb9000102ae2b680008147159400040a196da000204ac811000102465b38000811f28dc000408b94960002042c4630001020e2b8800080f70e54000407786e2000203ac4c7000101ae0b5800080cb13dc000406385fa0002030c00705dd01461818000808f159c0004043860a0002020c4c1000100f626480008073132c0004037893e0002019c55f0001009e27c8000804713f4000401f85ea000200ec2f90001006e27f8000803307ac22f84e2801b023c000400b800212741c384e90916084a004c001093a1684274814712221372003c4ab0003001c0268023173a0002003c0010046001614e855a8007294c1cc83228003006400187bb05aa0b3c169800100a2001422a84b10a56318c65a8796800b000c16780510fa2001400385bf0ec1001e001801b014e0bc43cb4005800601441a1833b05aa0b3c00480050e060b4c0008cb50f2e0fdc3b081570da9000e00d80510006001c023801f003a190c38a8021117a002c46280590002008c52980510a5a14e400085810bf6008c5428a6108ba30ac34585ae8017001c00d80030c86011c0108051001614ac17b861b0782215c17988cf05be2e3a005c01b000e000c321804708aa188c29f80710042065400e8277003e168c01180010b3a0102003c00300c60064011800100a2001c385800b001a066c568400d8002177403180510046002c00c80070e16000c3228813004e052c23e800d14a602a4399808502b22ebc32c400d804e01440058019000e1c2c0018615001a018a013c019000e000c322881300a2002c031870b0036008c000852b0066043c3d087dd0556181c0418513023e102403e80890a0e05c41c6806903420af2005c019000e1c2c01180010bba0144001801b01de1dac12387a114a602a400584911366160465a845d00ea1ca434181810779002e00180ef00020064003876b048e1e842ee8051004602a4529801b04de08dc38580270a72002c01c817102022f840b38356804f001c00c876b0316000c0778001048e1e842ee8063004602a4529801b0e1601d402185790d6a16c41cb881d0fb9002e0c5826f00a214ac29c8039109e188a003c06300460004028800308aa1914013821d000e12440cd800b06e6093c65a889104ca0ed45ba400780a2000c22a80010bba018c0118027043a001c5298037029600f4054847d008a1ccc0ac8baf0ca900f6028801b05f62b245c78551016a12a201bc00700a2000c22a864500c6009c10e852b0066188c2e886030c0a00da019c0510a5a14e400085dd004602a452985fb008a187c6138403006500de00085fb0bba014401180190e260dcc563824f175e0d7419a8265019e1dfa003c063004e000402880230006115432286150016055c15680070a56043c631859d0f35009e00085dd00a2018c01180030036185400c80ef004e17ec0548a53006e12442c08583058e2f4c22e80750a7214b45598a250d92048448c40378002177401180030036009c52980ef015209dc2f1803d0a5600dc37e825d00ea0ffc2ce857d0cf21d9435a8b8500c100de001801b0bc6009c13b803d071e0ad429580010bba018c0118a5301de02a40c580431406019401b859d11be1c1a032c0230036000403a86b50af219e41ff82dc808704845c280dc807b000c22a801b0c46174c3018043046e00f4158805f80d61aea021c0030036115431186050c061914535807111d60106286838d0c46180c2e78697036a148a01ec26f106d00e601180010bba0a8c35d8b210071009e00180ef08aa009c00085dd0046160422e805109222f4c1e18583007a14ac43788b30b5a0c3c1c9839d03ee081201ec0510002318c311875f0ba617b4137887d0546289a013c0030036009c1c782b50a5603bc0008063004618542ce8035072e2fd42d585b1000e15f410c814701161d7c508826f03160ffc0d8803d00c100d63cd82470ec9009e22a8c630c461d7c2e986030c0a08dc137883714220ac4278401f8c86295200ec4550f56181c3218c630b120bdc179857701ca)) (q (ReplayFast.packedGroup 6 0x246023804500521ce405980910eee000440b80c7143502ce00088170e721f4438b831708821fbc41d8777016602e60a8814f000d02ce08280b30a620acc07e82670aa502ce08784490369011e14e8045008e00a414d80011632024422080b301470a5405140b380022584056c259034a0ae41468a0b024e029610b818d01a6113a023c0450566011c01487ef0882000458c82950536028e05980970e421d7c38080c70cad025e12c817b03c5025604a809715dd011e0008961034a0402022c045008e00040518091053a090c3f4877709b2239a051c045008e0a743ff82ab020a043c14c864d081203f40c8845f0ff10116023800100ae011405180a5102e090c3f480c7012202a64738776814b000405c83490141028e00083f700ee028c07a824280ef205c14d81a50556015c03b8409141602f4038838d0476026e4f081f2808b011c02b87ef013602e400080a10486031c3bb87ad0fa21c5c2ee88cb083e19344ce883b02aa05245458a170152195402240a181fe2b9204dc09b0146069415580d10fde1ddc0a78243018e1f4427086cf05be0284056808a814304142ee80a101a9028e02b829b03c5026e0008817053602560d282ab00ee102450580bd003e0e8c19b4047800a011a048c18b022208c413780950111011e2ee80a3014a024408b809b0e2e1f4439c87ad018e093c529829104ca000c0a3804701ca1ddc41d80a90b21045e05c809181460fdc04881170e7203d63f480eb8eee038606388e681230aac05280010146205c14d84091416024407a84768123000405880910f79029605181a501d6026c39c87ad018e093c1488265028e039423b4095812a029204dc42900020a6c07080ff052a1e6c3af87210096026c57740eb834a02e60008960814700043f780a3062e046c4b080eb085217bc4cb8aad01fe0a543af87010e4202e457780c70d82045432b8a23044e0e84243411b820a043c1558101022e03443fc80fd0626164c08f80c9030d03460828003081223d400f80b101a200e208bc29b03a504060828001102e0a6c2048a0b003e01440588039026e1ef2051c00500021fbc0d28961014603ae08285dd021e1c5c3e887390eee1eb4063824f0bf6294c13285910ff20a944c440a3800206944b089990bde10a408289970a56267406381470146306a072c00101ea08fc041c03301050386454852b008d02f621e844d0a3a04fa048c001021e02f203bc05100ee024450540d5821e0fcc4134091887a0242061c40d01d502f609b80c2816703fc3d483a9050a01f4048802a81470b7c01c40478002057411b80470295025e07f8192812303942bb81270a120352045c10f032d020e0418047860e07ca01dc0250c46022c02389028013115404e400380a201dc47a40018002037c32f40018002108400187390536000c39c810f01660004087813d034e025c2ed829d0826105c0bb803b017a0f82001c00d0006000414d8777029e0244096852b001209ca048c273167e1fa2001c0010052003400080030146014403b809101c209cc3f488f511e625141e0841706660b7c42b82bb12b90386000829d052a038463a810f10ae176c12c8a11110206fc0d74091820204dc0b08091052a1d12048c1e700ee014404880e1882e10445084091823e0242051c00d0006043c096813d014609cc0b387e88147043c09e81a7012e176c2098417082202f407782951101000e0878777000604f40d38097052e176a04bc3c105b6028c008c18f026e07ac008400380a201dc14a8a6b03861d7a000c0030e46000400187230fa200343b081a300b30b3c168819b0f61000e001804d00030f1402480008033009422a8622800300940ab8447004a05940878157025a006404e8157004a10fc2288455000223cc01e815911b100660ab812d0eca191404e83cd083e092c22a400b826e1c12001c00300161ce414d829d011a05dc11c400b8006043c005829b00321fa4096810502f2084a00cc00d0eee053c0878b3f012d002e0018059021e002c38b800d0c9a1ddc41d80190a56014403b88f5087604a40e187e90f5a03841498a85047202d41d98a8b0ced00660068777025a1fa400c8109817e239a00cc12d0fd200343bb808d03e1002e001810f001614ac454841f053a08e402b80cd0e1204ec12d818f026e05140ba81e90211002e14e810f001604f40d3864d001a023411c80b5052a045c0b581370f361d7c01e801905be0c340cd4117801a1b9401fc8e70dbd000e00187390536043c01f80b380a201dc14a89df03861c8201fc29d02ee0a5439082ab00fa102401f40038342043c006800305361ddc3f4876d012f0a4441d87ad01ea060c0e1811b0662048a001c00d034201641e280970eee1fa447980030a5601dc05981d5128a0e5c50682df0b560c344ae85790576063c08b40038fd200343bb810f027a000c41d8167928a0b7c01e80d1826e1d12001c10f027a012c38b85a301ea059c0cc8041028e1eb416f8002812f00340d0829d035a14ac01988a9052a107c21682bf035e14ac14a85f30bde01641df80d104b6025a0d7c043019a257204bc29500ee00cc09d8079031e025c444845f0ebe2834186811681a31a8437287b30d6e11f405a80d115e50066087803d05ae01e40c78018835b043c23b80f502ce01040d4c1371861069e58a8259007a) (ReplayFast.packedGroup 6 0x14a01bc027006600f401b403f800e1e6c13f88d8807b00042f0800700660c541df806f007e107c22981bf036e00441ec813d007a1b7c39287450d42051c2f78cb9157e287c3f1817f010101be019823f00dd00fe00381af00da02d415d803f02ed00de3bb807500e6114c0df8295006d01d60b582e680e706bc372406f84b604dc03c856f03e501b60d787b2804f001c021804f004e091440b829b0049010e2d18476804f0014003826f009e009c12282310086019e03580658d4a0a6c3d6406385361fa2021c00102ba033c03d803302d2010c02d8473139100360068b9d0e3901661e6873511e61f92029c7e90e7223cc3bb402582ba013c0138082801b00042c08058800f001c0068214802b0d84234400d800e1084003804d002a00345ce80010b02168c003802500a601240638061083e188c2958aa7116501860ee899c80b30f7c11085ae80a7001c0ab809d03c2115c0088173005e00ee0008157004a05c43de825b00f212140e4400d802a001c0268b9d000e0094029800d10260f34104814f04b2144c4ce841f0075014e568802f818e055c04e841f03c2115c4ce83d3028e0b7c008803c802b0054003401f800204741bb848715720f4200ec29905220afc00c4015803a00941df80bb01d20fbc21f8451036e004437085db018200bc31a400d8c8a001e00a864b002a00a40008007001a1ce405f883f0fa2005418b801f102e016441d858105261eb4030877705320aac204805311ea0d740318001017e17144a3866114c603c45c040638002177c5138a61189229ec0af8a9680a70aac308838d0ad60adc1aa812b01120eac0298067015d0186003800d05260a643d6801501ed016600a864c803f003400a800702520a4c3d682990556102447a844501750056006855b000d003614e8007800e0032007c27503550036007800d107e0a6c00a801b8d120aac031400d801e0c5c00d87170fa21ce400687770c9a20ec00f814f00c2031c53185cb04a2094c2708151153e0162030c061102d007e00d800f0c9a20ec01480010e72177c00a8817018e1f442c086cf0c560a8c00f87ad150a024a00fc1a504221024001813f11ea0e8c00f837c801b000439c87d10bbe015c326883b001a205c063802904de1604367862b05460eb2006c08d001a04c415d401b801e006c14d805703c6005402b80948037003c14d801a80c30074086401b80ae006c00a803983c61daa00ac01d07f2023407383e3099e0f6a007c00f002a0d8c14d800f802a2594000801b002a003c18b80610e2e1f4439c87770f5a093c5318155029200e441d806500da30b42058aed06ce0d7c0f2406d818e0f1420f8c2880cb000406383d3097e109c2054039800205240aa81470bbe0c5c0198065088200e452982df0b2212fc0bf8aec80c3006c18b8429155a285c14a87210ebe1c04063899d1766306c1138155029201665a380608037006c11b815d04de06cc5ff81890d76082a00ac059001e0c5c0d2806b05361c5c3e887390eee031c0a78a630b960944129894109c22a7c52c841f05be005405c883b02da03240c283a5023e01b409c816e802b1f4438b81a5055623d428781cd0db200543a2406b855603cc137894d0a62166423b4059801e0f1402c82ab034a10240a68a0500fa007c02285cf02e603bc3824059801e0f1415581a50812016400188f500fa011444680c908ed01660e98096801f003c4b0800f102e0a6c15580ad034a1024505805100fa01142e7808508ed003e18b8059001e0a443d682ab01d20aec0e684bd0205003e00e8317001e03bc0df810280b3016414d801d01de06fc05d405985360a5407480cd05b60d2c1aa888105b201641f7815a80b3096415c8411120500de535827f0ebd00462e785d7006e240a007c2bb01d10036098801d02420f8403582da80030004321800f000200342f180110536122439c874b00431db43f44011801e0004325800d0bc6004424487390e961fa4010813702c21d12010c3970096000433380da80230004346800101be09c42f5810f055610241f285e4801f0004003c271011d000600387370042000402c86451072003c3b687e6801f016400380010632009412c80108003016410a8059000e008400088150e6e01bc007891b0fcd01be000800707020164003809d0fee000440a841f02b2220c0604059800e20fc14d8007107e083c003883f053a001c41f800100b21a24031c057034a10240a68a05089a01c41c6809b02c50166003883f00020e0440a8429021e027a022c2b7014a0222008c2ab021e176c082811f0ff203f42c98132800f01140268007017e0114039804c801f04640828001021e055c10a809d021605cc0618b15025d001e0228063001e00343228001042a0134008807500b2031c0a7800709c2054417287e4800f031c0a78a4500de001c5318a1f157e09440a04075801a0a443af8259034a04bc01d83b5013100463ee876b0eda204a007c2150c8a00340268001013a107c0f08457001e096c008400f80ea022c0b0800f01820b7c06383d281171b940a9899c80eb1f743b588130f7a282c4a2816105be0302031c0450842018c0c780fc80c701140068091020a1914087807500c6022a03ac16f05ae01d2048c10502ae042c0d481068117022c02040478162003a022c045008e1ce40488b9d0051))) (q (q (ReplayFast.packedGroup 5 0x260008005042a00342c085a300ae00243bb85ef070a119401c801380ae001c1f683bf011a00440c0807f042e0ec2004c00100ae085400382370022004c3e88739102e031c36780088027000402b85ef00110046000831507da0efc0468181006232b40558caf08e2142a006c3cd000a1932004c21b144d00160048421000a001c01e8001000e003400285a3084a002400b801100aa1db422d4011802e001c60585a3003200744af8001072e2fd40098010803b00041cb8bf5000e302c3af872100272dcc00988e70002012c05b8263157e29e406e817d094d00661598007082209640d282b7081215ac14680470a620e34034805d06960ebc0574017800e1fa403188890566001c20881a5081215ac02386de8027005c4734005800a0034004806b00260194000839704de0acc003831502ba08dc1668115024e14c42438b6504d608ac20f84650bb2016c1f581af07f9004e035800711121fa2006c009084200340048300801b002423080070012004c1e2800d007a0f140068b190882028c41d401380260d04004844080270024003832b088220ec3f28735052a23ec1974011852a1dda005c29d0eed00260008009001600442f085811732004c23f80070e4e1c1c05c82910069004e004800b0022004c1cb80191272013200cc02f0099004e000809d083e17842c08b99000e1c9c0178293003e00d2008c0090016191401b83cd01c21cd2005c043002220fc14d8011107208fc019883f053a0a543d582ab034a1024502807103e60584005401180860024003801100c60a6c39c80c70152009c033401180120f140068011002603ac39c4013878a074c14a80a10e421d7c08a80c70765004600387e903a62222006c007009e091401240098002001c00487dd00220c541fe872d15a2168c2c08397009216bc04e8219083e06dc48c85d5023a00b401d40098022001c00980091816007400c8041072e2fd4006809d083e246408e804c8083001c60587270e0e1d94006801f083e027200ec0010b0214ac07d886f0ec9002600380090c8a0162004c0090c8a007201bc0070c8a1f92009c001002600dc437852b0a0a006201bc195000e00d414980490011004e322804e802300040088817000e0a7418a83fd0536258415581a50812282c028807d008a17440ad40118086004414c8012804f0a7c2ad4013877e004c22981bf053623d414887ad04b2032a009c3bf004e001c0318013026a0a6c39c877705221eb447f80d8802701b414d82ba802300040138007006e20ec212829d0286000418a83bf0026114c0df81b7005600441ec8040802706bc0094037804e001c01b803d853a) (ReplayFast.packedGroup 4 0x10a414a89190862045411e4013800a0a74138864312c20aac0d284090aa6004c505400f84e2001c01180a7046e057411880f901ae14c40e8800f038203b200ac005000e005414d838a802b001400382710c861fa414e829508620aac0d28553007e004e028807c802300142f1864309120a7414a829b086209c415581a5005601f42a9400d80020014003831504e22ca41df83f110d2056c0db8415055e0312004c5ef0b1500160048005054e0024002829b001a0a7400d400d853a001c1c68010801700843bb4009800a00a40008009032a0014003800b048600342d18425002608540104013800e090c10a87e90212085400985ed0bf61eb40d28589055610240238744802700041218007042a1fa402587170b02168c2ef862b058e31ec2328013102e031c4a78a970dae1b6c397867d0b5e0e6c092400d800a067a005c0010bde00140058a61053a0a6c23285a30026015c30a81e300ee2582005c29b00120014005864d002a0e34006401582121cd2006c00700ae0a14008881280170014003864d0fc90026006800500120a6410a80150016116a00ac0010b02177c5cc829b0e72205c06386cf002a01841c28a270802044c23684370d8e1b4a005c21507da0efc0468031195a0a6c14885450f59002600282150012002c00480050459)) (q (ReplayFast.packedGroup 2 0x1204297871d18562902001c0050c86004400a8397001a004c40b89390002001400686430026205c00880150fa21c5c138800f0eee000c437804b0e9e14ac00b8919022a123c287855305620b0402f4017818e107c0ce81150765000e000864313b6069410888310006021a009c005001a004400a82710026) (q (ReplayFast.packedGroup 1 0x1c00182710012002c4a68531086500262f183188007190c00240018002004400a83970b020034002864300061c8c37c87390e5a002421489eb0d3e) (ReplayFast.packedGroup 0 0x1420d80050c96000414d80e30002004414c80050536)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434379 : (runProg 6 (evenMask 217) (s2434379,get4 s2434379 0) p2434379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h52 h58 h64 h75 h91 h96 h107 h122 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2434379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4126,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u7 Z1148 7),(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨(R u7 (R Z317 u5 5) 7),Z1490,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩,⟨Z693,Z1756,Z2691,Z3907⟩,⟨(R Z938 u27 27),(R u37 (R u7 Z1962 7) 37),Z2811,Z4005⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4150,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1195,Z2330,(R u128 Z3198 128)⟩,⟨(R u71 Z364 71),(R (R u30 Z1524 30) u32 32),(R u121 Z2523 121),Z3613⟩,⟨Z776,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 Z2740 101),(R Z3944 u76 76)⟩,⟨(R (R Z993 u52 52) u148 148),Z2034,Z2858,Z4056⟩⟩,⟨⟨⟨Z155,Z4166,Z155,Z155⟩,Z1224,Z2362,(R u128 (R u96 Z3300 96) 128)⟩,⟨Z453,(R u128 (R u96 Z1641 96) 128),(R Z2588 u122 122),Z3691⟩,⟨(R u65 Z853 65),(R u37 Z1879 37),Z2769,Z3964⟩,⟨(R Z1046 u5 5),(R u121 Z2096 121),(R u57 Z2923 57),Z4090⟩⟩,⟨⟨Z247,(R u30 (R u26 Z1294 26) 30),Z2380,Z3328⟩,⟨Z599,Z1724,(R Z2645 u123 123),Z3774⟩,⟨Z891,(R u37 Z1907 37),Z2793,Z3985⟩,⟨Z1103,(R Z2168 u122 122),(R u57 Z3010 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4130,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1163 71),(R Z2299 u173 173),(R u121 Z3142 121)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z1496 u94 94),(R u128 Z2464 128),Z3519⟩,⟨(R Z702 u94 94),Z1761,Z2696,Z3918⟩,⟨(R u91 Z948 91),(R u101 (R u71 Z1988 71) 101),Z2821,Z4010⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4154,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1206 u32 32),Z2341,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z368 71),(R (R Z1574 u27 27) u32 32),Z2537,Z3639⟩,⟨(R u96 Z800 96),Z1858,Z2748,(R Z3949 u76 76)⟩,⟨Z997,Z2054,Z2875,Z4061⟩⟩,⟨⟨Z160,(R u96 Z1228 96),Z2368,(R u128 (R u96 Z3308 96) 128)⟩,⟨(R u26 Z459 26),(R u128 (R u96 Z1651 96) 128),(R Z2592 u122 122),Z3742⟩,⟨(R u26 Z866 26),(R u101 Z1889 101),Z2776,Z3969⟩,⟨Z1056,Z2135,(R u57 Z2927 57),Z4094⟩⟩,⟨⟨Z287,(R u91 (R u75 Z1381 75) 91),Z2386,Z3382⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1729,Z2676,Z3816⟩,⟨Z903,(R u37 Z1912 37),Z2797,Z3989⟩,⟨Z1112,(R u107 (R u75 Z2214 75) 107),(R u128 Z3097 128),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4135,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1172 71),(R u101 Z2311 101),(R u121 Z3150 121)⟩,⟨(R u7 Z341 7),(R u30 (R u26 Z1505 26) 30),(R u57 Z2490 57),Z3547⟩,⟨(R u7 Z714 7),(R Z1791 u43 43),(R u37 Z2703 37),Z3929⟩,⟨(R u91 Z961 91),Z2011,Z2833,Z4014⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4158,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z1213 96),Z2345,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u1 Z392 1),(R u96 (R u91 Z1584 91) 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3651⟩,⟨(R u1 Z814 1),Z1866,Z2757,(R Z3954 u76 76)⟩,⟨Z1017,Z2060,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4079⟩⟩,⟨⟨Z179,(R u57 (R u26 Z1244 26) 57),Z2372,Z3317⟩,⟨(R (R (R Z489 u73 73) u76 76) u90 90),(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u52 52) u179 179),Z3750⟩,⟨Z876,(R u101 Z1895 101),Z2781,Z3974⟩,⟨(R Z1075 u69 69),(R (R Z2142 u58 58) u170 170),(R u121 Z2940 121),Z4099⟩⟩,⟨⟨Z293,(R u96 (R u91 Z1427 91) 96),(R u107 Z2409 107),Z3388⟩,⟨(R u30 Z668 30),Z1737,Z2681,Z3825⟩,⟨(R Z912 u90 90),(R u101 Z1936 101),Z2801,Z3994⟩,⟨(R Z1127 u94 94),(R u107 Z2252 107),(R u57 Z3110 57),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4139,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1182,(R u101 Z2320 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z360 u136 136),(R u30 (R u26 Z1517 26) 30),(R u57 Z2503 57),Z3604⟩,⟨Z765,Z1822,(R u101 Z2732 101),Z3937⟩,⟨Z973,Z2029,Z2853,Z4052⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4162,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1220,Z2354,(R Z3263 u123 123)⟩,⟨Z444,(R u91 Z1592 91),Z2570,Z3666⟩,⟨(R u65 Z843 65),(R u37 Z1873 37),Z2765,(R Z3958 u76 76)⟩,⟨Z1022,(R u57 Z2074 57),(R u57 Z2919 57),Z4084⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u121 (R u91 Z1274 91) 121),Z2376,Z3322⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),Z2632,Z3756⟩,⟨Z880,(R u101 Z1901 101),Z2788,Z3978⟩,⟨Z1089,Z2154,(R u121 Z2944 121),Z4103⟩⟩,⟨⟨(R u7 Z305 7),(R u30 Z1449 30),Z2437,Z3471⟩,⟨Z683,Z1752,Z2686,(R Z3895 u76 76)⟩,⟨Z917,(R u101 Z1940 101),Z2806,Z3998⟩,⟨(R u7 Z1137 7),Z2260,(R u57 Z3117 57),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4127,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1149 7),(R u37 Z2281 37),(R u121 Z3136 121)⟩,⟨(R u71 Z321 71),Z1493,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩,⟨Z696,Z1757,Z2692,Z3911⟩,⟨(R Z943 u27 27),(R u37 (R u7 Z1971 7) 37),Z2813,Z4006⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4151,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1198,Z2332,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u71 Z365 71),Z1553,(R u121 Z2525 121),Z3632⟩,⟨(R Z779 u32 32),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 Z2742 101),(R Z3946 u76 76)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2048,Z2859,Z4058⟩⟩,⟨⟨⟨Z156,Z4167,Z156,Z156⟩,(R u96 Z1225 96),Z2365,(R u128 (R u96 Z3303 96) 128)⟩,⟨(R u26 Z454 26),(R u128 (R u96 Z1642 96) 128),(R Z2589 u122 122),Z3696⟩,⟨(R u65 Z856 65),(R u37 Z1882 37),Z2770,Z3966⟩,⟨Z1050,(R u121 (R u107 Z2102 107) 121),(R u57 Z2924 57),Z4091⟩⟩,⟨⟨(R Z269 u5 5),(R u30 (R u26 Z1305 26) 30),Z2381,Z3352⟩,⟨(R Z620 u5 5),Z1726,(R Z2646 u123 123),Z3810⟩,⟨Z894,(R u37 Z1908 37),Z2794,Z3986⟩,⟨Z1106,(R Z2169 u122 122),Z3052,Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4131,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1167 71),(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨Z334,(R Z1497 u94 94),(R u128 Z2480 128),Z3524⟩,⟨(R Z703 u94 94),Z1763,Z2698,Z3921⟩,⟨(R u91 Z952 91),(R u101 (R u71 Z1997 71) 101),Z2824,Z4011⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4155,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1209,Z2342,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z369 71),(R u96 (R u91 Z1580 91) 96),Z2541,Z3641⟩,⟨(R u96 Z804 96),Z1860,Z2753,(R Z3950 u76 76)⟩,⟨Z1000,Z2055,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4062⟩⟩,⟨⟨Z161,Z1231,Z2369,(R u128 (R u96 Z3309 96) 128)⟩,⟨(R u26 Z460 26),(R u128 (R u96 Z1652 96) 128),(R Z2593 u122 122),Z3743⟩,⟨Z868,(R u101 Z1890 101),Z2777,Z3970⟩,⟨Z1058,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57),Z4095⟩⟩,⟨⟨Z290,(R u91 (R u75 Z1384 75) 91),Z2392,Z3384⟩,⟨Z652,Z1732,Z2677,Z3820⟩,⟨Z906,(R u37 Z1913 37),Z2798,Z3990⟩,⟨(R Z1123 u94 94),(R (R u107 Z2217 107) u123 123),(R (R Z3102 u122 122) u123 123),Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4136,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u71 Z1174 71),(R u101 Z2313 101),Z3155⟩,⟨(R u7 Z342 7),(R u30 (R u26 Z1506 26) 30),(R u57 Z2493 57),Z3550⟩,⟨(R u7 Z725 7),(R u107 Z1799 107),(R u37 Z2706 37),Z3931⟩,⟨(R Z966 u67 67),Z2025,Z2837,Z4015⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4159,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1215,Z2346,(R u128 Z3245 128)⟩,⟨(R (R Z410 u11 11) u137 137),(R u96 (R u91 Z1586 91) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3661⟩,⟨(R u1 Z823 1),Z1867,Z2758,(R Z3955 u76 76)⟩,⟨Z1018,Z2062,(R u128 Z2894 128),Z4080⟩⟩,⟨⟨Z180,(R u57 (R u26 Z1245 26) 57),Z2373,Z3318⟩,⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R u37 (R u1 Z1677 1) 37),(R (R Z2618 u52 52) u179 179),Z3752⟩,⟨Z877,(R u101 Z1896 101),Z2783,Z3975⟩,⟨Z1076,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2941 121),Z4100⟩⟩,⟨⟨(R Z295 u69 69),(R u91 Z1429 91),(R u107 Z2420 107),Z3390⟩,⟨Z679,Z1749,Z2682,Z3854⟩,⟨(R Z914 u90 90),(R u101 Z1937 101),Z2802,Z3995⟩,⟨(R Z1128 u94 94),(R u107 Z2254 107),(R u57 Z3111 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4147,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1183,(R u101 Z2322 101),(R u128 Z3186 128)⟩,⟨(R u71 Z361 71),(R u30 (R u26 Z1518 26) 30),Z2511,Z3608⟩,⟨Z769,Z1831,(R u101 Z2734 101),(R Z3939 u76 76)⟩,⟨Z976,Z2030,Z2855,Z4053⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4163,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1221,Z2356,(R u128 (R u96 Z3294 96) 128)⟩,⟨Z447,Z1594,Z2573,Z3668⟩,⟨(R u65 Z845 65),(R u37 Z1874 37),Z2766,(R Z3959 u76 76)⟩,⟨Z1023,(R u57 Z2083 57),(R u57 Z2920 57),Z4085⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u121 (R u91 Z1276 91) 121),Z2377,Z3324⟩,⟨(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R Z2641 u123 123),Z3757⟩,⟨(R u26 Z882 26),(R u101 (R Z1904 u69 69) 101),Z2790,Z3979⟩,⟨(R u30 Z1091 30),(R Z2164 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4104⟩⟩,⟨⟨(R u7 Z311 7),(R Z1473 u157 157),Z2439,Z3472⟩,⟨Z685,Z1753,Z2687,Z3897⟩,⟨Z918,(R u101 Z1941 101),Z2807,Z4001⟩,⟨(R u7 Z1139 7),Z2263,(R u57 Z3118 57),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4128,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1158 71),(R u37 Z2284 37),(R u121 Z3137 121)⟩,⟨(R u71 Z322 71),(R Z1494 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩,⟨(R Z699 u94 94),Z1758,Z2693,Z3912⟩,⟨(R u91 Z945 91),(R u37 (R u7 Z1973 7) 37),Z2815,Z4007⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1201,Z2335,Z3211⟩,⟨(R u71 Z366 71),Z1568,(R u121 Z2529 121),Z3633⟩,⟨(R Z782 u32 32),Z1846,(R u101 Z2745 101),(R Z3947 u76 76)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2049,Z2862,Z4059⟩⟩,⟨⟨Z158,(R u96 Z1226 96),Z2366,(R u128 (R u96 Z3305 96) 128)⟩,⟨Z455,(R u96 Z1649 96),Z2590,Z3701⟩,⟨Z859,(R u37 Z1885 37),Z2771,Z3967⟩,⟨Z1051,Z2117,(R u57 Z2925 57),Z4092⟩⟩,⟨⟨Z284,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2382,Z3359⟩,⟨Z635,Z1727,Z2674,Z3811⟩,⟨Z897,(R u37 Z1910 37),Z2795,Z3987⟩,⟨Z1108,(R u107 (R u75 Z2205 75) 107),(R u128 Z3095 128),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4133,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1169 71),(R u101 Z2307 101),(R u121 Z3144 121)⟩,⟨(R u7 Z339 7),(R Z1498 u94 94),Z2483,Z3545⟩,⟨(R Z704 u94 94),Z1765,Z2699,Z3925⟩,⟨(R u91 Z954 91),(R u101 (R u71 Z1999 71) 101),Z2829,Z4012⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4156,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1210 96),Z2343,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z370 71),(R u96 Z1581 96),Z2551,Z3644⟩,⟨(R (R Z806 u76 76) u79 79),Z1864,Z2754,(R Z3951 u76 76)⟩,⟨Z1003,Z2056,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4063⟩⟩,⟨⟨Z163,Z1235,Z2370,(R u128 (R u96 Z3310 96) 128)⟩,⟨Z484,(R u96 (R Z1653 u94 94) 96),Z2594,Z3745⟩,⟨(R u26 Z873 26),(R u101 Z1891 101),Z2778,Z3971⟩,⟨Z1067,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4096⟩⟩,⟨⟨Z291,(R (R u91 Z1389 91) u123 123),(R Z2404 u43 43),Z3385⟩,⟨Z653,Z1734,Z2679,Z3821⟩,⟨Z909,(R u101 Z1933 101),Z2799,Z3992⟩,⟨(R Z1124 u94 94),(R u107 Z2250 107),Z3105,Z4114⟩⟩⟩,⟨⟨⟨⟨Z35,Z4137,Z35,Z35⟩,(R u71 Z1175 71),(R u101 Z2316 101),Z3158⟩,⟨(R u7 Z343 7),(R u30 (R u26 Z1507 26) 30),(R u57 Z2497 57),Z3601⟩,⟨Z758,(R Z1814 u67 67),(R Z2722 u181 181),Z3933⟩,⟨Z970,Z2026,Z2843,Z4016⟩⟩,⟨⟨⟨Z87,Z4160,Z87,Z87⟩,(R u96 Z1217 96),Z2348,(R u128 Z3246 128)⟩,⟨Z440,(R u96 Z1588 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3663⟩,⟨(R Z833 u145 145),Z1868,Z2760,(R Z3956 u76 76)⟩,⟨Z1020,Z2064,(R u128 Z2896 128),Z4082⟩⟩,⟨⟨Z183,(R u57 Z1253 57),Z2374,Z3319⟩,⟨Z557,(R u37 (R u1 Z1678 1) 37),(R (R Z2619 u52 52) u179 179),Z3753⟩,⟨(R u26 Z878 26),(R u101 Z1898 101),Z2784,Z3976⟩,⟨(R u30 Z1078 30),Z2145,(R u121 Z2942 121),Z4101⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1438 96),(R Z2432 u79 79),Z3443⟩,⟨Z680,Z1750,Z2683,Z3866⟩,⟨(R Z915 u90 90),(R u101 Z1938 101),Z2803,Z3996⟩,⟨Z1129,(R u107 Z2255 107),(R u57 Z3112 57),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1189,Z2325,(R u128 Z3187 128)⟩,⟨(R u71 Z362 71),(R u30 (R u26 Z1519 26) 30),(R u121 Z2516 121),Z3610⟩,⟨Z771,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 Z2736 101),(R Z3940 u76 76)⟩,⟨Z982,Z2031,Z2856,Z4054⟩⟩,⟨⟨⟨Z141,Z4164,Z141,Z141⟩,(R u96 Z1222 96),Z2359,(R u128 (R u96 Z3297 96) 128)⟩,⟨(R u26 Z450 26),(R u91 Z1597 91),Z2579,Z3670⟩,⟨(R u65 Z847 65),(R u37 Z1875 37),Z2767,Z3960⟩,⟨Z1032,(R Z2086 u43 43),(R u57 Z2921 57),Z4086⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u121 Z1279 121),Z2378,Z3325⟩,⟨(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),(R Z2642 u123 123),Z3769⟩,⟨(R u26 Z884 26),Z1905,Z2791,Z3980⟩,⟨(R u30 Z1094 30),(R Z2166 u122 122),(R u57 Z3000 57),Z4105⟩⟩,⟨⟨(R u7 Z312 7),Z1487,Z2444,Z3475⟩,⟨Z687,Z1754,Z2688,Z3899⟩,⟨Z921,Z1957,Z2808,Z4003⟩,⟨(R u7 Z1143 7),(R Z2275 u76 76),(R u57 Z3123 57),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4129,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1161 71),(R u37 Z2287 37),(R u121 Z3138 121)⟩,⟨(R u71 Z332 71),(R Z1495 u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3506⟩,⟨(R Z701 u94 94),Z1760,Z2694,Z3915⟩,⟨Z947,(R u37 (R u7 Z1974 7) 37),Z2817,Z4008⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4153,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1203 u32 32),Z2340,Z3225⟩,⟨(R u71 Z367 71),Z1569,(R u121 Z2532 121),Z3635⟩,⟨(R u96 Z798 96),Z1847,(R u101 Z2746 101),(R Z3948 u76 76)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2050,Z2863,Z4060⟩⟩,⟨⟨Z159,Z1227,Z2367,(R u128 (R u96 Z3306 96) 128)⟩,⟨(R u26 Z456 26),(R u128 (R u96 Z1650 96) 128),(R Z2591 u122 122),Z3703⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),Z2772,Z3968⟩,⟨Z1054,Z2126,(R u57 Z2926 57),Z4093⟩⟩,⟨⟨Z285,(R u91 (R u75 Z1375 75) 91),Z2385,Z3375⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1728,Z2675,Z3813⟩,⟨Z902,(R u37 Z1911 37),Z2796,Z3988⟩,⟨Z1109,(R u107 (R u75 Z2211 75) 107),(R u128 Z3096 128),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1171 71),(R u101 Z2310 101),(R u121 Z3149 121)⟩,⟨(R u7 Z340 7),Z1499,Z2488,Z3546⟩,⟨(R u7 Z713 7),(R Z1787 u43 43),Z2700,Z3927⟩,⟨(R u91 Z958 91),(R u101 (R u71 Z2000 71) 101),Z2832,Z4013⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4157,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1212,Z2344,(R (R Z3235 u64 64) u191 191)⟩,⟨Z386,(R u96 Z1583 96),Z2560,Z3645⟩,⟨Z811,Z1865,Z2755,(R Z3953 u76 76)⟩,⟨Z1011,Z2058,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4064⟩⟩,⟨⟨Z164,(R u57 (R u26 Z1242 26) 57),Z2371,(R u128 Z3311 128)⟩,⟨(R (R (R Z487 u73 73) u76 76) u90 90),(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u52 52) u179 179),Z3746⟩,⟨(R u26 Z875 26),(R u101 Z1892 101),Z2780,Z3973⟩,⟨(R Z1072 u69 69),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2939 121),Z4098⟩⟩,⟨⟨Z292,(R u96 (R u91 Z1425 91) 96),(R Z2408 u43 43),Z3386⟩,⟨(R u30 Z664 30),Z1735,Z2680,Z3823⟩,⟨(R Z911 u90 90),(R u101 Z1934 101),Z2800,Z3993⟩,⟨(R Z1126 u94 94),(R u107 Z2251 107),(R u57 Z3106 57),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4138,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1177,(R u101 Z2317 101),(R u30 Z3178 30)⟩,⟨(R u7 Z344 7),(R u30 Z1509 30),(R u57 Z2499 57),Z3603⟩,⟨Z762,Z1818,(R u101 Z2729 101),Z3935⟩,⟨Z971,Z2028,Z2850,Z4051⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4161,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u96 Z1219 96),Z2353,Z3251⟩,⟨(R u26 Z443 26),(R u91 Z1590 91),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3665⟩,⟨(R u65 Z840 65),Z1869,Z2764,(R Z3957 u76 76)⟩,⟨Z1021,(R u57 Z2070 57),Z2908,Z4083⟩⟩,⟨⟨Z186,(R u57 Z1254 57),Z2375,Z3321⟩,⟨(R (R (R Z568 u11 11) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2630,Z3754⟩,⟨(R u26 Z879 26),(R u101 Z1899 101),Z2786,Z3977⟩,⟨(R u30 Z1087 30),Z2148,(R u121 Z2943 121),Z4102⟩⟩,⟨⟨(R u7 Z303 7),Z1447,Z2435,Z3469⟩,⟨Z682,Z1751,Z2685,Z3868⟩,⟨(R Z916 u90 90),(R u101 Z1939 101),Z2805,Z3997⟩,⟨(R u7 Z1135 7),(R u107 Z2257 107),(R u57 Z3116 57),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4149,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1194,Z2329,Z3192⟩,⟨(R u71 Z363 71),(R u30 Z1520 30),(R u121 Z2519 121),Z3612⟩,⟨Z773,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 Z2738 101),(R Z3941 u76 76)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2033,Z2857,Z4055⟩⟩,⟨⟨⟨Z153,Z4165,Z153,Z153⟩,(R u96 Z1223 96),Z2361,(R u128 (R u96 Z3299 96) 128)⟩,⟨(R u26 Z452 26),(R u128 (R u96 Z1639 96) 128),Z2583,Z3690⟩,⟨(R u65 Z849 65),(R u37 Z1876 37),Z2768,Z3961⟩,⟨(R Z1044 u5 5),(R u121 (R u107 Z2093 107) 121),(R u57 Z2922 57),Z4089⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),(R u30 (R u26 Z1293 26) 30),Z2379,Z3327⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1712,(R Z2644 u123 123),Z3771⟩,⟨Z887,(R u37 Z1906 37),Z2792,Z3983⟩,⟨(R Z1099 u150 150),(R Z2167 u122 122),(R u57 Z3001 57),Z4107⟩⟩,⟨⟨(R u7 Z314 7),Z1489,Z2450,Z3496⟩,⟨Z691,Z1755,Z2689,Z3901⟩,⟨Z924,Z1958,Z2810,Z4004⟩,⟨(R u7 Z1146 7),Z2276,(R u57 Z3124 57),Z4125⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434379 ok2434379)
