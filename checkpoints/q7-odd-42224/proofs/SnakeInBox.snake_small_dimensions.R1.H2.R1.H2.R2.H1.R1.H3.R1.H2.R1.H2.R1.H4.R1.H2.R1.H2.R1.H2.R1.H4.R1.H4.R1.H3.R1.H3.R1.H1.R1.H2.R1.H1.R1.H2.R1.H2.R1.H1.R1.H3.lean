import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2470949 : Store4 := (node (node (node (node (node (lf 1335429) (lf 101717107974313) (lf 7047258153) (lf 125356540198966)) (node (lf 119309428072601) (lf 112713432342661) (lf 508967238281003088) (lf 119309428072601)) (node (lf 55528894308389) (lf 64877092331602) (lf 2056427) (lf 55528894308389)) (node (lf 16040468655) (lf 123710025179345) (lf 1245208) (lf 16040468655))) (node (node (lf 756688309946753156) (lf 137451705614506) (lf 1049465172316979368) (lf 126457259802696)) (node (lf 51131384602653) (lf 468422745127460932) (lf 1007715) (lf 51131384602653)) (node (lf 100616656707747) (lf 5973401625) (lf 141304358887647) (lf 100616656707747)) (node (lf 132504104607919) (lf 15772459235) (lf 98966247473176) (lf 132504104607919))) (node (node (lf 11879456905) (lf 106115691372703) (lf 13429734148749317144652) (lf 139653278580836)) (node (lf 14966579355) (lf 7315497029) (lf 1728691) (lf 14966579355)) (node (lf 92919941079177) (lf 1794139) (lf 141304224686273) (lf 92919941079177)) (node (lf 12148170899) (lf 1044961022799544484) (lf 117658213859356) (lf 12148170899))) (node (node (lf 118207768879251) (lf 35738154827808) (lf 1957999) (lf 118207768879251)) (node (lf 88521223381137) (lf 1008921229187940496) (lf 16577781975) (lf 88521223381137)) (node (lf 1925291) (lf 69825364451415) (lf 3277117) (lf 1925291)) (node (lf 12349513892) (lf 9076870067985174806694) (lf 138549740404776) (lf 12349513892)))) (node (node (node (lf 13221568645) (lf 101717107875993) (lf 62129453998121) (lf 139650191573046)) (node (lf 7969822190145161576584) (lf 15369609413) (lf 132507192107217) (lf 7969822190145161576584)) (node (lf 125905424130211) (lf 119311441649815) (lf 68727664902204) (lf 125905424130211)) (node (lf 12819226791) (lf 141302345441441) (lf 1490998) (lf 12819226791))) (node (node (lf 17985798157) (lf 35738221977629) (lf 7315742819) (lf 125358687682646)) (node (lf 88521223397517) (lf 7969930299079227113608) (lf 811059) (lf 88521223397517)) (node (lf 127005875314855) (lf 5973286937) (lf 9445881521099734106302) (lf 127005875314855)) (node (lf 12953460881) (lf 15772442787) (lf 117657945423896) (lf 12953460881))) (node (node (lf 14027202705) (lf 12819292335) (lf 15906726117) (lf 138554572243056)) (node (lf 8191210140627843104918) (lf 14027432077) (lf 974951) (lf 8191210140627843104918)) (node (lf 128104984289445) (lf 14698569883) (lf 1157564759124345024) (lf 128104984289445)) (node (lf 1466531) (lf 531485236149411938) (lf 131951865233436) (lf 1466531))) (node (node (lf 118209782145171) (lf 869299194036617376) (lf 132507192090855) (lf 118209782145171)) (node (lf 123705863938193) (lf 1728659) (lf 8523849851) (lf 123705863938193)) (node (lf 11879669901) (lf 140202833862815) (lf 3244363) (lf 11879669901)) (node (lf 7919296562) (lf 57731273498697) (lf 109963242962996) (lf 7919296562)))) (node (node (node (lf 92918464454789) (lf 106115288604825) (lf 128108608659625) (lf 125357211287616)) (node (lf 10671595675) (lf 1026932878649892996) (lf 9445818464107210014896) (lf 10671595675)) (node (lf 11342749829) (lf 9076798002144061571222) (lf 140754468946156) (lf 11342749829)) (node (lf 1450033) (lf 1153045214564843680) (lf 1835104) (lf 1450033))) (node (node (lf 10537246853) (lf 1423172670715232284) (lf 9224444023324234498218) (lf 139652339056726)) (node (lf 10537353356) (lf 181426532859980) (lf 2023651) (lf 10537353356)) (node (lf 819750800968704162) (lf 123709622509769) (lf 9408965512754617893054) (lf 819750800968704162)) (node (lf 132504104607913) (lf 59930430971941) (lf 131951596797976) (lf 132504104607913))) (node (node (lf 12013756563) (lf 17114325151) (lf 16175177957) (lf 12013756563)) (node (lf 53330676293661) (lf 62128917192777) (lf 8523800663) (lf 53330676293661)) (node (lf 8560118005452542083208) (lf 68725718605853) (lf 3285391) (lf 8560118005452542083208)) (node (lf 33538661720085) (lf 131407143526567) (lf 100066832859176) (lf 33538661720085))) (node (node (lf 1253401) (lf 9445602264933327044768) (lf 140203907735727) (lf 1253401)) (node (lf 123708011454617) (lf 14497235140) (lf 8523833435) (lf 123708011454617)) (node (lf 15906152589) (lf 1008928926708973726) (lf 3277149) (lf 15906152589)) (node (lf 135802505322647) (lf 62129454243881) (lf 126455917625396) (lf 135802505322647)))) (node (node (node (lf 92919001391241) (lf 864792845361676440) (lf 132506789388489) (lf 139650862661696)) (node (lf 10671579283) (lf 15436792007) (lf 9445818463007429755056) (lf 10671579283)) (node (lf 12148056197) (lf 1777753) (lf 2089087) (lf 12148056197)) (node (lf 12953460911) (lf 6913040483) (lf 2064508) (lf 12953460911))) (node (node (lf 1433745) (lf 12953575599) (lf 68726792478821) (lf 138553498501216)) (node (lf 12819112095) (lf 15705260236) (lf 2056403) (lf 12819112095)) (node (lf 57177826205732) (lf 15101272217) (lf 141304358904033) (lf 57177826205732)) (node (lf 3691421747) (lf 468429893160960036) (lf 98966515908636) (lf 3691421747))) (node (node (lf 151734483877909) (lf 1581121) (lf 16980484325) (lf 151734483877909)) (node (lf 123705863954589) (lf 132506252353737) (lf 7986667575) (lf 123705863954589)) (node (lf 11745452195) (lf 12839366271999406604316) (lf 3326229) (lf 11745452195)) (node (lf 101167217918116) (lf 9076870068535266394278) (lf 123156577386536) (lf 101167217918116))) (node (node (lf 48380659310612) (lf 178125984563269) (lf 1144046262788374702) (lf 48380659310612)) (node (lf 11476983971) (lf 1769668) (lf 2072827) (lf 11476983971)) (node (lf 129753781928076) (lf 53332689952801) (lf 3211631) (lf 129753781928076)) (node (lf 9076626847213796245654) (lf 7584161893) (lf 105565330604086) (lf 9076626847213796245654))))) (node (node (node (node (lf 1335443) (lf 101717107974297) (lf 57731139051561) (lf 126456051843126)) (node (lf 828750302635278472) (lf 15369576645) (lf 508967238281003056) (lf 828750302635278472)) (node (lf 160535408869413) (lf 64877494992983) (lf 2056411) (lf 160535408869413)) (node (lf 11745452199) (lf 123710025179297) (lf 1277980) (lf 11745452199))) (node (node (lf 900803498022609028) (lf 137451705614490) (lf 1080992019110232232) (lf 131954818023496)) (node (lf 51131384569877) (lf 119310502125765) (lf 1007699) (lf 51131384569877)) (node (lf 127004935774371) (lf 6510288969) (lf 141304358756543) (lf 127004935774371)) (node (lf 12953460905) (lf 15369789603) (lf 100065759117336) (lf 12953460905))) (node (node (lf 14026940553) (lf 140200686117047) (lf 132507057873125) (lf 131956831289446)) (node (lf 12819095703) (lf 7315628109) (lf 1126035161941164210) (lf 12819095703)) (node (lf 128104447402149) (lf 6376104027) (lf 141304224555201) (lf 128104447402149)) (node (lf 1499315) (lf 1062975421309026468) (lf 123155772080156) (lf 1499315))) (node (node (lf 100615985504407) (lf 141300197744825) (lf 69826572574827) (lf 100615985504407)) (node (lf 106113677893785) (lf 1728595) (lf 16577781943) (lf 106113677893785)) (node (lf 129204361715875) (lf 1576312652513886294) (lf 3350935) (lf 129204361715875)) (node (lf 1499191) (lf 1908841) (lf 139649252048936) (lf 1499191)))) (node (node (node (lf 11074117765) (lf 106115288703145) (lf 7047028777) (lf 109964048269376)) (node (lf 972878685320454280) (lf 13758931077) (lf 141303419363561) (lf 972878685320454280)) (node (lf 12148056227) (lf 122609976533143) (lf 68727664771132) (lf 12148056227)) (node (lf 16040452263) (lf 1153045214564909264) (lf 1572928) (lf 16040452263))) (node (node (lf 86321394720901) (lf 68723839311925) (lf 4501501009324950700074) (lf 126458199326806)) (node (lf 87971467575436) (lf 8560262138234951729288) (lf 679987) (lf 87971467575436)) (node (lf 100617059360931) (lf 15101272279) (lf 9445881521099733975230) (lf 100617059360931)) (node (lf 16174817457) (lf 1053968771944571042) (lf 123155503644696) (lf 16174817457))) (node (node (lf 7674638256168252833928) (lf 12819292319) (lf 16980484331) (lf 139654083887216)) (node (lf 1318945) (lf 15906480325) (lf 974935) (lf 1318945)) (node (lf 6789194545579406164104) (lf 16846119067) (lf 1157564759124213952) (lf 6789194545579406164104)) (node (lf 1466515) (lf 64878166204514) (lf 138548935098396) (lf 1466515))) (node (node (lf 118209782210711) (lf 1153027620231119024) (lf 140203907735787) (lf 118209782210711)) (node (lf 123708011454621) (lf 14698602707) (lf 8389615723) (lf 123708011454621)) (node (lf 11476967565) (lf 140202699612375) (lf 3260747) (lf 11476967565)) (node (lf 7919353911) (lf 57731273498665) (lf 117659824472116) (lf 7919353911)))) (node (node (node (lf 92919001325701) (lf 864792845495992488) (lf 132506789404873) (lf 126456722931776)) (node (lf 120407194837147) (lf 127008023060679) (lf 8892402629997261095088) (lf 120407194837147)) (node (lf 15369314469) (lf 9076770979996205891734) (lf 17181942010) (lf 15369314469)) (node (lf 62126769446953) (lf 9445746397715736690848) (lf 1867876) (lf 62126769446953))) (node (node (lf 13758603405) (lf 1564735) (lf 1941613) (lf 125359358771296)) (node (lf 10738704524) (lf 1794253) (lf 2023635) (lf 10738704524)) (node (lf 1035923583082487970) (lf 123709622509721) (lf 141304359002353) (lf 1035923583082487970)) (node (lf 132503030800529) (lf 59930162274341) (lf 138548666662936) (lf 132503030800529))) (node (node (lf 14161240211) (lf 140200551833775) (lf 139104396091597) (lf 14161240211)) (node (lf 53330676293657) (lf 132506252353741) (lf 8523800631) (lf 53330676293657)) (node (lf 8560118009301034123400) (lf 68725987057741) (lf 3260685) (lf 8560118009301034123400)) (node (lf 32988906012708) (lf 127008828350631) (lf 105564391079976) (lf 32988906012708))) (node (node (lf 48380659310612) (lf 1153027619828400288) (lf 140203773485287) (lf 48380659310612)) (node (lf 123708011454609) (lf 1769682) (lf 17114833147) (lf 123708011454609)) (node (lf 96768433094796) (lf 1144037465621479582) (lf 3277151) (lf 96768433094796)) (node (lf 7010591510958326464662) (lf 7047274569) (lf 131953475846196) (lf 7010591510958326464662)))) (node (node (node (lf 110511187435657) (lf 12819194011) (lf 132506789388457) (lf 117661166649416)) (node (lf 14698111123) (lf 468422745127460932) (lf 1007735) (lf 14698111123)) (node (lf 15369412773) (lf 6510288983) (lf 572024230805094494) (lf 15369412773)) (node (lf 16174686383) (lf 7181475939) (lf 2080894) (lf 16174686383))) (node (node (lf 11678236816) (lf 12953575583) (lf 68727060930661) (lf 126459138850916)) (node (lf 14966595743) (lf 1679437) (lf 2056371) (lf 14966595743)) (node (lf 6979657764) (lf 14564270233) (lf 141304358904001) (lf 6979657764)) (node (lf 12282405043) (lf 486445941139210276) (lf 100066027552796) (lf 12282405043))) (node (node (lf 151736094490645) (lf 35738289143856) (lf 15906676941) (lf 151736094490645)) (node (lf 106113677910169) (lf 132505178546321) (lf 17114783975) (lf 106113677910169)) (node (lf 1433771) (lf 1826911) (lf 3227941) (lf 1433771)) (node (lf 12349513906) (lf 8781695141208057757862) (lf 125355600674856) (lf 12349513906))) (node (node (lf 88520954929289) (lf 178127595208773) (lf 1144045712696983726) (lf 88520954929289)) (node (lf 12013854883) (lf 1761367) (lf 17114816747) (lf 12013854883)) (node (lf 129754184581260) (lf 436900847076180000) (lf 3285391) (lf 129754184581260)) (node (lf 9076653869361651826838) (lf 62129454227529) (lf 109963377180726) (lf 9076653869361651826838))))) (node (node (node (node (lf 10872832132) (lf 106115288719529) (lf 7584161865) (lf 131953610063926)) (node (lf 972878685320454294) (lf 13490495621) (lf 508967238012370992) (lf 972878685320454294)) (node (lf 11342749859) (lf 122610110881991) (lf 2072701) (lf 11342749859)) (node (lf 12819226795) (lf 123710025113761) (lf 1376296) (lf 12819226795))) (node (node (lf 900812294115631236) (lf 137451705548954) (lf 1080992018976014504) (lf 138551887888456)) (node (lf 3394471143134332141588) (lf 128107668906181) (lf 1007667) (lf 3394471143134332141588)) (node (lf 100617059377319) (lf 53332287234073) (lf 140204578824383) (lf 100617059377319)) (node (lf 11879653521) (lf 15772475619) (lf 105563317338136) (lf 11879653521))) (node (node (lf 11879587985) (lf 140200686117039) (lf 139104396091627) (lf 138553901154406)) (node (lf 14966579351) (lf 14027432133) (lf 2023543) (lf 14966579351)) (node (lf 97318121824393) (lf 6241869907) (lf 141303419248833) (lf 97318121824393)) (node (lf 12282388643) (lf 1062977070777794724) (lf 125354795368476) (lf 12282388643))) (node (node (lf 118208171548823) (lf 141300197744817) (lf 69826572574823) (lf 118208171548823)) (node (lf 123705863938201) (lf 1761491) (lf 16577650871) (lf 123705863938201)) (node (lf 15771984035) (lf 140202833862875) (lf 3227973) (lf 15771984035)) (node (lf 64875347238962) (lf 62129454243941) (lf 100067638165556) (lf 64875347238962)))) (node (node (node (lf 13221601413) (lf 106115288703129) (lf 132506789404901) (lf 117660629778496)) (node (lf 1269787) (lf 125907840311429) (lf 132507192074449) (lf 1269787)) (node (lf 15369281699) (lf 9076798002144061571270) (lf 68726725247036) (lf 15369281699)) (node (lf 16040583343) (lf 1013431976446263456) (lf 1638472) (lf 16040583343))) (node (node (lf 10537279629) (lf 68723839311901) (lf 15906726059) (lf 131955757547606)) (node (lf 10738704538) (lf 8560262142083443769480) (lf 549504032302579762) (lf 10738704538)) (node (lf 127005875298467) (lf 14564384969) (lf 9445881521099197104318) (lf 127005875298467)) (node (lf 16174686353) (lf 1876069) (lf 125354526933016) (lf 16174686353))) (node (node (lf 10403111059) (lf 17114325175) (lf 139104396091621) (lf 139654889193596)) (node (lf 35736342732825) (lf 13758931085) (lf 974903) (lf 35736342732825)) (node (lf 8560118009301034123428) (lf 1126021967331868826) (lf 1157564758318907584) (lf 8560118009301034123428)) (node (lf 1482805) (lf 64878568865895) (lf 139648446742556) (lf 1482805))) (node (node (lf 963857191877664914) (lf 1153027620231119008) (lf 140203907735783) (lf 963857191877664914)) (node (lf 106113677861009) (lf 14430134419) (lf 8389615707) (lf 106113677861009)) (node (lf 15906201765) (lf 140202699612319) (lf 3293515) (lf 15906201765)) (node (lf 105015777091735) (lf 7584161895) (lf 123157382692916) (lf 105015777091735)))) (node (node (node (lf 110511187370117) (lf 833265998702641304) (lf 132506789404841) (lf 131954281152576)) (node (lf 10537361555) (lf 14362935495) (lf 9445818464107209818288) (lf 10537361555)) (node (lf 99517145063557) (lf 9076798002144061472918) (lf 16980590828) (lf 99517145063557)) (node (lf 167133284016168) (lf 1153045214162190496) (lf 1884262) (lf 167133284016168))) (node (node (lf 918820095555379332) (lf 69823350956087) (lf 62129722712165) (lf 126458870415456)) (node (lf 10805829787) (lf 1925325) (lf 2023603) (lf 10805829787)) (node (lf 1035927981531652258) (lf 119311441666201) (lf 141304359002337) (lf 1035927981531652258)) (node (lf 132504104607889) (lf 486445941139456068) (lf 139648178307096) (lf 132504104607889))) (node (node (lf 945853788618670227) (lf 140200551833759) (lf 16980517101) (lf 945853788618670227)) (node (lf 88521357631641) (lf 123709085556881) (lf 7986798679) (lf 88521357631641)) (node (lf 8560118009301034107016) (lf 68725987057693) (lf 3227925) (lf 8560118009301034107016)) (node (lf 32988906012692) (lf 131407143297191) (lf 109962437656616) (lf 32988906012692))) (node (node (lf 5905784852) (lf 1613893) (lf 140203773452463) (lf 5905784852)) (node (lf 7084274890716363292816) (lf 14497235140) (lf 16980599019) (lf 7084274890716363292816)) (node (lf 129754184630436) (lf 1144037465621446814) (lf 3318163) (lf 129754184630436)) (node (lf 9076653869361651925158) (lf 7047274537) (lf 138550545711156) (lf 9076653869361651925158)))) (node (node (node (lf 110512261177481) (lf 12013887643) (lf 128108474212521) (lf 123158724870216)) (node (lf 981871590655615122) (lf 57180510822468) (lf 974947) (lf 981871590655615122)) (node (lf 15369281669) (lf 5973401673) (lf 572024230805094462) (lf 15369281669)) (node (lf 106114751783081) (lf 7181492323) (lf 85772107743256) (lf 106114751783081))) (node (node (lf 14026940557) (lf 17114341567) (lf 68727060930637) (lf 131956697071716)) (node (lf 10671579287) (lf 7315529805) (lf 1859795) (lf 10671579287)) (node (lf 6979715113) (lf 123709622395033) (lf 141304358772929) (lf 6979715113)) (node (lf 1482931) (lf 1062977070778040516) (lf 105563585773596) (lf 1482931))) (node (node (lf 87421443301523) (lf 35738289143840) (lf 16980484301) (lf 87421443301523)) (node (lf 123705863954585) (lf 132506252353681) (lf 17114783959) (lf 123705863954585)) (node (lf 1400995) (lf 69825498701915) (lf 3260715) (lf 1400995)) (node (lf 101167217918116) (lf 9076843046387410583718) (lf 126455112319016) (lf 101167217918116))) (node (node (lf 119307817394327) (lf 13758963909) (lf 1974385) (lf 119307817394327)) (node (lf 8338730055520019054755) (lf 531476438982516818) (lf 17114816731) (lf 8338730055520019054755)) (node (lf 11879702695) (lf 436900846807679008) (lf 3252619) (lf 11879702695)) (node (lf 9076653868811560468630) (lf 62129454227497) (lf 117659958689846) (lf 9076653868811560468630))))) (node (node (node (node (lf 11074084997) (lf 106115288719513) (lf 7584161833) (lf 138550679928886)) (node (lf 972878684850667656) (lf 125907571875973) (lf 508966138500743216) (lf 972878684850667656)) (node (lf 99517145063587) (lf 122610110881943) (lf 68727664902236) (lf 99517145063587)) (node (lf 16040452267) (lf 123709622460577) (lf 1474612) (lf 16040452267))) (node (node (lf 900812294652502148) (lf 137450900242586) (lf 7449976939) (lf 123159664394326)) (node (lf 3394471143134332141580) (lf 8560262142083443769540) (lf 811091) (lf 3394471143134332141580)) (node (lf 127005338443943) (lf 6510288921) (lf 9445881521099734106334) (lf 127005338443943)) (node (lf 16174686377) (lf 15504007331) (lf 109961363914776) (lf 16174686377))) (node (node (lf 14027071633) (lf 140200686117023) (lf 16175177963) (lf 139653412798566)) (node (lf 14966841503) (lf 15906513101) (lf 1040503) (lf 14966841503)) (node (lf 97318121808009) (lf 14967070875) (lf 1157564759124345056) (lf 97318121808009)) (node (lf 12282388627) (lf 1892455) (lf 126454307012636) (lf 12282388627))) (node (node (lf 118209782161559) (lf 106115288670369) (lf 1648379043718709350) (lf 118209782161559)) (node (lf 106113677893777) (lf 1794259) (lf 2056315) (lf 106113677893777)) (node (lf 11879669925) (lf 140202833862871) (lf 3195211) (lf 11879669925)) (node (lf 64875347238962) (lf 7047274597) (lf 105565196386356) (lf 64875347238962)))) (node (node (node (lf 13221798021) (lf 101716973658265) (lf 128108608659657) (lf 123158187999296)) (node (lf 87421711769747) (lf 15369543813) (lf 9445818464107210014928) (lf 87421711769747)) (node (lf 12148088997) (lf 8191327264458147414166) (lf 140754468946156) (lf 12148088997)) (node (lf 8781505959783715651750) (lf 1153045214564909216) (lf 1753174) (lf 8781505959783715651750))) (node (node (lf 13758505101) (lf 68723570810909) (lf 16040943787) (lf 138552827412566)) (node (lf 87971467575436) (lf 8560262142083443753096) (lf 2056439) (lf 87971467575436)) (node (lf 127005875364007) (lf 14564384921) (lf 9445881518900173848766) (lf 127005875364007)) (node (lf 106114751733905) (lf 59930162520101) (lf 126454038577176) (lf 106114751733905))) (node (node (lf 12013723795) (lf 17114325167) (lf 132507057823949) (lf 12013723795)) (node (lf 53328528777241) (lf 1712209) (lf 8523800679) (lf 53328528777241)) (node (lf 8560081976655523119240) (lf 68725987057755) (lf 1157563658807279808) (lf 8560081976655523119240)) (node (lf 29140480991253) (lf 131407277777095) (lf 98967321215016) (lf 29140480991253))) (node (node (lf 963870386419851410) (lf 1153027620231053472) (lf 132507192058031) (lf 963870386419851410)) (node (lf 123705863905425) (lf 14698569875) (lf 8523833451) (lf 123705863905425)) (node (lf 15906201741) (lf 140202699579551) (lf 3342667) (lf 15906201741)) (node (lf 105015642742935) (lf 62129454243913) (lf 125356405981236) (lf 105015642742935)))) (node (node (node (lf 110512261111941) (lf 864792845495894168) (lf 128108608430249) (lf 138551351017536)) (node (lf 14698127515) (lf 15436677319) (lf 9445818464106941382832) (lf 14698127515)) (node (lf 125905424130181) (lf 9076798001593970114710) (lf 17181941996) (lf 125905424130181)) (node (lf 11879702697) (lf 1859683) (lf 1966192) (lf 11879702697))) (node (node (lf 1302673) (lf 12953575607) (lf 68727060930667) (lf 131956428636256)) (node (lf 10805829783) (lf 1925339) (lf 2056419) (lf 10805829783)) (node (lf 1384489) (lf 15101272265) (lf 141304359002305) (lf 1384489)) (node (lf 1466419) (lf 486445941139456036) (lf 92369446043676) (lf 1466419))) (node (node (lf 29139004497941) (lf 9371810785588483047582) (lf 16175177933) (lf 29139004497941)) (node (lf 106113677910173) (lf 132505178579089) (lf 7986798647) (lf 106113677910173)) (node (lf 2441259) (lf 68725718491165) (lf 3277077) (lf 2441259)) (node (lf 32988905898004) (lf 9076870068535266394310) (lf 117659019165736) (lf 32988905898004))) (node (node (lf 5905842201) (lf 55530505183301) (lf 1080995317913796782) (lf 5905842201)) (node (lf 11208532131) (lf 1720516) (lf 16980599003) (lf 11208532131)) (node (lf 129754184630412) (lf 1843297) (lf 3309933) (lf 129754184630412)) (node (lf 9076653869361651925142) (lf 57731273269289) (lf 139650057355316) (lf 9076653869361651925142)))) (node (node (node (lf 110512261243017) (lf 104465551409306) (lf 132506789159081) (lf 125357748158536)) (node (lf 1286173) (lf 57180510879817) (lf 974899) (lf 1286173)) (node (lf 96218610196643) (lf 48934106505241) (lf 572024230804963390) (lf 96218610196643)) (node (lf 132503030849705) (lf 15504023779) (lf 92369177608216) (lf 132503030849705))) (node (node (lf 10805715081) (lf 106115691372719) (lf 68726792429645) (lf 138553766936676)) (node (lf 12819095707) (lf 6241755205) (lf 1859763) (lf 12819095707)) (node (lf 57177826205732) (lf 1008925627905540248) (lf 141304224686305) (lf 57177826205732)) (node (lf 12148170915) (lf 1062977070778040484) (lf 109961632350236) (lf 12148170915))) (node (node (lf 100615582834835) (lf 35738289045536) (lf 9298240007368016167116) (lf 100615582834835)) (node (lf 123708011454623) (lf 1080987069898653896) (lf 17114783927) (lf 123708011454623)) (node (lf 15771984035) (lf 69825498701911) (lf 3326257) (lf 15771984035)) (node (lf 12148162724) (lf 9076870068535266164902) (lf 131952670539816) (lf 12148162724))) (node (node (lf 119309428007063) (lf 125907840344261) (lf 62129856946225) (lf 119309428007063)) (node (lf 1351717) (lf 531476438982516818) (lf 2089211) (lf 1351717)) (node (lf 12819243183) (lf 436899747296051232) (lf 3219847) (lf 12819243183)) (node (lf 106115288719541) (lf 7047258185) (lf 123157516910646) (lf 106115288719541))))))
set_option maxRecDepth 524288 in
private def p2470949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5a052c35501a202923f4c633080217623f3c02d02e51f9625c82f28fc7070c0ae8105024203f425881f903ea018c124803b003206940a5405d80be017404186e10fc3006401d47dd846e081c3ef826903321d0c03187dc8fbf068c10882688fbb070c0f981f7095e138c11087db82ba04ca2bfc15d0afe0ae23cdc1cb0f360ae23ecc5030699086e10d826502ed1a0e3ec86830b4d1f6618e83290b511f5e3ea85ab065218723eac3270646169a3e9c30f0622138414b457b839615ea3e8c0970a061c9a3e7c7cd02ee0b3417b47cd85960bda3e5c1c3049a1f2627f82208023004402547c7833206a43e346bb896a1aea02ec1cb05d2017404c80548f8f1acc01d8091043d1f160e482268f8712e417a47c189820bda1edc3db09620f7a2bec09b000915ee0e480048aeb111c15c456d82c20ae22b1c4f70f81157e2b1855e8ab3158c2ac42b18aea0ac22a9c57b0aa5156e2be855a8aab15f42aa42b18ada0ac23bec2090ef91bfe0e186fe8d7b070c35e477589b61dd23e0c2e70699005619d80148e57112c39546f783861bda370c1c30dc11efe0df86c88d9f106c36746a7840a1a9a3dbc24d0f6d19d60c186748f7b090c29d82708f77119439f47b98a7a0d9c1c7474785261d1a3dbc4df09fe14c23dac4b107851ece008814a8f63119428e46ad8802101c31e4045808a1ab23d7c3a301f91eb625b83d887ab0f540fe47ab86620e2a3d4c1ad033600ea3d3c15d044115fe28082208af3057c07e456786b6147a233c2b108ce159c2bf85788f4b139403581f68f4708bc28547a1897607d23cfc01f01151e760e1879b8a020584110479989d2141a3cbc59f020216b23cac1010c791e4e22883c48f230854139478f873e10341de478d8a7611b4248431588a2044c1e2430f861e12cc18a478b881e0ef2112c15b043f089425d821e8c13131c3044789899613342fe4787837207923c2c45709291e0e119826e8f03104c23684968e130404384477f837219b23bec1f703ea018c36a4647898e191a11fc241047e00ea3bdc4cd0c0519e633c840b07e6177233cc6790ba91a960d786a48ef3094c12a803a8a5f0064025452d8a5e12bc296477785a2121a3bac12708ea0f623b9c70103a51dc6274850a8ecb0e7c3b2476f820a05740b9476d82ba03f23b5c70103a91da6274851e8ecf00b407080b28acb15f42b2476589b611b41eb476389b60e9c26146b1840a1ac2175c313062a0bac1b94761834609aa3afc2f705f20b9419f475d86aa142a3adc20b03c11d6611586188adf15bc158475785ca0bd23aac05703a91d4e21985148ea306e40f442f189660bc23a7c2e5065a0bca355c1f903ee0624355474d837a077a3a5c2f50982077a3a4c23303f91d1e00f82aa83cf13640f3474581ce1aca3a1c1a9033200ea3a0c46109291cd619287348e7f0e641e4473d825207d239dc0d104c11ce620683be8e6f01a40fc4609899a18222b4c56905611cd606780788c8f13243234733832209a2398c07b02951cbe09081f48ae30a241e1456b8ae2154615885510ad51cb619480748e5705840bc467b81ba19ea394c4d703c91c9e0e1823704451c9621d85088e47011401d472185120bc238fc2e705ed1c761cf8283081e0f0238dc117051e0f0238cc23d0a511c5e23483a507ad1c56175830c8e27018c01d419f833e00ea388c44307420ef200ac015050a0aaa362c4f30d8906860da81a100751c3e16d803a8e1b01140c0803a8e17019c14983128e130e641db47078532105c14a470589d2142236ec5170a26111422986dc8e0711c40cf84968e03129428546ff8dee00ec048824b04451bde0ad86f68dfb0a0c1de46fb88ca120237cc0950d311bde12482208deb043c0ec465f849e197a379c36709ba14aa378c10502951bbe0ae82268ddb0b9417946eb89f213fc32646e98386024412586bc8d6708e435946e786be147a366c223044e02e436646e5832e00ea371c24d03ed1b86092824903e51b7e25e82f28dbb13dc15c46db8a6a1afa36cc15301ee055236bc23703ed1b56092803a8da708ac2d946d184560982367c1a702260552366c18500751b2e08481508d93042c0ef46c7846a1472362c46d0a511b0e17481cb00a91b0614984e106250f561ea85308d7f13cc28946bd83ee1aee25782228d7304840e281f88d6f090c26f85288d6b0e641f383b88d6708ec01d46b1824a1aa6354823f03f712d40fd46af824207140f946ad82fe1aae05c803a8d5308fc0f946a7833a04940a946a5833a00ea351c2e705e51a8626e83108d3f0a4c1ee469d877a1a6e25e82f08d330ba402a455d8af6157234bc5d50c3e106c31146958676021a349c20d041e174a348c2e506251a3e0e081da8d1b0a3c17b468b89f2130a344c2e909851a1e06682608d0b0b9418846838642186a340c2e5061919fe21985088cfb0ba417941d9837a076233dc0ef007519e61fa86208cef010c0a7437b86aa0dea33ac0f9026919ce0d5826e8ce3037c079803a8cdf114408d83be8cdb04040e9466b81a60972334c02d02f5199e068825c85df0bbc261466583720752331c2dd0366125a330c21104e5197e128803a8cbb086c0bb465b81d2036401d465981d609ba32bc4a903c9195617f84ab03cd194e329831b0646186a329c627063a1872328c31b064e16a2327c28305e1) (ReplayFast.packedGroup 6 0x174c32f85d08ae7238c2b985f30c2a181432fc22b10b115ce3e288e30ae6197a445c0cb0466222a472c22b0e09222e2ee88e31116192c30c81fb0bed238e30b85730c91222e2ee85970f621f162b986128bbb176c2f085df1116177232fc5e707e218422b8c10d031205e2204c10d08b615c212bc5d9032618da0c4c449081105c60ae80010dde0724019802d05721acc32f83a90f8a140405f86ff04ae06240c6817108611f9e0ae80010dde0724082876f0fce00cc15c83a90f8a062405f803a91c3000437784f911bf1fcc28a440988b60ae2201c40307fa102430f44038c7a100c31148dd88760eea377c0970a0615ec37748db8ac208c2407c80f03b51f2611e87c891ab08e410f480f83c20464407416582ca039c35988d491b30b1417c48d582ca035c0d088d510bd235e24b82c7092123560ad821f012e02a432ec57502ed059632e80b3006600c4056857b02c919760d586b3005a02bc32e80970ae9059604b82b90a020592469c03102f5203e0df880e82cb208c110816500091f1628087c48887110c1df48d182b605ca015c0e7005602ca467c4a503a5233621f88cb86a61432464c20703ed231e22d83c2918b042c461c11900091db60e483a7020a1db22bac4570ae9230604b80b0913b0584223846908611f6604b87d891230a0c19d869a8d4f1394353488385ca220a42ec2290e75195626c865480bb082402e401d840a0072384c20511210fc61f887088fc7103442e470b84121f8a2bfc1c90afd1a9e19a870a89a3081435343e587ca1342052c22d01491ece0d287b2911b14ec446485b89be22723c7c4dd10b51ce61cf873884ff0e7c13f473789ca1cda18bc4e5062d1136226878e8fd70e943f548778a0221da45fc0b3015a00c404a8004917b056c1104115822a077245dc86700dd22e601f8024916f058411348b580860082419c44b0a2d0fbe1f78833060112c625883be916704a4271882a916308dc457c1c303e91ece08887b28d3f1394443401d882e138c0948293003a0f740d7819d115d007609484170d3e12fc2588129082e0072415c411105522be25f87a48d4f1a9c092819d115e001c0a648af8072008c35347a5847e1e9401d487f90fe008c0a848ad8386049412481f49157221c0fb431785da01a418b48a9812a02c21f4c3e90fed2136438884c914f128c17e40c383f2030c0fa48a589d2146a451c491092e0b1c02382e0914313fc126852880db071c0364899851e226244fc0cf06aa0dfa44ec12504a607d244dc11102a91cbe0e2872e91331c6c25e82f6912f10ac1804669834a19a2443c04d110d00760fa8153003a08fa448c1c3046e07d409281a311211ec627487b0912b10ec382489389f221e2448c85f04d1157e2af856e911f0a4c155488d848a11c4294488b88760e641f283b69113007c0aa432581a60c92443c0bd00d9221619d82f891070cac179488186ca13f429547a389d20d543d1487f829a01040a8487d845e08a430b487b89d21d7239bc1c70e6d045e08b81098212001243cc1bd044507ee115819304b507ce0fd81f287bf138420b829307bd0c96192807890ef140c15c4189830a062407e4875838221ce10681da8e970a143a5487189d610e4284486f80be1a52436c06709ca0cbc348486b887614323b5c355045e015c3b5484f86a2213a410c4e3104106de0db81d290d31d4c1db4773845e1dca40ec2931039219e04580b7010d21960fc84c10d411b1629984db0d89218e27988618a66144a2bbc40d0aed217e07380d700751b1e27486c690bb0e7c2288113077d1c3e3c080c70e1d1d9620687649097212c284485b86ce14e429340c788da136c29380c70a5121660dc81d290af069c248431f89ae0c7c0f484ab89560c0242ac23509a61e1a429c39f074604d2428c34f109f13b4285484d8a161424161834f0ad1212e25083b49093015c0eb470988761c22423c101077521160c983fd1087040409c484185060be241fc27505ed10de21b84eb0a111bee16883ef0df50dee067837a8f770f9426787ba907b0f943dd44d189a21eea41dc275076920e60e284e3025a07f241bc22904b920d6187831305d6130406387a49067129c1e44831850a0bd2417c4ab05fd1cd602b8734890b0b442048484905b064c3fa482b873e0f72414c4c105e5209e19d82f4904b208c00287a783921e9a411c1cb012a088a0cfc1b3033d1b5e0e186d681f703ec0984821840e08fc0fa81f7025e1c4a16bc1c5038e00120d6c1ad05ae1e1240fc2830d360f0240ec3670d01206e2748819846a134c28f481789a20d7c28d4815835609ca360c06905da1b02337c2330a5915de1cf866e8857129c1e541578736118c0ab842a888300c405942b188820ac42bb481388c614722b5c2690f4a1d0a1acc56b06b1204621e8506901f0704002480d83d21622405c3a30785200622a8800901306441374807899a1792402c1bb03fe076a401c1df03c206ec10b480188b218f23ffc5430a8218da3fec4590a291e2e23284cf0a3510d621a839b076d09fe13f878a8ff708cc23085288ff309cc13682410e8506060c084768dcf134437347b1899e1ec21f5c4d707d61fde1cc83ca8feb102409f47f388ba112c15c47f18a26145c27a84f70fdf117415c47ed85260f5c25e830c8ae7064c12f43638ae60d8a3f5c4db08e6)) (q (ReplayFast.packedGroup 6 0x20723fac327080e132c262886100e2186c19f82d110860a820b6c39f0fea1c74207878902da1bf231fc8e3116a23d431f483f8a7611b435b463f8c7e100408084cb0c5e0b9424e883e916b238c26684cb0992131447a86070c8a22d431748f591ea001a226c283089a216431648f58a6e144a41fc83f0771207620587cb85a220fc1504759893a1d6207dc88d0a760e7c236840d09860f6435b80fa878b0a2422d83c48f570a14002416d82da1f2a198c4f303a314d40104007800e074426588830bad001e26584c903a2238c262833106320ca400386130c1a2074305433183a2238c00383308dc7070c3714331899618341b384c90c26131419586810526182c20588430539008612686f2800f0744471807111e20cc411580071106132c264849f0eca23ca003c22b0996132426280210a720b6400383670f55001e26284c90996008429c849f000e23ce3368628804318b40108642866323c426581d111c623cc35f83308ecb0a5431587650c59001e3168337000d23ce29a85390c9123c60c9840702790cc6441862e80430cc440e400785060b6420c82af054e001c42c8298800f1c743c08007004123b611581d483a307442c243b7873e20020e8c1d111c601c40e68219093a131426484cb099a23b447886170c22184c30685f9020210041dc83b704ea10ec30a84ff0386093423681f70a620c1c17c48f191da074424f86ad0c7218cc115866c91db133426584c911c6131447688ef8c6a17fc45a862691db133426584c911c6131435686130c1a17e445ac39f10c30b94400c4ff11d51fd61728283081e0cb414982ab054e20c445a476f81a601da356c0d30d1b0c9c03b467f85ee197e14482b8864b07140e3868d0009095e24d840f073e19fc37e41d18b0a1dbc47188e903a218cc307861d0202218c12b87f50c6d0746471876f11d2162c279886101a601c40e6849d0d5a23b419281d10c7a197c40041d1832620b40e8826091db01c4356849d0c3e0404400c801077123ae0e184c291d313cc3fe48698816101c311476f8ede132c3a785d68edf238c3a784f3093a1324265862b0ede18a4080840110d11dbe1d6840f073e1dbc37e48e7898e132c441863091c7131c2cd48d3898e132c376863086df1de4295852906de11c401d488b81fe222a465c887044504c607b8130913b126c392489585ce0ae2447c1cb0009222e21983be90ff126c3ae485985ca1f12344c2d70d1121261cf84510df90a06322822b0c25005e00b8281111d12be25786068eb3040421d83b6851b116c14645cb85160be2146c11d051a0f122dec87d0b9608ac2de464d8eb21932421c27505f10026088814f00120be208bc411022d200613a875e822f0e7c08b871b10fd1f9e021804902a51d4e3a983b48f930e94280889c8f8b0cb432743fd87fa0eda3cac80108a219223b7c4590c511db622a851483f3070c0fc475b840a22c23a2c22f0e4910f621e88ca880710ec28384a10806077a386c0ff04ea0eea37ac43d06ae1432377c22f10911b4627c87fc8d9303c4136469f83ea1a7c0f9466b840e038c134466785d20012325c0f90261190602f81f88bef08a433345df89f214522eec2330cd515fe08d874c82d705ac1134571837a080c0ed45618222234a231c10f0eb50e6e106880e854b081c272827d80ce1b5a118c0ff0e990796080813a82f306f408781de82e3080437a4041915a00ea010c04100410116254849d03c90006470859900021bbc0ae81710ae209f42b9858503921b24022865d02f20e9c15280fd01fe05dc21986ad04660f1c11885f30c7a118c28c84e9098e19043b4851d0da2211c1a1839b057e119a231c5f30466192c3e585db0c0908c600086ef02ba05c42b8827d0ae616140e486c9008a19740bc83a7054a03f407f817708661ab4470809f0afe17bc11885f70f92179c1bcc193027d08c61198519098e08c42a485e70326097c24380cb0ed20b3c1bc835b072217b2118c4c709d208cc12c87990e0a08c43b4851d0ac20d0c23188dd057e15422bfc27d0ae605c42c28179046615fc0fd858a8aff1acc07380b2808b01140bc42a582f208cc13e857302e216140e486c900021bbc0ae857101ee04b40b98191054a15fc30085db899a1e1a2bfc40110850a962f281eb899a07aa0bcc17100021bbc0ae87a70afe12e415280f70f9a05e2152c0010dde05740b8857104fa0e9c2bf87a7097215cc3e7821f01221ea415280b2895f08ac2fc42a5895e12e438683d90fca0bdc152842482e30004377803302e215fa2b9c1230ed909f647081c90d92057400086ef0ae61e9c2bf821f096e13fc0198409012209f43a285cf0bb6178c2ee85df0bc1177600086ef0ae615fc019815d043e02443a2827d0f4e12dc20488e102e6197407f85dc8bbf1f1c3d485d30bbe08ac44a47458ede1b960d286e484fb05742b9821f01221e9c25b80010dde15fc20488e103921b2413e46d182ee05cc219840381fe0eda13ec033097202cc3e682f70f9e032c0bc827504fa06443e387a901fe100c368863f0d6a1912368c6d10d6a237432146d18bde1b44308457382e223842b9404582e20114059465f8bbe1e542f945738ae602ca320c507094213a41db86408ae70004377815d02e215c40e486c9008a1f9c0b9865d01fe1d140658233111609342b985cf0bc2) (ReplayFast.packedGroup 6 0x14f4262806d0f11007610281290e6e007408b41d190b61e9423b8671035e1ef2036c1290486081401081f303ea0da403641b3865603ac3dc40218252090c10287a10a55004601080d30c8e0c1c1b384c506561a0414b80110a720b641c540118042034c32384c90db619140d9863b0022227432141b38042034c323830706ce131419582e50d021f1414b4021804206cc06941a588da06920d9c8830f11069620a81b2818f0f8438383d8804301ac0d28011000e04a406980210996126c317836f0c52031c14a87250c5a105423683da818f132c1b78629018e11b444e862c818f105c265836f0c5213141ec84b7113a18b429c80c683671eb43c740c785b2031c331870300750696035824d01a614d427984c50a52220423982b908ba143a0b6c473074a0f82035c4c7099618c4010c88301a50046008802109921dea010c0110c8e0c1c06984ff0992074414040118022008426684ae8043004430486db01a500460698007098e01c426280110c9a13fc01085bd06ce0cac34082e5002e04a43e9806900d605b429882530ef207b432d81a50f660e3400280430de105b623a83cf0076196c0d2838d0012010c0028105029d0086265860d04561762008c0d3000e131c0388505002213fc29a80210bb1004628286190452173437585730dfe03a40d2802d015e025c04a80050222004439582d50571034e0d984c9000e034c266860311c613141ef870902d90f7e0038205048614dc3b043078992132c31541b381a6133418381b30bfd0c1e26680d311c6001c183876b036616ec184c30903460444018817302b6217c05943b78936127c0e9888b0a110c2627f823d0ae6208c00241b3800e13140d94307899a034c47183070b86181a183c4c5000e238c06983090b320814094824303e607d425d82e50a6e14ac18382f28613034c00384c50f1206ce094875a81a7238c00384c50992132c26681b301a6184c30685f905ca04a400b860b076e1844185860f07fe13342fc8505098a18542a7843b05a2120423088a081a713242ca84cd0b12238c24e846d000e10541ef81b3045601c424d849f098a04a400b83d907b61f5c25f839f01a6187431983ff03a614241d9829c81a70b9411584c501a60bcc12e83090e911276266858900e2131400388e307be005c3eb812905ca06cc115849b0ede18dc392863308220e7c415876307b212ec27d84fd0a4a197c0fe83090f85005e09482e5065a1b041498417061a0f743f5836b074e001400b82b887bf06cc11584cb11c6001c24d84c50f1204a41b786290e4a18b420a846d07b60f6414a84bd05470bcc15182f686df131412b8295105506ce26684cb0992238c00384c506de184c30685f90c2e13cc1ef8615082a11b40d943df86de001c47186170c1e13142648613099a17e4265860d09e604a41ef860b05a2101428a84330902118422e844b05720dac3db43df89e60b94196829307be0c34290851286df1324471849d06de218c322436f80e2001c47185e3099a0dbc2ff86070bba1b121b7c00711c618d4172841508da01c42f184c502520f641ed84b7036618e4069825d05e608cc1828530836714cc1b781b308aa124231ac41508da132c3c4862f025213cc29986c507b6031c1298295033e1c3a2f1c4cd0992131411485d905ca178c3a281290617105423683db0de60c2c3db45d9899613242ec449d899218fc24e86ad0c69127617284cd11c6001c038849d098a1ab42ff86390c6e04a427987590c3a10143af82750ec61d4c319476388220e7c44c863d85ae130a30fc61f0c7a0ffc3114759865a0a4c20b86df07b91d1632285c709e6238412688010ffa1e741d545e385ca181c2dd84f30a2a117422585e305711bce12681c303f9187e20283f90c3d1afe2bd84c28c7f132c26488e3000e01c42ecc4c50f1218ac317812909e609340e185d90445178e1b587d88bb3221c0fe45b789f2144c3b6854c81f7140c32f4007898e001c07d85e3099613342eb85d1048616dc29e86208b6f131c07d80070bb218fc3b585b70bc613342e88243005713fc41187270122000437b8005005600ea35bc4c510c118fe07d8007098e178c2f085c38a6e1afa07dc00701f6170c29e863f048609143c483670ce20cac1c7463f800e03ec2e1853d0b8a1886379832b0fc91716265858e8b87239c07d4407847a1bca07dc8e309fe03ea0b6c4070c8903ee264863f02da03ec203c6350ed6171a07dc63f01f605b420388e3099a001c2e185ff107e18da2e1c4cd0ed618842dd44078936101c2e187450c65101e203876b0eb217120b6c0fb0c7e238c26684c9000e05b431a85ff0c661fa441f87590c6d05b607d863f11c613342648007098a05b4301863b048610043ac86430a76223442f867282db238c266800702da18840b2c1650c091886003883f0b2d07162658789107e18b20b6c63f064e03ec47184cb080e1d6431482e502da207430f416d899a101c3ac8601099618a4172832d0d8220c400281c50ec503ee47184cd0996132426288ef11c6133426584c9000e01c4262862101f6180c3158643048614ec35b852b08d60dac42c865f0ebd03ee26684cb0992001c03884c5073e05b43b282e501f6130c0e186048c430c9c26584c90fea18ac172881d0f8a18823fac32711c61334038839f02da1fd43c485fb05ca))) (q (q (ReplayFast.packedGroup 6 0x4cc0e183b7079e194c0e887e50dfd0f3e09983ce87ab04cc16543cf838607b41dbc4e500ce021c042803f0d550dd643e887a86d7024c2fa42a382660bca101c2030546161a165c4f905f21fc428a82f30a9a11141658894854704cc151806705d6163c1af82ff05c60bca151c065054616f42c1833390f61662151c133054607b4175c31b0b1d0a8e1e384e50666092c175829705ca0a8a199c4f901f3070c07c433188a217ba192c8770d990c3e08781dc861717ac11485c086130fcc183c42b05f90c16125803a85ab0c0c2c742c584120b1437086e900750b1600c80e101050a2e36a81f2832b157c0ca428188a21ea40bd427d838608840fa81830fb5095e00088be8267164412b859a81f303e40994257865e0c640f6c1ed0b1d07ee18c81ed86be0c0a07cc1fd01f20882099c1fd0442060c09941a5834a18320e2c0d104ba08cc45741a586be05b6453835f0252138c373851b046611840fa84bf018d045e04180130009024e1aa822d0ee101ae3d1859880cb007400087670dfe12e4280850305ee001414582b8805713e419787f106ea14542a6844508a60ae404b85628043173c11585e0803b070c02f86f8802f138c097824903f900461d38280800f0044183800709920dbc2d74011802e13343c480070b46004419986ec802f00442da84c502da04a40498367002e019c104833310c9005e26285b5002205b40498367003a04a40d28007002e16c200ec53d0041005e003830f0b5a005c2d9806b1139005e0088093066216d2008c0110b6a133400384c5003a1e242d185d103da00ac10880170c0a14ec23681b1082a235c45183df057209c427d83a5048a0c140324017899a00742da80110ba20714300802b002e181c24d843b0a120c2408b41c5899a16d400e80070b4600442e8802b08220e7c3ba850f047a1f7a015c4cd003a07140158600838b133400e8017095e17fc26285b50f12001c2d180110ba207b4303849b093e1c94302832f08da10540d381d310fe142407f85bb08660f3c249402b899a007400b84af00221744303839f08220eda00ec093002e16d4003849b098a05b409481c5048608140f981f500ce007425d85b30b5a20fc01587250b6107160b6809303f6019c0e285cc83f705b40948093002e16d4003849b098a16cc03581fb0b5a1c9418585b083f70f5416a416d81260044003836f0b3d024e2da824d000e132c04985a8802f005c00384cd02da168a0f6c3350526007c20b87470fd60ab416282b906d61c520e2c24d0b69005e00b836f002e16d41268093899600442eb8129041216d426285cd0e5e017c03180050f6607b200bc5b5049a001c2da80110b3e1b142d885ab099616a427984c505ca005c3b187d70b4e187c3e54011838a00442da8093099a001c3c485a3066603c43dc41c5802216d412180070996024c29e81c5040e1b220e2c53d048618842d44093864a024c0b6c36f0f11024e19280110b6a131412182070126019c46485d90976130441f86a710d21ccc09e40938b6a13fc26581fb0c5e126c13e849f002216d40e287250c520e7c3138243064a131412b829503a6142c07f835502da170424280e30cd602b4049874284fb0c94265801103f6081c28b84c504f9145e317822f0b82038c3ee4325864a0f5627f85b4864b001c2da8011099a168c0fd85b30056126c41f85b10e4a16b416ac39f000e13342d184cb0b5213141728325098500ae121822f005616720fdc5b50b8600462e2801105aa171400884cd000e07ec187c39f0bba171216ac32f026e001c30141fb865e168a008c5b5099a132c26285e3002207ec306830f0bf107ee0fd86ed05a90c3e1b380670d420c3c26084b9049a0f5216ac4cb0c5e08ac265849f11e608ac3c485b5098a0e7c12b829505aa03fc28b84fb09fa121228bc39f02da121417385250c79121632f88c7057105b61cf816d089204b41e1828f0d1200120fdc5e3002216d429a84f3098a07ec1b3852708ea19ec1c741fb8a6a13143c48833049a145c44087ee80230044265848480231bb40fd85e3099618a408087890b6a132c24f81d3045200442e0454f8086124a0fdc4cb03f61216376860c83f71bb40fd444d832621720fdc5b50996132430481fb0eca113412b862e83f7131426585b50c12189c23e81930c2218bc2a782570c360bcc0fd84b90ff61212308c8e90b69182627f822b0ffa18ba301c5ad0f2e001c26685a30b4a16d424f81d300d6093436288450b61178e00384cb0dda16a22eec6b70b691766103850f025e1aa22dac4c7099618c400385b5065e234a2e6c209025207ca292c28f05e91486147811d0785143e07680db0075127616782a08037006c04543058a4e0c141eb4407882a215a1efc4fd06d6149a1e7c66911b20b821b7c32f0dd90196042808b00ca1f820f6c12903da00ec25f8475018d0126024849085ab08ac24f81d2802313fc0084281825a0f720f6c7790ef9048609086ca83a3006c0d9c0e10115034e009808680db109c233406b8da61692008c7670dfd001e262800701a6004426484cd00d614f403683070c060d9c12182050a5614b425d84fb03a101b626684c5000e004403580d30a7a01c40368367004207b424f81b30eaa16ea0f6c53d06ce00840f68607045e16ec11e81a30cb107b629e84f3080d045e11785ba80db) (ReplayFast.packedGroup 6 0x11bc2ca447588ea1652239c4730b2911a62348594874f0e9c2ca41298252165226dc4db0b2913862708594882b10542ca44118822165220bc4170b2910861e3842089c7138c2ca440f881e1652209c4130b2918061e3867488ef0f1c23b4135878e04d21f0c3e10b290f6e1ed859487b30f642ca43dd87ba16521ebc3d70b2911b6236859487a30f442ca43ab878e0eaa1d2c3a50b290e7e1cf859485330f1c14c447b878e11ea14bc3c7052d1036206859488470f1c21145ff8362106c24c45f184de09b40d182148bdb08bc3bf42ff863a0bfa112c2250075178e2ef844b08ba16b2192c5df08ba0c922eec4f90fba1bdc28745db8432085411b81c3044117662258514864b112c19282b88b9b20ec38f45c786761a8a2e2c0cb04ad170e287807d0d61074619d81d08b7309cc13681a90d650d3e276834f0a0d16de139826d04821a922dac3770a3216da2d5c057045e1992256c5ab015d1076141888487f712a40ea43458312202a189c43b07f60ed2061c2e90982030a0a8c01f082e0542176c34509590186176806106250fbe139826b01da1aca192c09701620c94018857a82130fbc20e871b021116be00384cb0bd516b635182b8827b0fdc09e447f8466176a07dc50101f50b6e16d849680db13a426387690a3a096c382847f00d90e7634f86ba8587142428582c3073a0ac22d5c85f02b623522d4c3f911b9167621d85248abf0b9c3274525919e142228fc4330bbd0a8e20d82a28a2f22ec04344f1801e077a26cc2e901871efc061800489af03bc287802a898b06ec0ff81f483f711240fd44b1883e044c1418792888b197c22244af89660bda255c4a107f910ae26c842a893f08640fb442f885e061c23b4453901e114c0ef449b918a1d32192c0b1015a00cc0168324890b08b411485f488a7043c10b406d8e0a1dc4161834300d9111622783bc8887140c261439d884e0e741e440bf817e0bca215c4ab03cd10261d0844287df107440f43e9851e0be21efc39f081a1ce41de801107ab003c00243d389c604a40fe40ab89ae02aa1e7c4d507dd0f36003875086fb0cec418436b89aa0fa21aec40d10910cce1d18408850f139414340178386005a188c4df0dc50046271801086170eb43ca400d859a00320c1c1830c950c1e478858485df033441b42eb8a0600142bd82ee808b01141da42d582321d3206ac8a90066035428082b8859713843f642ad8032022a155c4e90a390aa6271873c854f181c10085e08503047414042a388a21262143c2ed00d20c4209fc40b027d07ee1d083be83db117428a41dd89e20d7428f4115857e0452015c02b0b3501fe361807f05e506ce25c85030a0219fa0d2c3e70e7d065e08984b082db065c468416b841e203a015c5910056162a05fc001098212e417382e9000a08842e5856c8083088405f8226805700ac020816d034a06cc0b541c581a208b412e416b838a06fc2fa816b0bd507162f281bf837a077c0858119018d05b6020816d0b1106ce01582ca834b00ac37640bf817e02720cfc00510ee0ae40e582ee82db08d43c340d58396025445b82b881570fd41e6402b808200ac2ff80650c1d00ae2c5802b065e160c2db81fb03d900ae020802b0bfe183c11a8787015617b2015c58b008200ac06a416b86be206a06ac0d5015706f40ed808100fe06f43a68001023202aa06ac58901aa0d7c3a8881b0be9035611a832f0f0e17aa015c02b01aa024405641338e3e0ae2006c00d0521048634781db037e230a055c0ab0009045616183ba820f077c1cb80ff077102ae04a8055015612e40b540c38232077a032c23503d501062cd813300ca01040dd8209020e0ccc06141078026077408380c78cce0bca061c1dd022a041c00240418b22019410481330082030c143860d06360692061c0650266184c06182990c1a08241af831b0612182c090805f00c60bfc0cf84a30f161852061c2090266139415383b7052d0106061804102660194143816d0636031a0b6c12909c6082418581c50b81031e1af813300ca0824143816c818704cc0328041050e04a4271820905e61b7c26080c7018607d40c6803b003206ca143c12909c6082403387370d72034e0698004833f007c20f819f002a0c1a090c01f0241074600f8283083a0aaa090c209010d010602084b305450106032813302420b5400f804103a20a6414385f10bd616e41af831b01a20df4167883d055a107c2f942878266019409082d50082074414c801f04120a1c31585c706be0c6c0688229038609741be8233059e1cbc0fb82a900be1eaa143c2eb07ce0a1c2c743078db200120e8c06504120dac16a404180ca0b5400f8209026607444338040850f0d7c183412180ca04cc16a83b70532164c00f8209083a048415682ab050e001416b805f0112011c35543b784120dae00f80670d290b56032820902660a5c153858f06be194c16a433380be021a153c067106901962c8858b0ae201920f6c09f0c5e08b41db406583da01940998333079e0a9a199c36b04520cca153c2a701a208a412e82330b2a163c27181c300ce07f434882e507a61a2a032c065079f0d7c18d830280cb04cc03286ed0b810a9e37685ea83db16440f6858a84070a0c20c82a683db080c1ea81c303b607b21dbc62f10f617020f6c13303860edc1e781ed063617041858332879f)) (q (ReplayFast.packedGroup 6 0xd3203ec3a5086101760d38652807f09d424e401380260824272806703f20edc094401d86fa0012009c0f700ba004c2e0803f003a000403180050dca00c42e581110859017600985c1007e007403e80010c65004e00985710bd5004e03d863100260ce43d184290c5d004e03d80130c1900fe10486e1007e0ce404380850032037201fc07b0c1a0b142e08209007e203c2f5403f841217dc11986af007e017408b403f84120c4431884c709ae02e414540138412004c02f805d010e00fc0a04013800e08a4104808900c61c2c00280130116032c26b82610076064409288ad02960f5417840898412034c357823304ba032c0448019028503de10480f70b1d050e37083048283071c37081410076015412584b303ed050604c86e1007503de03383108107004c44d407b828a020c0a38209028201ec0f74083828603dc0a28111010503de0a2820901ee1b6435282410c79020e041800482930b741ca408380be020a0a1c145029208240a184b301060bcc0f885c304d1050e0a28143041219040ce810500090676088814481070824358850f010505060a282090282006411f81f2828b05142a3819d06691b2618e86c587e60996264889683df006436241458d920994092850f041207bc0448019028a1b1611f826883df0994092850f0412018c0f786a504d1099610482650296006411f86c48d93170c10486c90d4a0994031814501051b262e1820904d208fc00c814b03de020a362c33504d113de25e83d8871313dc38f851305220e2422046c3866e1504360c5df03da112c2d642c185820af414d40ef81de037606e803a8cf70bcc17c82e90f550e9e1d381230cf51af616e86b28b930cdc16c8394867b0cf43cf416982d2172235dc2110b491ae619f82f28d6f033c03b45a5836209a20cec19d0a1d0d7e34985a50416167a0f4c35f0636133441781e8885313e421485128d57007c19d808a8d53151407882708d4f0ce417946a180561b721ebc20503620f5c2a2826a87af15141eb43638aa20d8a297c205025214ba34fc0f10fb910a6015854c884f10a42138694855f107c16c82ae8d2b0fcc1e4469186b60b3c1c5468f81d200ea22fc6b304410c261b2864682cf0c741af8308816b082c135826d0d4a02d410f816703b10f5e11f80f30a8d080614a83d6821f043c1008129082a069c0a642b785660adc22f468b8f521252344c0df01e600ea337c03905c1198e27f86fe8cb316e413580f30d6506d607981b504dd191e26d8646861b1384172830c84f309e42b2c5650ad1096e29c81910f52096c1b4866e86970b4c1ca434986920d2c261462b85ca18aa325c2d3071516de207839f0df90c36149830c808f0e3c023838a8b230b9419582f2899f150c3f84309899e0c2217fc4d505fd11161598444866b084433141d18676074217ec4d505f902e605c8658855b084415640ed866a192a020c0ed0081151e10285b68a830cdc3f244d78072135a18ac41b062900ae2a0802a86ef0ddc2a3454b86ee152a19fc377067d15361bb854c85c30ddc17042df86ee0b7a1b9c37706e50dc61bb837087270e4c2c8438d871a16421c8c3910b210e3e1c7859087170e2c2c84395872a1642077c0ef0b2103ce079859081b303642c840dd81ba164206fc0df0b2103c6078859087070e0c2c8432b865616421c4c3890b210cf619e859087030e042c84387870e164216ec2dd0b210e161c2859085b30b642c8436986d216421b2c3650b210d9e1b3859085a70b4c2c845398a721642072c0e50b2103a607485908a8b15142c843398672164229fc53f0b2114d629a85908a7b14f42c840eb81d616422a1c5430b210cde19b85908cff164419b87e50a2500ae299853f005519ee270829307b919d620586748cf30b9417b41038206074a33ac329053d00ae003802b0b021644338c3270ede162a335c1010ddd141e11b8672895710ec25585068cd31efc00246658876040429242398b72035c42f8743047209aa331c50f024a1cc4358465b88661c1232cc0b7016a1af2329c41f111119060e38640885b15840b9842d11820ae2156c0ed055905f60be81308c2703b4309464d897623220e8c28303a21d5c14c44ad874600120b4c7c70e8605a404884ac8c970a4c030464788da149a2ecc217101d0f6e20a83da82130cec08444f589ea17621dbc3b7052e21b2321c643108d191618c86a28c8709d438f463f8d66088a132c21104ca1a9431ec06303e514be27188b0855308241544151841204a40a843ef84da05f405b8722835f16e41f780db0e8501060d7852e8007000c0ae80408c7708bc00085c883fb138c0fe463985ca138426140418002010231bc7ff0fe118d61aa850c8c67110400245bb800216ea0b2c5f902ca16ea186c32d061918ae18c82f28b2b1054271812907b90f1e217822083030f1c0c0442f878e10ba0a8c1510b2918a638b859487a70f4c2ca42cb859616521efc3df0b290aa615485948c4f22cc2ca427d878e09f207cc3c701f1005e00b8594880f101c2ca4011802216521aec35d0b2918863e485948ae715cc2ca45778aee165230fc7e30b29187641c85948c331ce42ca46139042165213fc27f0b2918463c685948c1f0f1c33c46098f021652301c71d0b2904be0978594824f049c2ca412382461652096c12d0b290a4e149859488df) (ReplayFast.packedGroup 6 0xda61b4859a88db14f42cd446b88e6166a1b6c36d0b35093e127859a84a309442cd4247848e166a122c2450b35094e129859a84ab09542cd445988ea166a11ec23d0b35090e121859a888b148c2cd444188e2166a213c46b0b351016236859a849b09342cd43e38a76166a1dac5330b350ec629b859a86cb136c2cd434d89fa166a196c4fb0b350ca626e859a864b137c2cd4309865a1a12180c4f30b35040e0dc81028263071c09842ef845a18d205cc07b01710bb62658426857f135434a414389c6050a0a9c4d502a5026620280988137043404d40858412021215ac10d09c105a60d5816885670ca403c407d8a0201f2095c10d0255000e0e480028547073c332425b834e0a8a115c07b09a105f61d0817c832f11440cb422989660e041794109912204220fcc0130c4e0bec14a41b3869a160a000c001039e0bbc12e85c50b0500060fc80cd0b06032c1198001088206cc41241f983f201da0ffc3650b3507e60008319064e07e42f740018b26000403884f9011507e60fc81890611000600085988117237c2c085df08b20acc356864500ee03340458582839f08a42c18325039d022e3518337011507de29a859a839f08ac2cc4161905a18920a2c1ff037605142624159856a111209dc3cd0b11037627f859a8107069c20a808280fb058403e40d58a72166a03ac1c303ed0006356800106421842000c00111da03740ac4001845621c425287010a1210fc03a81d700ae0d641a0822b0a121c9400084010275000611581d700ae160c21985970b0a069c00080d50ac101d60e7807481bb08ac0038871013e074c17684e70942128c27484ed0b360c042868359057e0ed414583ff07ce15e42cb825b0a7203741f183cd0cc617ea180c00708760ec42cb83cb09ee0c042c742ed90e2142c284843f075e0bb41ac46118b22163a1b3c3670b3516fe0d885450b7d123e23f87de886306ec43941b58a8a06d2024c049091d02ce0598582815b02b42c1417d88921482098c06905ca0d2402a411b82fa046c0984183830610c2149c7d10b05042e149810a806700cc2c1444385ce070c221460989d2205a2fbc4f10c49025e04b85828bdf0c9c03885910d05127e0ad86890be10c3e17984c1061d0c263278309097a0faa1e9c499092a108423741f789c60f4c24f414383ea07dc09781428b7f03c433045bd8d6619ca269c00709a617922d4c007100d077e0e081df0ad709d407f85a886130a0c0fc834481bb0b6406e417f8612166a072c0e50b0502fe2de8001017e0bcc333803108820be41a6800f02fd0426141810905d2209a1c4c18b029d022e1c486a280df01bc2c1408581de022c04280190e25056602b8582825704ac0ac87ae889f15ac4554231846220b212bc339037d01be0728256806f113c11885a8804b009401b806e81d703ac2c1457987ce0fe423685968aef096410886930b9d0f8e1f183e707f2165c16e846d092d124e2a286890ce5117e11987b0854315140a0c5790281026e405815d039203ec22f81a902e902661688323054100be0e582210446056c04d809900761e6c372802f02f50fae2908666876f114430c42cd8f9e0ae2164c843108d08e6166805283b31f740e186128217042c17a403d807a166c29d81d908da136c1db41d987d6164a01ec32703c604dc2cd807108a200f410a86710a7606ac0ec80ab07ea118424a8491059e106444f8239028e0a8407f82750f6a0eda11cc2390b7d07662068610823719bc249403d83c604dc0388577023602ac23081d90236114429d81ab092a12440bd82c9007a10641704345821a0d12227c27503810a6619b81be817306c420d820509a202e213fc15b02e9080e19b82d908320a0c10181f910b21c4415c8299089e09fa2b0c5610009172e12c81b902c915e635980f31029156642688cd03390fde228869c8793004c2fe415387ee0f2209ac13502a513661f387f68753115c15c415f8752057c2184409883610220e0c7c109b20bda08cc1190e95042e08c810b0ccd06160e088c282ff06140bf817289c306241df429382160f520f3c39b0b61063e119872882c7079c316411f875215e207ec3a9023e058c07e40ed82b6063a05ec55900b1005627080ed0526105c05e8015000913be27788128b870fbc2d045c183721e0c39445118a8614422b2c5910c5914fe11f826a828b05140fb44f78a720d9c32344298a32096421444f18a7e1b7226bc4e50719014e02982f6834b13240d241978836065a021c49711ae0b843f38039008604d636c8134893b04bc01d4481880a1dda216c5ef07fe17a2205c35310210fbe190862b0bd50ede27f8718874f13a424086910a3509ee2b2827a871b0cac340437d8bae21b42cf4371802621b42eb434d81b21a3a024c04905c1021e04288b9010d0cd623280aa80df0ba4172806e86230d1c0608370860b09d4178c2f90cf20cfa162c5430cfd0a2e21d83f91095092e077838c84030cdc42041f9866e157a0f9c2750f8107be17b87cd03dd076610b81d883e30ce435141ef89e20a42083c2f7098609d4083419d89d613b42b4414b84661da41ad86bd0721051e205813a82831514136814104d505161f7826a828702dc01d414181be068208bc3370656109410040f789ee0bca06ec5390c11034e19b867a817b105c1d340b98a8a1a241384089817a)))) (q (q (q (ReplayFast.packedGroup 6 0x11c029808901aa16c42ec83250c22100406e80c3020d02262c980d90b1608a40238251064a094c04484c9080a027e0ef809e8113162c114859301b208b4200804700a6094404480cd04a60c9412e823304ae027e11480d908e611c4062836901ea0d2c0d6809e84a70c940dd80dd049a089c16a80c310f21e740d287a7000a130c026847707a207f2044c1bb011216c2128c5d9008d014e2c9822d04a20a2c06e824d04ea0b5443c87a700a60012128c5930546064c11686870b45077e129825500760b7412881ff03bd0a9e1b4839281130c9406e824d044e030c20287a70661011e0238581000217142fa404788020224183859701aa011c2d78589044e095e230873f080908a612b85930b1608a406c83070b2e13c424282a70c0e134406a8226854f164c278877f0be908a612b8228854710ec11681e3099a1424252880c8453162c06c83070b2e03542c9833901121624192824f01de08a2044c22d0efe161a023c36706120b94195864b05460ae41a68089071e011c04f42a3865a109c250425189aa06b415c41df8a0211c41a6832d04aa094207ac36903fe1ea42ba80f482c309343d340d982c2174c1c0859f0002173c30881db042e078c2c985c501b20a9c0ef859682c30e042c5816101b207bc15185a085b3069401d40d981aa03620f7c0010b0105862c983810b1617140f782d90c9217d40df8803066e03fc0b042d9880204041bc859683df164c1c0858b03de0a8e30881a501e600ec01680e9016507be0f785b10b4207042b5880283df0a8c2cb40d9837e0b6427680c30f7e200c1c380d901d206140f7422981aa0e541c782dd06d208a4127803a85b303542e482d9066e0364074838b007607fc1d4c44109aa09461d4868a83df07bc12840678b5e019c2d4422781ba089a2a5c0dd00050e0607280b3015a00c406e800309c1061e07981a5030d05fe1a6817e849f0374127838088270f8c0d742db87c6104c16d88d70a9519c6102807b046e194c1ce86888cdf11b4102866583461962331c2070d51019e03383088cc303ac2368660801f039c06b803b01ba1e9c0ad81a5043e072c05480050f82003c0b9466184e6091e13682470e85194e0d1820504d114e619c85388a6f02b429b80b28c9f09bc323c3690e85171618081f70a25072601680e70165000e0e4800289b717142bd445d88ba136a0b7c09709e602bc359816f043d13ee0d184fa8c8b08f423a464183fe13fa1d8c3b10fe1046608c80c68c7b06f40f7463588c202ac2024633812202b2217c0dd08e2088423a842f06c918c60de81a48c5b03ac276c1bf09da0702315c0950935189e0de81a501e61d0c01d80e704dd0c4606e847108e60ca4188453f806602ca244c63f012200ea1e9c7f901ae039c3a1853e878f039c01d43ab84d609b40cc86888663130c2398427075507d612981f480ff025403f425180761ea41e940f381ba094407941a581ba093c45e407d88d601f20c3c3c7007503ce0488222806b189c230868908de00d424c81a5066100d63448187091203ac079800b82ee05d400580348c4f125c248826f070e0bcc2238894860711c41b481a103fe0c0c2f482d90aea1252169c2d30f090c0e23883670bd60c742d7835b0605186607586728c2b131c0a5454b86ca0914062854a8c270d9c23a4611837a15e22e2c4bb03da00c428a80b10896166e04b82b88b0700c408881a702e6087405845798002161a2b1c40508e513b619b84ec8ac3183400085ea8a9b0d94235832d03060f822a5c40507c611ca2a4c24308da09c20a2c325048605121cec1c3024a0e74456453d805a00c435987a7000a072c04a863e8a7703ac29cc7e5016602b441480030a6f00c42704535816609a401686b28a6709cc13580e70d6514c619580eb0a5514b6073826885230a442cc442983860aa2148c291085114ae27682f8885310a42c3407584b208cc11a80750bc910a621480010b020ce436084b90d4d14a60ed82f7010213b214cc1ef0a290a462cc82d509f207b414c829103810a6614c859909f209643f8851508aa132a293c4cb0fe1148e19b854105aa1e9c06344a186ce0ca4250420b84160a821c6c36706520e32113c325044d146611e826e8a170d7c05585a2831b17840558606826b063423d81350032091612382450075140606a8325094113fe192824308e903161a6832d05710226062808889fb09ac137850f0429134e269851c89f70844071827285b7104c16d44f78c2a13c430b430985ca0cac194836706121f4a222c7f10a2a11142b187f289e700b405744ed801a02ca273c7e511bd128e1b7860c878f00b40594227849a11ca0aec24d078e128a001c15d0006025c11344a381ba093425144e1812a001226fc46108e1137606e847489b700cc0bd44d5888e1a2a1c0c44108e503d619b8381092a03d424c44d188c2069420240f58842101204fc09f01e900d604f8034813b027c04e40af815e160a058c0b10b05036606c858281d303a42c140d781ae160a016c02d0b0500c6018858281cf039c2c140e181c2160a071c0e30b0502460488582811f023c2c140a98152160a04ac0950b05132e28c854c86ef14641bb44c58a32152a259c5190a910dce28c837288f7146423d44798a3211e2251c5310b351286293859a88eb14ac2cd44738a52166a238c52d0b35) (ReplayFast.packedGroup 6 0xd54020858680b708f406e813707c606ac31a84fd08e612d40d2404182021dca007c20f003a011c2c9800f06aa010402d85a10b3e08bc0d1886b0b2e0f8c11e826a80b7083c282801d008e164c02d85cf0346104c11e87df0a1e036c0d2815b0af6072c10f8111013e027202dc355045e21ac2098596808300742c082110b09006e2208490801f083c00e80470b26016c11883e30036167c0d1823d001e09a200dc5970876038c2cb8041047a006c13485d503221202020c0e30fbe1aac122853f05be00b4020405b841e00742c980f5030e167c0d1820501ba08f42a5808b0b2e10ec007853f0442072c02d800501fe00c4057821d02e508861118221012e15b2007c23d001d022e11e83e3011617c425a80e701e5061e00e80e3014e061c059424781c607fe1f181ab0a3103d600e859307ce0ffc07a81ff0b4e08442ea4231846203840d1859e846303840718246841f083c2cc422986ca0e9423583d8841f0ec400e41ff880a06ac16d41f38356022a0a8c0d7078d04e612280d704d90386135827301ce091205dc23d01ba0c9410288ad0e4e070c04884890d4a14b2045c3e301ba08f4127826f08ea02ec1e3405384b2014a02cc5a30002179200ec0590272162c02c801d008e164c070815103e60c0404541f382d6161c0e780d104ba08cc1fc836f07920c6c09d81c304ca0aa2070c58b00b200742c981f302f20c040f683cd07f2168430880e083e70f340ce40e18a2a10cc22582b905ce03842e641db8062044439541c58572025c05380b1030f00c42bd415180b20c0428a87f3012e111426d822280b3162c02386ad0b32162c00e80470b26061c0e24007800e15642aa805901fe0ebc09d858d0796054202cc05903ad07162c08137038a10e421f80b5045a1cec428819483ab0c8c2ac8555053a01641d981d6838b160417780b4830f162c023801d0b2616040c3819d82d6161a0c3c43b039e21ac284835306aa12940ce81d50aaa01620c2c6d907a902d62cb80a70b0615ea00ec585003a02d409cc301027102d618380b50b2601c400e83010802145421987f302fe179c0e0870d100505fe200864282e30d942b140b5803a02d42c083010a2a030c0df833b0c7902d600e80b50b1504e62cb83b50a2502d6180808b008e164c0f685130a2a0ed4219844b0b2e064c2008777016a040415c85c70bd102d62008138814f02d40c3401d803a162c3568046814b025c0584029901e030c03f849a803b00a42c2401b8a960cec00d84c10396007200dc0b5003603ca046c53f057100a62cc858102e215c40b885d902e200a42c540818f7e030c0df82f70676003404680b3030a02040f0408d837e0cec061852880b707cc1dd4029837a03740e6804705aa030c0ed87bf093601fc1aa80d1045a07141198879011a15f405280a70f360aec02d80290aa6155a0b8c58b008e164c2c380bd839e04042928439087e19b40eb88510e0215bc1aa80bc81c30e5c1cc8365098502d607080f2808f02d4180804708da144a07ac59307f2165a06fc3290c2502d60b880470cde083c0b8804708da199423680b503fe084406e846d093e17c411080df096a03d40bf41ff88da07d60d1825282ff11b406e849f0442087c0e5809c82e3011c236817104aa011c236817104860da43a1817e82e309340b8804708da07d411e847108c2063411841f58c0e01c41ad836906ce1d0c31783210caa08cc114416382c618120b8c585049a011c236817103ea07fc12ac0dd09fd07fe023846d049a05c40fa8145064a07fc3448255049e17ca12ac593008e09340b881f508da090c1b487430cd6094a0ffc46d0486193a0fac04708da083c0fa847108c207fc344826f03561814055823186ca13720ffc46108821164055860483eb11b41b481ff0e8609bc344838503ea0ea430241f588da0da43a1826f070607d40df8230845311b4137868901ba18c432c849f0bb507d62d5825282e3164c200804708da10ec0b8824303ea05fe06e86f702fd07d623681f482e3164c126804704aa08a40b885e4845305c411442558b2601c402381cd04a208543304063864a090c10380f100c5094e075826e84a30404117859c849b011c236858101e208f419c826f0e860da41c7423188da17cc31a8302845310040f1846d087608f41d5821501e20ce4404826f090e1d0c16782a6841f08f402341f7847a09bc3a1836909b907d60c8874309060da426f40638a921d0c1b480630c9a13fa0bfc68904dd05c6236823d037a18c4344849304de191c217410781ba191206cc23d0c4d03560d58790819b0cb423b406788da08f42f840478b8a162c033804702f215e2044c17108a50216066807680cf160402381f5035a161c03380890c0e082419c808510520362044c58b039e0ce40238593024a165c06a81a709b2022408382c7088e05fa0fac339008e077e107830e835b0f342c3417f82fe0ae2092c8430515041e2028415092d03ce07982d881b30c9406c40f583fe11d206cc12503e9027e15b81748113101420340538d260782023c5850112164c11480530b160364023809f03ee0354324824d0a4608c4312409f8112164c11480530b16036402387f101ea1924268805301b2162c2c98229008e1fc404480f50c920c9404f40f588fa094a044c59301b2162c114825080a7162c11480d90b26)) (q (ReplayFast.packedGroup 6 0x3c2c9855d02ae154200bc0330105004e27c86f680231184345400d81e201ec10385e10a861fe2004c01f00de01e4006832b00a6004c2c086110012164c09b801f08a6200c0e084ed01fe09d40d986b5002d0036008801f0b2e014c2c0808505f214ac00681b30162066c0ad80970cb9021630887e5000614dc17c80e9050a1384366407980a601660f78586803f007c18c83390b020214029c0130b15007e0048593080206fc0f285868023003c00f8009002604dc23e805300b20cac19c8337084a0a5405f80790116004429b80170365022e10b880f01b2179a02cc0530026003c00f850508fa12cc2c9843b09d200242008137037e02fc2f3819300f2121c16783950716032c07280e906b6097c2c08219103208cc308814300b1014e00f85930876003c0098705045a162a00fc0090026003c148861700a6007c2f340538026003c148861709ee11f40048593026e13d40df832b06720cdc306842507ca17640dd84e300a612dc25e829880a70cdc1958295001204dc007811701160f7200fc5930bbe10cc0bf87f28027007c009803781e214e200fc01f0d3e004a00fc01f006e00242c980130672014c2c485ed0be6151400980f1001e1854339401f806e007c2a2801301e20ce4048c67302921aca029c20d10ea042c0f04037802600dc19c81bf0b0d00de004859304a2022200fc6370c91004e0098337037e0024029801f002617cc05b8036806b1f9437b4013803e014c04888050be615140d58009026e08dc24986730026056c37b842109721f3c01a4091812200240e082750b26100400784c70e9a03fc1dc84a910190246004801f00a600de09b85f3042a0a8200fc08900a6007c19b80370a7501e62c987bb001d00de01b81bf0b4100de2c9843b001e1c143cc80a3014206fc2e18078803f11f40298009026e109401b80eb0c5a007c0488531015a02cc14a8887001a00c401680110f82001411f808f83fa023c24e40918012014c01b862d026e03ac10a85e5015a07ac119826901221d0a01bc08900a6164c21d800f0e0a1e6405080a301a600dc2d040d38bde01e2044c4cf0b31014e0048593011202fc06980ed00a6165a076c5930012022406980ed01d608dc080c79d01ef14fc2cd80ac81db164c0048089026e034c05f816901d6073410a85cb04e609a42a282330a62058a069c101045e075c02b8580817f00242c98401001e13a408084c7026e11f4255843b04a223741f88435022a0ff413a8359072e0d0c164851b08c212bc08b40b7846e124c2a086f6813b17dc31140898112160405b80570e5a133c31240758b76001202ec6330e8500262c2800900ea01740ce809d0b26034c2828337017e0492069c00f01a6027607882110679017602e8075001203b4087800f08fa1414259859308760fe42638337074e118423284170ae6046404e84e3025203da04ec5e70bca036411a809c821f00242c980ed08761414007805d00ea0cdc05f870481db01d402e800f05221b0c30b405d80ba0386231858681130b142cc4075801201d419c808903be161c2c980e10876003c472858a81c3003c069c3390522178c30b408980ea0ce407887df055a1aca03ac009001e164c03a82590522160421d80010c221c141168089003e17a42b980d30bca14dc0d986f7002e0cac3f240d38b26003c148843b098e1c14116879909d208d440c84ef06860d6413b8657062502de07580b30a7e020e43b853c80eb05e42c3805d0b15005e0ad80170492221c10f405d8ce204ea00fc593001e0f942c885ea802711bc0978074801316140098009067202dc0ef800f0b0e21542c4401380120ce42cb81a70412004c20f801f00ba21bc0c282ae8027002400982fb04120ce42cb829501a610540418011018d034e009859306d61632004c0d3001103662c080010ac201641f782350855034e070857301a502de06c858a801303640048179001e02dc0328058816f179c1e685f88013003c06c80b7098e165c070812900120a542ca83db096e12fc23082ab0466232c0fe4009821e10542c081a701da0cac094800f098e0022079c3e7001e131c3fb40ed8002162a03ac24901d9002627485e70ae600240028069050e01d42b340e1801e131c26c859281b3165c2df859701b2082c2c340d9816e165c2c080d907ae162206cc00f098e15142d581f501d6052a05bc59709e2003c14884f70bc213c423185f507ae0f34303409d89d21da428e835b08c20b2a045c18b08f1014e2a280eb0b91011e1ce8150801f011c029800f003b033c346400f803a003c06e823d0c5621e2029c01d001e164c107804701160d540298401073606f404e84030b61027611e80dd10f209641f181ab02e20514188826b08c2142a029c00f00a60072045c20f001e164c01b800f003a079c1f180d880a709641af805308c6167a029c12100a5013612183250346037436b81c30a5e1c9c13480b702ba0d1c026809c801f161c007808b041e1dac023408b801e0074045807102760c9412180dd03861c9c07980e7089d022e023820f001e164c00e808b07f210ec1a780e10202211c255843506a6051c13c40f58152087a070c0db0039022e2cb83e303fe035c073803b0882089c0d580710115036e2c282050275027e07081a902721d0a020c3e303560382007c581001e164c023820f030e) (ReplayFast.packedGroup 6 0x464024403383120764000c189000200cc05280b10002037444a818909c604944754033824a052427181c3032600c61738667018204b4086811f057100060a18581002a00cc0c484e3024a020404a80010c2e04e4312803100ae1cb2040c015000200cc0c4858b010210cc382822f006102062718125029200c4117805703ae03fc04080a3088608dc04d879b000900ce0198580808f08dc050810080670054000858b02fa011c31281170066034a08bc6250312138c08b80330c91017e0e382e5026201a418b805f00a9045e09281490315011e0c484e3024a011c04ac0a50162110c15c408f81260bc2023c17d0312138c09281490386023c19f8295012a011c17480fb898603ec17a4047838604cc2718125000a04ac0968046812b138c092811702b218a42d6408f824a062400a814903861dac172808f026601a404a805482670434002413182620012047c125038618e407d80808093138c092811702b204cc024808f021a11a41ea813101b1065e10a823d075501b603685968307044c092810f011e0364196846b030608a20c9c0dd0985062e092811702b201d4310809b033d02be05780f301b1062609d8014830f16ac2e841858c0a16ac2d8417d8236043408e817c82ff0ddc299417d8cce019417b400390a6000a0bcc4ad000505660ac800282e71c84001417182fa000a0b5c203000505a60fc80028137026c00141638bfe000a0b0c40900050426084800282bb0fdc00140b98172000a095c12b0005047608e80028227044c00141578abe000a0a5c197000505262908002828f0f140014145856a000a086c10d0005050e3688002827316dc0014007800e09ea099c3b7000504be0e880028207001c08141298822000a092c39f0005048620780028237180c001411986ba000a08bc40d000504561a280028223187c00140fb81f6000a087c1890005042e00382c281ef096c00140f59016000a079c1fb000503b618a800281d312c400140e587d2000a070c2810005036632f800281a70c2c00140c3851a000a060c333000502fe00382b0817b1c6c00140b78d9e000a059c0070d2d02c62248002815f0f0400140ad8832000a052c45b0005028e144800281270a3c001408f877a000a042c3bf000502061e1800280ff0e8c00140798742000a03ac451000501b620d800280cb0a0c00140098012000a02fc0c106e5011e08f847907c1011600184e3073e10340ac835d08a20a5429083df05ae18a402f869906920ae2004c4e3073e002201ac46d069a1902004c0030386037422181610012130a018c59101d602b40598887006200b411f861d000a071c0474033860a0262015c003073e0f0c2a6865e8053000c1b2839f081a114420283b702b2046c1ec401f883a000a00ac587002715fc001400f8402000a004c18907d5001e1d68003800e0024007800301260a42003c029000e00542b885e70026003c001800906ea007a014c015000e00ac2ee8029054a002400780030b1e059c3d1862506761f7401a850e8057001c0ec8014805310c42c340138012004c00740158276001c004800f002a011200ec5e503d2021200ac0070736161a009c6a10a4d001e2c08003003a0022001c0030012003c2da8003001e007c003801511ca00ca003c003003e004c2c98015006600042c0800707ce00a2003c5930012000405e8581039e075400385848053164c0048001017a073c007806d046610a42c24015802a00ca009c0030012003c009850505221fc4265802b08aa179c28a80810976114a009c59301e6003c001801f0b16004c4728015802a16040408586802b1ab400440138012000c009858b003e164c00a8581017a00a42f280c3101e0b5403f80748053019400740158006007c2c9843f087210ec00784c70012162c27480710002184422985e5046a134c0ee84668027004c0078003008e160400a801f001200a4022c5f903d2128a014c8e5001d005600780030012164c014816b0bce179411a81e90bd60cbc00a842d05f209d4022404780120c9c3b780338006162a009c003003e003c00484c50b2610cc21d85970026160409d8003003e003c00484c5098e00a4203816b08c2179c36385e4805300a42e7401f801e0a4430b401380e210cc001813b0026007c2c983ff00120c9c0d3841509320b3c14f4013800601c42198013003f17642e74013801e131c004840708c21824452835b02f201e2001c01f002604ec00f80470b26000c20084f90bbe07b4225813304ea0eec07f874d0b0d000e09d801f0066000c2e740478a3e007e2c9801f008e10040f288050b0d01e62f5830d0bd1011e03c801f00e216141028237008e194a00fc599003e04ec0708584803f096403c80710276007c09b81690146035c07380a100761acc2cb8457088e056c2cd821e814702cc05685350062025433482148143035c07387430d6600ec0ad80f502ed01e603c82370f3a03dc06b80e70e8600ec37b815b0972140c166408b8276161a042c36f0bd5020e27d847d06ed01e6004800f0b1216040f4806f86de163a00fc5930012003c274843b0e4a102c1a7801e8067203c3f8849b04c60254449400389f2068c00180310222076c22e80a50571000e00180050af600ca009c1c3002613e40e484888067025431f802d0065014e07187dc8067039c057401f91b6))) (q (q (ReplayFast.packedGroup 6 0xd6c0038003052e17ac26b801e80170054001800b0ac9004603a85450466090411f851d001f0b74008400b835601d42a281c3046e196433984930256094c0da800f02b604740058177043e08e40024015801a04dc001821505421592006c003007a005407884cf00460094006800108ca001c02185d5063a0f3a012c0010b9e00fc2fa40238b2e03c419c8024802b16140008007007a0bec34180150006133c2328023079e1892011c001007a0054003800300461194274878b06c200c411784370dea15a42ad81030ce200042d185fb00ae0fec15f40318002119426482ab0466068c07580db04d1008e0008465000e0bec34183cf0bd100560008003000e00f417d86830b2e00c400a8033045e008c2ea87710e0a0bb41a88357017d008e0d5807500061514003806d01da03dc089849105ba0004049816100460e2423d40318002165c00385e90062173a006c00d0bc2123c3034047845e011600084e90f16213c21b86f506c5010e000803f88be1f7a01ec58f00061642019c0010b2e13c400386250bc200c61f9801d8a8a03b401f80f6802b165c0d580030a8a03ac00a8253046e00a200ac54501ee0b7403684fb03ea08fc03c4003802a0ec40458015003a00c40014019800e1632001c003000e1f5400c803d0bea17a42d082d1113d006600080070006007423e84230116005400083250486037414980f90f3a1e9c00c803300d2001200ec08b000611f400a8205009a022c03d804e8007000c00a83b080070054001801d00f600c61038064803b165c00a8003008600c41f1801d00ea06ac022860700b61782022c015045e0d5438081d301fe08f413f84fc808701142f9401d80020f8c003821100da06c400e80430882143a022c3e30bca016c2bb81ae8063091c2cb401d80020f8c003821100da06c41388043084e04d2001c007003a00543ea8003064a00c401ec03d0e6a160201ec6250ed6169a018c5f50be616841f1837b06b6041a00ec01500060c940f985968007001c3ea80150062011400e859707c606ac001803d0e6a016c2d1403d8bc21dac2cf400380ea01b408980f7028e124404282e10882000c33b401d8bea17cc2d085e5113e0f8c01e80750039011600a813b008d010602080450429011e12c81650bea17cc2d0803d0b9e011603680788063001c2f486250b4e188c2fd876b007a17540598078803b0b3c0b185ce802f000417e84a702a500560a18015003a005c00a8001000e163437d8433008d005e00a8017003b0004003829710da007402987a30c4a059c317401d800217a40b385ea802f000400b80150062001c00e86490846011431d865b005d007600a801d000e0cfc03a808f0136031a00ec01d00ea026a00ec0070039011e003809b008b023c00e86670d7100c62f985a10b861adc03a8046805f01fc0868084803b000427282e5052e023c178800501460b5c02f8069062e01141a38054802f005c003801500f61f54102847d06ee007403583d2803b001c2fa85e90b420b4444f83d2802f001c00a807b040a165c03681b10456000408980ed016e01d40b08093004611ec2a740158286005409d801c802b005400b80070b0e1e8c31287350b65005e10a8017033206ac0a883770b71005e0bf8075014200c200ac58700d6005404180150b0e165c071825902ca11fc35d40158b0e00bc035800108fa0ddc00381a30226005431286fb0866005a00ac0010f6208cc2f8811302a20054054816c805f161c2cb806d00fa00043d1807501da044c3038085012606e425b8179031e00ba03ec06d0b2e01e600081b1000e01d4076811302f6024c0ba802d0c02008c0a7401f803e000203bc69f031901ce2d9867100ce032c039401f8b9e0cd42f2400f8d12099c13f4007801e007c00340658002090c19280dd04f9017619d805180ca02b40ae40078e9e160400380cf0ca201da01dc46d0486094c0cc874306d213fc06684708037068400d803a809f08dc05d8205073a05442a385a506ed00660008727110e03e2003c065000e043408a801901e9001e0328006808b01e415c400785ee12f417380070ccd00ce06182b8802f005c0bd40318b72017413486b3005a086c27940298a8a0352012c5450121006604b816f002b039c06b86b30449002607282f30a2e00940434001828600040188008800f05c40a480a5057100062cc8031000e000419c86a3021e049400083390d46052403e80d9022a199c0b982b8800f0054018817d003200a42cb83650066162c0e78045089a001c2ea404581ba0d9400081250a96013c0a486670d7d00ce0928129017a044c2b982eb015d00a60888119005100661b28001003203c4015c46d03ed006600c822f008a000200cc0330002049406e823d0f4e006402782950292223c31c401980320d94000812501ba08f43d3804f029200ac33380ff036e130a027c433014a02c42868355038900ae1b2812502920bac015404581c614fc0e280b100f9001e4288437087a001c04c403380020cec090811b02ae060a00cc365000204941088129017a044c0d180af02aa0534173834d0032049c09184c3048a00ec287800500a2013c1b680c8806316640008189002a00cc2718125008a0ce42c588e5086605240e1803101f50116019800103121314022859702fa05a4024c3070b150116000804500ea) (ReplayFast.packedGroup 5 0x52c0308004801b006c006822d06aa0344428875d04c20dfc27582ef057a0652006c00d000200742c786c50016165c03a805d016617540898085097e029a00ec36f0015006e001800d0bce174c0058003000204bc30583f300da1414089814701e60ae41a0801b06aa21f43ae850d09d60b0405f401b816a002a006c0030a0a13142cb800d0b090066038800a802f024c34d81488023109c1968500801f000c02485968017004c005400d800211f4036807501ee03b408981a701d2028c0b0849105c200e423d400b80b2001e2c580038026000c005800d000e11b403140078006002c09d846d000e17a411e80dd01be17ac3648000801b002c001800d0b02003c008801908fa0c9400383b1002e00743124019801e003400580030046165c27880190bc1004600180350bea13e43f98510801f003c001800d0b02001c005801108da0ec42fa805700e6065a006c001001a0fb400380030016004414b838d002a163a00bc03b0001003e00180eb0016019a006c0070006002c00d8325002e003400786230b62007602b82b3019600aa007c325048611b4007400d8002002c00d80070006003409b801d0c46108c000824308da094c0c88743027e0da407f847101e6060200ec24308da186200bc00b0006006c01a8007002200342d085f30002001c2f4846d052e043c0d5838d0bd619d4167849508c2110400b868906b60e4200dc0070006002c006813708da085400d846d013e05040c2401b800217a42d085f30bca0c7c31a813d0bd612840c882d3018900660038243017100460008297071a1a0a006c5970006002c236800d04860c94007c24f09250036001800b0b2e003c2cf800d030e0102007c07508da01b407b814b02260b74122801b06d211d425b8084801b00042cb80070bd2173c2e183f300060072005c003001a002c00780010022119409b84cf00ed004601284cf0c9206ac2a284cf01e2004434f860680231704000400f801600340018001001e0fd40088037045e0064022831d0029004600781370d3e007a007c037001e08bc2cb8705086603c400081ab0a8a132433985bd04660b743a082aa801f000427480f1099217cc0d5800f0022198a007c00100ea15142f286730b7a08ec00780aa8017000c00580888047000c01140258bea13c42f94023800e027409b84cf0c9215140d5802301d6094c0148241047e0b74016804b01c2009a011c4cf0bea16042a2813700ae0acc06585070051002e000800d07ea001c00582fb0d060056132800080170004006800300160cd43d88233002a008c02380eb05261e7404640238b2217f200ac001001a04dc274800b0f16)) (q (ReplayFast.packedGroup 3 0xa5c00a85e10042183c2ea801b0ba20df400885968037000c006859702d6006a00ac00b001a165c0f8806d002900460058001001a07c4264833905f20bcc06c82e305fe0d6c00884e906c2042a00dc1e30013084c005800d06720dbc35382e900110056005800d06720574089816101b1003600681430b310036009800d002a005e09b8307000d005600a831b0646005c2c64015801a161c00083ed002a00040058017052e0dc409d401780161d3c08485d6801b003418c859700a20c8c2c6400d800200341fa801500de002a006c00d0632165c03a80170002002c2cb805d052e01d418c831b064602cc30d85d5005e) (q (ReplayFast.packedGroup 2 0x1b7c00280d90006002c223800d067204ac0a2815f01de122c24683948007000c0044001801600340f8833909ce001c23e800f0002001c1f681ad0002002c097858d001a07c419c867d01ca164417c82f3105200141e4827501b20b8c082831d05360bfc07e82cf06b6092a003c0010032001c006859702d6) (ReplayFast.packedGroup 0 0x4c0008017001600342cb816b000204dc0f883390cfa03943f282f91052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470949 : (runProg 6 (evenMask 217) (s2470949,get4 s2470949 0) p2470949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h3 h22 h28 h58 h60 h64 h74 h93 h94 h106 h110 h122 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u86 := (R (R u3 Z3901 3) u22 22)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470949 := ⟨⟨⟨⟨⟨(R u65 Z22 65),Z1422,(R u60 Z2662 60),Z4044⟩,⟨Z591,Z1751,(R (R Z2880 u64 64) u184 184),Z591⟩,⟨Z879,(R (R (R Z2194 u11 11) u35 35) u171 171),(R u121 (R u93 Z3149 93) 121),Z879⟩,⟨(R u71 Z1165 71),Z2466,(R u3 Z3895 3),(R u71 Z1165 71)⟩⟩,⟨⟨(R Z188 u67 67),(R (R u93 Z1495 93) u94 94),(R Z2697 u124 124),Z4109⟩,⟨Z668,(R (R Z1844 u4 4) u164 164),(R u57 Z2923 57),Z668⟩,⟨Z945,(R u60 Z2233 60),Z3245,Z945⟩,⟨Z1217,(R u121 Z2519 121),Z3942,Z1217⟩⟩,⟨⟨(R u71 Z366 71),Z1585,(R Z2776 u22 22),Z4157⟩,⟨(R u71 Z746 71),(R u37 Z1911 37),(R u121 Z2944 121),(R u71 Z746 71)⟩,⟨Z999,Z2276,Z3305,Z999⟩,⟨(R u121 Z1271 121),(R Z2591 u122 122),Z3972,(R u121 Z1271 121)⟩⟩,⟨⟨Z523,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2806,Z523⟩,⟨Z795,(R Z2059 u103 103),(R u121 Z3039 121),Z795⟩,⟨(R u93 (R u86 Z1058 86) 93),Z2394,Z3602,(R u93 (R u86 Z1058 86) 93)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z2646,Z3997,(R (R (R Z1340 u74 74) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1428,Z2666,Z4049⟩,⟨Z597,(R u106 Z1755 106),Z2888,Z597⟩,⟨Z894,Z2205,(R (R (R Z3180 u58 58) u64 64) u190 190),Z894⟩,⟨(R u71 Z1172 71),Z2480,(R u3 Z3905 3),(R u71 Z1172 71)⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22),Z1512,(R u37 Z2706 37),Z4141⟩,⟨Z680,Z1866,(R u57 Z2927 57),Z680⟩,⟨Z952,(R u60 Z2243 60),Z3259,Z952⟩,⟨(R u86 Z1222 86),(R u121 Z2532 121),Z3952,(R u86 Z1222 86)⟩⟩,⟨⟨(R u71 Z370 71),(R u93 Z1590 93),(R u86 Z2786 86),Z4163⟩,⟨Z754,(R u101 Z1935 101),(R u60 (R u57 Z3001 57) 60),Z754⟩,⟨Z1009,(R u101 Z2320 101),(R Z3312 u124 124),Z1009⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z2615 u35 35) u179 179),Z3976,(R u121 (R u93 Z1279 93) 121)⟩⟩,⟨⟨Z535,(R Z1653 u94 94),Z2833,Z535⟩,⟨Z799,(R u121 (R u106 Z2100 106) 121),(R u57 Z3106 57),Z799⟩,⟨(R u86 Z1105 86),Z2418,Z3665,(R u86 Z1105 86)⟩,⟨(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z2650,Z4022,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z179,Z1437,Z2677,Z4073⟩,⟨(R u93 Z628 93),(R Z1761 u97 97),Z2907,(R u93 Z628 93)⟩,⟨(R u86 Z902 86),Z2219,(R (R Z3206 u94 94) u122 122),(R u86 Z902 86)⟩,⟨Z1182,(R Z2485 u110 110),(R u3 Z3925 3),Z1182⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z1521 u22 22) u29 29),Z2748,Z4146⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2936 121),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R Z964 u67 67),Z2254,Z3263,(R Z964 u67 67)⟩,⟨Z1226,Z2554,Z3956,Z1226⟩⟩,⟨⟨(R u65 Z430 65),(R u93 Z1595 93),(R u86 Z2792 86),(R u65 Z430 65)⟩,⟨Z774,Z2028,(R u57 Z3011 57),Z774⟩,⟨Z1020,Z2339,Z3324,Z1020⟩,⟨Z1305,Z2633,Z3982,Z1305⟩⟩,⟨⟨Z546,Z1657,Z2841,Z546⟩,⟨Z803,(R (R (R u106 Z2164 106) u110 110) u122 122),(R u57 Z3117 57),Z803⟩,⟨(R u86 Z1121 86),(R Z2430 u103 103),Z3746,(R u86 Z1121 86)⟩,⟨Z1386,Z2654,Z4029,Z1386⟩⟩⟩,⟨⟨⟨Z184,(R Z1446 u124 124),Z2685,Z4078⟩,⟨(R u93 Z637 93),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2911,(R u93 Z637 93)⟩,⟨(R u86 Z907 86),Z2223,Z3211,(R u86 Z907 86)⟩,⟨(R u86 Z1210 86),(R u57 Z2490 57),(R u3 Z3935 3),(R u86 Z1210 86)⟩⟩,⟨⟨(R u71 Z321 71),(R u93 Z1581 93),Z2758,Z4151⟩,⟨(R u71 Z739 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2940 121),(R u71 Z739 71)⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),(R u106 Z2262 106),Z3298,(R (R (R Z992 u19 19) u28 28) u148 148)⟩,⟨(R u57 Z1239 57),(R (R Z2565 u58 58) u178 178),Z3962,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u42 42),Z1606,(R u86 Z2797 86),(R (R (R Z462 u2 2) u9 9) u42 42)⟩,⟨Z788,Z2054,(R u57 Z3015 57),Z788⟩,⟨(R u86 Z1050 86),(R Z2351 u42 42),Z3420,(R u86 Z1050 86)⟩,⟨(R (R Z1336 u94 94) u122 122),Z2642,Z3992,(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u140 140),(R (R (R Z1734 u2 2) u33 33) u42 42),(R Z2856 u103 103),(R (R (R Z572 u4 4) u28 28) u140 140)⟩,⟨(R u65 Z849 65),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),(R u121 (R u93 Z3138 93) 121),(R u65 Z849 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z2444,Z3820,(R (R u86 Z1127 86) u94 94)⟩,⟨Z1391,(R u60 Z2658 60),Z4035,Z1391⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1423,Z2663,Z4045⟩,⟨(R Z593 u74 74),(R u106 Z1752 106),(R (R Z2881 u64 64) u184 184),(R Z593 u74 74)⟩,⟨(R (R (R Z887 u2 2) u17 17) u22 22),(R (R (R Z2195 u11 11) u35 35) u171 171),(R u121 (R u93 Z3150 93) 121),(R (R (R Z887 u2 2) u17 17) u22 22)⟩,⟨(R u71 Z1167 71),Z2468,(R u3 Z3897 3),(R u71 Z1167 71)⟩⟩,⟨⟨(R Z189 u67 67),(R (R u93 Z1496 93) u94 94),(R Z2698 u124 124),Z4110⟩,⟨Z671,Z1846,(R u57 Z2924 57),Z671⟩,⟨Z947,(R u60 Z2240 60),Z3247,Z947⟩,⟨(R u86 Z1219 86),(R u121 Z2523 121),Z3943,(R u86 Z1219 86)⟩⟩,⟨⟨(R u71 Z367 71),Z1586,Z2780,Z4158⟩,⟨(R u71 Z748 71),(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122),(R u71 Z748 71)⟩,⟨Z1000,(R u37 Z2278 37),Z3306,Z1000⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z2592 u122 122),Z3973,(R u121 (R u93 Z1274 93) 121)⟩⟩,⟨⟨Z525,Z1639,Z2808,Z525⟩,⟨Z796,Z2064,(R u121 Z3040 121),Z796⟩,⟨Z1062,(R (R Z2404 u15 15) u39 39),Z3613,Z1062⟩,⟨Z1341,Z2647,Z3998,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1431,(R u60 Z2667 60),Z4067⟩,⟨(R Z598 u74 74),(R u106 Z1756 106),Z2890,(R Z598 u74 74)⟩,⟨(R u86 Z895 86),Z2214,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u86 Z895 86)⟩,⟨(R u71 Z1174 71),(R Z2482 u110 110),(R u3 Z3909 3),(R u71 Z1174 71)⟩⟩,⟨⟨Z284,Z1513,(R Z2722 u181 181),Z4142⟩,⟨(R (R Z699 u74 74) u94 94),Z1868,(R u57 Z2928 57),(R (R Z699 u74 74) u94 94)⟩,⟨Z954,(R u106 Z2250 106),Z3260,Z954⟩,⟨(R u86 Z1223 86),(R Z2537 u97 97),Z3953,(R u86 Z1223 86)⟩⟩,⟨⟨Z386,(R u93 Z1591 93),(R u86 Z2788 86),Z4164⟩,⟨Z758,(R u101 Z1937 101),(R u60 (R u57 Z3002 57) 60),Z758⟩,⟨Z1017,(R u101 Z2322 101),(R Z3313 u124 124),Z1017⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z2618 u19 19) u35 35) u179 179),Z3978,(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨Z538,(R Z1654 u94 94),Z2834,Z538⟩,⟨Z800,(R u121 Z2102 121),(R u57 Z3110 57),Z800⟩,⟨(R u86 Z1108 86),Z2420,Z3666,(R u86 Z1108 86)⟩,⟨(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2651,Z4026,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z181,(R Z1442 u124 124),Z2679,Z4074⟩,⟨Z629,Z1799,Z2908,Z629⟩,⟨(R u86 Z903 86),Z2220,(R (R (R Z3207 u94 94) u110 110) u122 122),(R u86 Z903 86)⟩,⟨Z1200,Z2486,(R u3 Z3927 3),Z1200⟩⟩,⟨⟨(R u86 Z293 86),Z1553,Z2753,Z4147⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R u101 Z1891 101),(R u121 Z2937 121),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R Z966 u67 67),Z2256,Z3292,(R Z966 u67 67)⟩,⟨Z1227,Z2560,Z3958,Z1227⟩⟩,⟨⟨(R u65 Z431 65),Z1597,Z2793,(R u65 Z431 65)⟩,⟨Z777,Z2051,(R u57 Z3012 57),Z777⟩,⟨Z1021,Z2343,Z3376,Z1021⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2636,Z3984,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u140 140),(R Z1658 u94 94),Z2843,(R (R (R Z569 u11 11) u28 28) u140 140)⟩,⟨Z804,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R u121 Z3132 121),Z804⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z2432 u103 103),Z3754,(R (R u86 Z1123 86) u94 94)⟩,⟨Z1388,(R u60 Z2655 60),Z4030,Z1388⟩⟩⟩,⟨⟨⟨Z185,(R u93 Z1487 93),Z2686,Z4106⟩,⟨(R u93 Z644 93),(R (R Z1839 u35 35) u164 164),(R u57 Z2919 57),(R u93 Z644 93)⟩,⟨(R u86 Z908 86),(R u60 Z2229 60),(R (R Z3232 u64 64) u191 191),(R u86 Z908 86)⟩,⟨(R u86 Z1212 86),(R u57 Z2493 57),(R u3 Z3937 3),(R u86 Z1212 86)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u93 Z1582 93),Z2764,Z4153⟩,⟨(R u71 Z740 71),Z1905,(R u121 Z2941 121),(R u71 Z740 71)⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R u106 Z2264 106),Z3299,(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R u121 Z1265 121),(R (R Z2567 u58 58) u178 178),Z3963,(R u121 Z1265 121)⟩⟩,⟨⟨(R (R (R Z464 u2 2) u9 9) u42 42),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u86 Z2798 86),(R (R (R Z464 u2 2) u9 9) u42 42)⟩,⟨Z790,Z2056,(R u121 Z3036 121),Z790⟩,⟨(R u93 (R u86 Z1051 86) 93),Z2382,Z3491,(R u93 (R u86 Z1051 86) 93)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z2643,Z3993,(R (R (R Z1337 u74 74) u94 94) u122 122)⟩⟩,⟨⟨Z577,(R (R (R Z1737 u2 2) u33 33) u42 42),(R Z2858 u103 103),Z577⟩,⟨(R u65 Z851 65),Z2170,(R u121 Z3142 121),(R u65 Z851 65)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z2458 u64 64) u176 176),Z3823,(R (R u86 Z1128 86) u94 94)⟩,⟨Z1392,Z2659,Z4038,Z1392⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1425,(R u60 Z2664 60),Z4046⟩,⟨(R Z595 u74 74),(R u106 Z1753 106),(R (R Z2884 u64 64) u184 184),(R Z595 u74 74)⟩,⟨(R u86 Z891 86),Z2201,Z3158,(R u86 Z891 86)⟩,⟨(R u71 Z1169 71),Z2470,(R u3 Z3899 3),(R u71 Z1169 71)⟩⟩,⟨⟨(R Z190 u67 67),(R (R u93 Z1497 93) u94 94),(R Z2699 u124 124),Z4112⟩,⟨(R Z675 u142 142),Z1858,(R u57 Z2925 57),(R Z675 u142 142)⟩,⟨Z948,Z2241,Z3252,Z948⟩,⟨(R u86 Z1220 86),(R u121 Z2525 121),Z3945,(R u86 Z1220 86)⟩⟩,⟨⟨(R u71 Z368 71),Z1588,Z2781,Z4160⟩,⟨(R u71 Z749 71),(R u101 Z1932 101),Z2999,(R u71 Z749 71)⟩,⟨Z1002,(R u37 Z2281 37),Z3310,Z1002⟩,⟨(R u121 Z1276 121),(R Z2593 u122 122),Z3974,(R u121 Z1276 121)⟩⟩,⟨⟨Z526,Z1641,Z2811,Z526⟩,⟨Z797,(R u121 (R u106 Z2093 106) 121),(R u121 Z3041 121),Z797⟩,⟨(R u93 Z1067 93),Z2411,Z3635,(R u93 Z1067 93)⟩,⟨(R (R (R Z1363 u19 19) u28 28) u155 155),Z2648,Z4017,(R (R (R Z1363 u19 19) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1432,Z2674,Z4071⟩,⟨Z599,Z1757,Z2891,Z599⟩,⟨(R u86 Z897 86),Z2217,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u86 Z897 86)⟩,⟨(R u71 Z1175 71),(R Z2483 u110 110),(R u3 Z3915 3),(R u71 Z1175 71)⟩⟩,⟨⟨(R u86 Z287 86),Z1516,(R u101 Z2736 101),Z4143⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1869,(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z958,(R u106 Z2251 106),Z3261,Z958⟩,⟨(R u86 Z1224 86),Z2541,Z3954,(R u86 Z1224 86)⟩⟩,⟨⟨(R u65 Z424 65),(R u93 Z1592 93),Z2790,Z4167⟩,⟨Z770,(R u101 Z1938 101),(R u60 (R u57 Z3003 57) 60),Z770⟩,⟨Z1018,(R Z2325 u110 110),(R Z3315 u124 124),Z1018⟩,⟨Z1288,(R (R (R Z2619 u19 19) u35 35) u179 179),Z3979,Z1288⟩⟩,⟨⟨(R Z541 u67 67),(R Z1655 u94 94),Z2837,(R Z541 u67 67)⟩,⟨Z801,(R u121 Z2106 121),(R u57 Z3111 57),Z801⟩,⟨(R u86 Z1109 86),Z2424,Z3668,(R u86 Z1109 86)⟩,⟨Z1373,(R u60 Z2652 60),Z4027,Z1373⟩⟩⟩,⟨⟨⟨Z182,(R Z1444 u124 124),Z2680,Z4075⟩,⟨(R u93 Z631 93),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2909,(R u93 Z631 93)⟩,⟨Z904,Z2221,(R (R (R Z3209 u94 94) u110 110) u122 122),Z904⟩,⟨(R (R (R Z1205 u8 8) u22 22) u23 23),(R Z2487 u110 110),(R u3 Z3929 3),(R (R (R Z1205 u8 8) u22 22) u23 23)⟩⟩,⟨⟨(R Z295 u69 69),Z1560,Z2754,Z4148⟩,⟨(R u71 Z733 71),(R u101 Z1892 101),(R u121 Z2938 121),(R u71 Z733 71)⟩,⟨(R Z969 u67 67),Z2258,Z3293,(R Z969 u67 67)⟩,⟨Z1228,(R (R Z2562 u58 58) u178 178),Z3959,Z1228⟩⟩,⟨⟨(R Z436 u74 74),Z1598,(R u86 Z2794 86),(R Z436 u74 74)⟩,⟨Z785,Z2052,(R u57 Z3013 57),Z785⟩,⟨Z1022,Z2345,Z3415,Z1022⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2639,Z3987,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),Z1712,Z2850,(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140)⟩,⟨Z805,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 Z3136 121),Z805⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z2433 u103 103),Z3756,(R (R u86 Z1124 86) u94 94)⟩,⟨Z1389,(R u60 Z2656 60),Z4032,Z1389⟩⟩⟩,⟨⟨⟨Z186,(R u93 Z1490 93),Z2689,Z4107⟩,⟨(R Z647 u69 69),(R (R (R Z1842 u4 4) u35 35) u164 164),(R u57 Z2920 57),(R Z647 u69 69)⟩,⟨(R u86 Z909 86),(R u60 Z2231 60),(R (R Z3233 u64 64) u191 191),(R u86 Z909 86)⟩,⟨Z1213,(R u57 Z2499 57),Z3939,Z1213⟩⟩,⟨⟨(R u71 Z364 71),(R u93 Z1583 93),Z2767,Z4154⟩,⟨(R u71 Z742 71),(R u37 Z1908 37),(R u121 Z2942 121),(R u71 Z742 71)⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),Z2267,Z3300,(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z2588 u122 122),Z3965,(R u121 (R u93 Z1268 93) 121)⟩⟩,⟨⟨Z520,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u86 Z2799 86),Z520⟩,⟨Z791,Z2057,(R u121 Z3037 121),Z791⟩,⟨(R u93 (R u86 Z1054 86) 93),Z2385,Z3522,(R u93 (R u86 Z1054 86) 93)⟩,⟨(R (R Z1338 u74 74) u122 122),Z2644,Z3994,(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨Z579,(R u106 Z1749 106),Z2859,Z579⟩,⟨Z859,(R (R Z2191 u35 35) u171 171),(R u121 Z3143 121),Z859⟩,⟨(R u71 Z1161 71),(R (R Z2460 u64 64) u176 176),Z3854,(R u71 Z1161 71)⟩,⟨Z1393,Z2660,Z4042,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z1426,(R u60 Z2665 60),Z4048⟩,⟨(R Z596 u74 74),Z1754,(R (R Z2885 u64 64) u184 184),(R Z596 u74 74)⟩,⟨Z892,Z2203,(R (R (R Z3179 u58 58) u64 64) u190 190),Z892⟩,⟨(R u71 Z1171 71),Z2479,(R u3 Z3903 3),(R u71 Z1171 71)⟩⟩,⟨⟨(R Z191 u67 67),(R (R u93 Z1498 93) u94 94),(R u37 Z2703 37),Z4140⟩,⟨(R Z676 u142 142),Z1865,(R u57 Z2926 57),(R Z676 u142 142)⟩,⟨Z950,(R u60 Z2242 60),Z3258,Z950⟩,⟨(R u86 Z1221 86),(R u121 Z2529 121),Z3948,(R u86 Z1221 86)⟩⟩,⟨⟨(R u71 Z369 71),Z1589,(R u86 Z2783 86),Z4161⟩,⟨(R u71 Z751 71),(R u101 Z1934 101),(R u60 (R u57 Z3000 57) 60),(R u71 Z751 71)⟩,⟨Z1008,(R u101 Z2317 101),(R Z3311 u124 124),Z1008⟩,⟨(R u121 Z1277 121),Z2594,Z3975,(R u121 Z1277 121)⟩⟩,⟨⟨Z529,Z1649,(R (R Z2829 u23 23) u39 39),Z529⟩,⟨Z798,(R u121 (R u106 Z2096 106) 121),Z3105,Z798⟩,⟨(R u86 Z1103 86),Z2414,Z3663,(R u86 Z1103 86)⟩,⟨(R (R (R Z1364 u11 11) u28 28) u155 155),(R u60 Z2649 60),Z4019,(R (R (R Z1364 u11 11) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1434,Z2676,Z4072⟩,⟨Z626,(R u106 Z1758 106),Z2906,Z626⟩,⟨(R u86 Z901 86),Z2218,(R (R Z3205 u110 110) u122 122),(R u86 Z901 86)⟩,⟨Z1177,(R Z2484 u110 110),(R u3 Z3923 3),Z1177⟩⟩,⟨⟨(R u86 Z289 86),Z1519,(R u101 Z2742 101),Z4145⟩,⟨(R (R Z702 u94 94) u110 110),Z1870,(R u121 Z2935 121),(R (R Z702 u94 94) u110 110)⟩,⟨Z961,(R u106 Z2253 106),Z3262,Z961⟩,⟨Z1225,Z2548,Z3955,Z1225⟩⟩,⟨⟨(R u65 Z427 65),(R u93 Z1594 93),Z2791,(R u65 Z427 65)⟩,⟨Z771,Z2011,(R u57 Z3010 57),Z771⟩,⟨Z1019,Z2332,(R Z3316 u124 124),Z1019⟩,⟨Z1296,Z2626,Z3981,Z1296⟩⟩,⟨⟨(R Z545 u67 67),(R Z1656 u94 94),Z2839,(R Z545 u67 67)⟩,⟨Z802,(R u121 Z2109 121),(R u57 Z3116 57),Z802⟩,⟨(R u86 Z1112 86),Z2427,Z3670,(R u86 Z1112 86)⟩,⟨Z1384,Z2653,Z4028,Z1384⟩⟩⟩,⟨⟨⟨Z183,(R Z1445 u124 124),Z2683,Z4077⟩,⟨(R u93 Z635 93),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2910,(R u93 Z635 93)⟩,⟨Z906,Z2222,(R (R (R Z3210 u94 94) u110 110) u122 122),Z906⟩,⟨(R u86 Z1209 86),Z2488,(R u3 Z3931 3),(R u86 Z1209 86)⟩⟩,⟨⟨(R u71 Z320 71),(R u93 Z1580 93),Z2755,Z4149⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),(R u121 Z2939 121),(R u71 Z736 71)⟩,⟨Z970,(R u106 Z2260 106),Z3294,Z970⟩,⟨Z1235,(R (R Z2563 u58 58) u178 178),Z3960,Z1235⟩⟩,⟨⟨Z452,Z1604,(R u86 Z2795 86),Z452⟩,⟨Z787,Z2053,(R u57 Z3014 57),Z787⟩,⟨(R (R (R (R (R Z1044 u5 5) u17 17) u22 22) u23 23) u29 29),Z2349,Z3417,(R (R (R (R (R Z1044 u5 5) u17 17) u22 22) u23 23) u29 29)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2641,Z3991,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),Z1724,(R Z2855 u103 103),(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140)⟩,⟨(R u65 Z840 65),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R u121 Z3137 121),(R u65 Z840 65)⟩,⟨(R (R u86 Z1126 86) u94 94),Z2435,Z3816,(R (R u86 Z1126 86) u94 94)⟩,⟨Z1390,Z2657,Z4033,Z1390⟩⟩⟩,⟨⟨⟨Z187,(R (R u93 Z1494 93) u94 94),Z2692,Z4108⟩,⟨Z652,(R (R (R Z1843 u4 4) u35 35) u164 164),(R u57 Z2922 57),Z652⟩,⟨Z944,Z2232,(R (R Z3234 u64 64) u191 191),Z944⟩,⟨Z1215,(R u121 Z2516 121),Z3940,Z1215⟩⟩,⟨⟨(R u71 Z365 71),Z1584,Z2770,Z4156⟩,⟨(R u71 Z745 71),(R u37 Z1910 37),(R u121 Z2943 121),(R u71 Z745 71)⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R Z2274 u124 124),Z3304,(R (R (R Z996 u4 4) u28 28) u148 148)⟩,⟨(R u121 Z1270 121),(R Z2589 u122 122),Z3968,(R u121 Z1270 121)⟩⟩,⟨⟨Z522,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2800,Z522⟩,⟨Z794,(R Z2058 u103 103),(R u121 Z3038 121),Z794⟩,⟨(R u86 Z1056 86),Z2388,Z3551,(R u86 Z1056 86)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z2645,Z3995,(R (R (R Z1339 u74 74) u94 94) u122 122)⟩⟩,⟨⟨Z582,Z1750,Z2863,Z582⟩,⟨Z864,(R (R Z2193 u11 11) u171 171),(R u121 (R u93 Z3144 93) 121),Z864⟩,⟨(R u71 Z1163 71),(R (R Z2461 u64 64) u176 176),Z3868,(R u71 Z1163 71)⟩,⟨Z1421,(R u60 Z2661 60),Z4043,Z1421⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470949 ok2470949)
