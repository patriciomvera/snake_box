import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2486715 : Store4 := (node (node (node (node (node (lf 286725) (lf 417811) (lf 1013430876934635680) (lf 286725)) (node (lf 3691241495) (lf 96114251527134608856825886) (lf 68726792233005) (lf 3691241495)) (node (lf 53328528744465) (lf 7315496973) (lf 7986798647) (lf 53328528744465)) (node (lf 97318121824393) (lf 14967070875) (lf 3277079) (lf 97318121824393))) (node (node (lf 11275534473) (lf 855785096552530070) (lf 1876069) (lf 11275534473)) (node (lf 119307817394327) (lf 140200551833759) (lf 139104127393965) (lf 119307817394327)) (node (lf 123708011454609) (lf 15101206673) (lf 17114816699) (lf 123708011454609)) (node (lf 1417261) (lf 68725718556749) (lf 3260747) (lf 1417261))) (node (node (lf 1187857) (lf 9224227823600260169882) (lf 130857454854370) (lf 1187857)) (node (lf 50579682598924) (lf 5704884293) (lf 15906709713) (lf 50579682598924)) (node (lf 15369347241) (lf 14564368595) (lf 572024230805094494) (lf 15369347241)) (node (lf 4058562945784431853606) (lf 139103053717709) (lf 3252619) (lf 4058562945784431853606))) (node (node (lf 1269907) (lf 35738356244535) (lf 7449976939) (lf 1269907)) (node (lf 12819095703) (lf 7046995977) (lf 2007267) (lf 12819095703)) (node (lf 127005875314855) (lf 6510288981) (lf 3252619) (lf 127005875314855)) (node (lf 11215841098488869093392) (lf 139652943790238) (lf 1867876) (lf 11215841098488869093392)))) (node (node (node (lf 872488965) (lf 12282388643) (lf 6778806307) (lf 872488965)) (node (lf 100615985488019) (lf 106115691405487) (lf 16980484331) (lf 100615985488019)) (node (lf 87046201075363972919820304) (lf 15906513101) (lf 8389615723) (lf 87046201075363972919820304)) (node (lf 1400875) (lf 1810525) (lf 3178785) (lf 1400875))) (node (node (lf 42333143932933) (lf 106115288719529) (lf 57181383442500) (lf 42333143932933)) (node (lf 1269787) (lf 35738289045536) (lf 1648378493627318318) (lf 1269787)) (node (lf 6644129827) (lf 6107603027) (lf 68727664902236) (lf 6644129827)) (node (lf 59376849494058) (lf 105181121531399715726917660) (lf 3195229) (lf 59376849494058))) (node (node (lf 3288473609) (lf 12550774941) (lf 130857387704486) (lf 3288473609)) (node (lf 2214846487) (lf 5704818693) (lf 130857454665904) (lf 2214846487)) (node (lf 1368103) (lf 9003002018649834406084) (lf 572022031244836926) (lf 1368103)) (node (lf 12819226795) (lf 1826911) (lf 138548666662936) (lf 12819226795))) (node (node (lf 14295474323) (lf 35738356211759) (lf 7181459499) (lf 14295474323)) (node (lf 1318945) (lf 745549) (lf 2056403) (lf 1318945)) (node (lf 1035923583082487970) (lf 123709622493337) (lf 3350935) (lf 1035923583082487970)) (node (lf 11879702697) (lf 436900846807679008) (lf 11879702697) (lf 11879702697)))) (node (node (node (lf 1677795333) (lf 531458844581576742) (lf 13060772241828668530722) (lf 1677795333)) (node (lf 48380659310614) (lf 106115691372703) (lf 16980484325) (lf 48380659310614)) (node (lf 123705863954585) (lf 14832738445) (lf 8255266875) (lf 123705863954585)) (node (lf 58826892337187) (lf 68725718605909) (lf 3178801) (lf 58826892337187))) (node (node (lf 95118293082253) (lf 101717040758936) (lf 1892455) (lf 95118293082253)) (node (lf 10404368998033204142098) (lf 4362469408) (lf 17114718439) (lf 10404368998033204142098)) (node (lf 1466531) (lf 14698586323) (lf 8389492828) (lf 1466531)) (node (lf 1941677) (lf 139103053766869) (lf 3318163) (lf 1941677))) (node (node (lf 14026940553) (lf 16980123821) (lf 7047274537) (lf 14026940553)) (node (lf 4228112411) (lf 125908377247941) (lf 974931) (lf 4228112411)) (node (lf 56628003282983) (lf 531476438982377494) (lf 140203773386943) (lf 56628003282983)) (node (lf 1450033) (lf 69825498701855) (lf 1409068) (lf 1450033))) (node (node (lf 14228357272) (lf 69823350956063) (lf 9224444023324234498218) (lf 14228357272)) (node (lf 53330676293663) (lf 1925339) (lf 1126034062429536434) (lf 53330676293663)) (node (lf 26391030841352) (lf 1794139) (lf 3162383) (lf 26391030841352)) (node (lf 11879686289) (lf 123710025179297) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 2751602697) (lf 105015642841255) (lf 15772475619) (lf 2751602697)) (node (lf 10805780631) (lf 140200551866551) (lf 16980484269) (lf 10805780631)) (node (lf 123705863938193) (lf 6510223377) (lf 16980599003) (lf 123705863938193)) (node (lf 129204361732267) (lf 53332555767837) (lf 3350935) (lf 129204361732267))) (node (node (lf 1302673) (lf 549473243359494170) (lf 4353927054535982596134) (lf 1302673)) (node (lf 18143888236557) (lf 12953526449) (lf 140203773485231) (lf 18143888236557)) (node (lf 15235113123) (lf 50583441154130) (lf 16980484317) (lf 15235113123)) (node (lf 4228243499) (lf 123709890928797) (lf 3211631) (lf 4228243499))) (node (node (lf 7674638256168252833928) (lf 138551351525548) (lf 15638257833) (lf 7674638256168252833928)) (node (lf 6375858207) (lf 4765294601) (lf 811059) (lf 6375858207)) (node (lf 10847144912193109418018) (lf 5973385241) (lf 140203706269886) (lf 10847144912193109418018)) (node (lf 35737416605737) (lf 140202833862875) (lf 1572928) (lf 35737416605737))) (node (node (lf 30238650343447) (lf 69823216705583) (lf 68726792478765) (lf 30238650343447)) (node (lf 35736342732817) (lf 6241787981) (lf 8523800679) (lf 35736342732817)) (node (lf 57177826205704) (lf 4501428942933745877018) (lf 3293455) (lf 57177826205704)) (node (lf 12953460881) (lf 1013431976714764496) (lf 12953460881) (lf 12953460881))))) (node (node (node (node (lf 141839281831940) (lf 3959873587) (lf 1859683) (lf 141839281831940)) (node (lf 10256632915856673923090) (lf 96114251527134608588390430) (lf 13429720636300764741676) (lf 10256632915856673923090)) (node (lf 53330676293657) (lf 3984911095072614285324) (lf 974903) (lf 53330676293657)) (node (lf 128105521160359) (lf 14698569883) (lf 3326231) (lf 128105521160359))) (node (node (lf 15944059559941) (lf 828762948696850582) (lf 59930162520133) (lf 15944059559941)) (node (lf 14563877001) (lf 7084410014100092207262) (lf 1957999) (lf 14563877001)) (node (lf 1335331) (lf 123159329734800) (lf 16846250171) (lf 1335331)) (node (lf 59926672416811) (lf 68725718556701) (lf 3293515) (lf 59926672416811))) (node (node (lf 2214731789) (lf 12953542829) (lf 1071984270166999206) (lf 2214731789)) (node (lf 1286285) (lf 6778626117) (lf 130857723298000) (lf 1286285)) (node (lf 11544101026) (lf 14832804051) (lf 572024230805094462) (lf 11544101026)) (node (lf 12819243183) (lf 139103053717661) (lf 3187075) (lf 12819243183))) (node (node (lf 12013723795) (lf 35738356244527) (lf 7315742819) (lf 12013723795)) (node (lf 14966579351) (lf 7047094281) (lf 2007251) (lf 14966579351)) (node (lf 127005875298467) (lf 53332287332377) (lf 3260675) (lf 127005875298467)) (node (lf 11215908654132681342992) (lf 1843297) (lf 1884262) (lf 11215908654132681342992)))) (node (node (node (lf 4630585349) (lf 12282388627) (lf 7181492323) (lf 4630585349)) (node (lf 86871620378770) (lf 106115691405471) (lf 15906726061) (lf 86871620378770)) (node (lf 106113677910173) (lf 14832738501) (lf 8389615707) (lf 106113677910173)) (node (lf 32438747504683) (lf 53332555817045) (lf 3227943) (lf 32438747504683))) (node (node (lf 42334217805837) (lf 106115288719513) (lf 59380406698052) (lf 42334217805837)) (node (lf 32437673631771) (lf 4362584112) (lf 1648386740300103726) (lf 32437673631771)) (node (lf 441380254091886627) (lf 5704933395) (lf 8389607532) (lf 441380254091886627)) (node (lf 59376648142860) (lf 123709890978005) (lf 3277149) (lf 59376648142860))) (node (node (lf 3288604689) (lf 16980074669) (lf 1908841) (lf 3288604689)) (node (lf 4228128799) (lf 6778560517) (lf 129757943038128) (lf 4228128799)) (node (lf 30239321546787) (lf 531476438982475846) (lf 4686022498755334094910) (lf 30239321546787)) (node (lf 16040452263) (lf 6510338139) (lf 123155772080156) (lf 16040452263))) (node (node (lf 14295474329) (lf 35738356211743) (lf 16040960235) (lf 14295474329)) (node (lf 18144022470681) (lf 181426532859980) (lf 2056371) (lf 18144022470681)) (node (lf 1035927981531652258) (lf 15034163412) (lf 3178765) (lf 1035927981531652258)) (node (lf 12953460911) (lf 123710025212121) (lf 12953460911) (lf 12953460911)))) (node (node (node (lf 2751537157) (lf 531458844581576726) (lf 15504023779) (lf 2751537157)) (node (lf 48380189523976) (lf 140200686117047) (lf 15906676941) (lf 48380189523976)) (node (lf 123708011454623) (lf 8707854109071898083468) (lf 8255135803) (lf 123708011454623)) (node (lf 58827831877675) (lf 51133398294557) (lf 3309873) (lf 58827831877675))) (node (node (lf 112710479126669) (lf 105565532782744) (lf 61029808365607) (lf 112710479126669)) (node (lf 120407194820755) (lf 12953575609) (lf 16040911023) (lf 120407194820755)) (node (lf 1859747) (lf 14295916691) (lf 16980599021) (lf 1859747)) (node (lf 3288719399) (lf 139103053766813) (lf 3228003) (lf 3288719399))) (node (node (lf 11879587985) (lf 16980123805) (lf 7047258153) (lf 11879587985)) (node (lf 6375596059) (lf 14228750533) (lf 1007715) (lf 6375596059)) (node (lf 56628540153895) (lf 1777753) (lf 140204511707358) (lf 56628540153895)) (node (lf 26941189365801) (lf 8523604059) (lf 1490998) (lf 26941189365801))) (node (node (lf 1237015) (lf 34638576148527) (lf 1941613) (lf 1237015)) (node (lf 18143888220177) (lf 15705260236) (lf 16980549861) (lf 18143888220177)) (node (lf 57177826205734) (lf 6376104027) (lf 3211535) (lf 57177826205734)) (node (lf 106114751733905) (lf 123710025113761) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 2751668233) (lf 105015642742935) (lf 15504007331) (lf 2751668233)) (node (lf 10268893321) (lf 140200551866543) (lf 15906480301) (lf 10268893321)) (node (lf 106113677861009) (lf 1513262256791060496) (lf 16980598971) (lf 106113677861009)) (node (lf 129204227498147) (lf 68725987057741) (lf 3162443) (lf 129204227498147))) (node (node (lf 1433745) (lf 549471593488007194) (lf 4353900032388126785574) (lf 1433745)) (node (lf 51129505521677) (lf 12953526433) (lf 140203773452463) (lf 51129505521677)) (node (lf 11611218083) (lf 48384216547396) (lf 1139548161054703836) (lf 11611218083)) (node (lf 4228243495) (lf 139103322218701) (lf 3285391) (lf 4228243495))) (node (node (lf 1204243) (lf 138550948757660) (lf 15638241449) (lf 1204243)) (node (lf 12819112095) (lf 7047012361) (lf 679987) (lf 12819112095)) (node (lf 100616656707747) (lf 794713) (lf 3187075) (lf 100616656707747)) (node (lf 26941055115281) (lf 123710025195679) (lf 1736788) (lf 26941055115281))) (node (node (lf 2080579607) (lf 69823216705567) (lf 68726792429645) (lf 2080579607)) (node (lf 53328528777233) (lf 6241755205) (lf 1040503) (lf 53328528777233)) (node (lf 11879653543) (lf 14967087323) (lf 3326223) (lf 11879653543)) (node (lf 450611) (lf 1013431976714764448) (lf 450611) (lf 450611))))) (node (node (node (node (lf 1335443) (lf 3959840803) (lf 6913040483) (lf 1335443)) (node (lf 100615582834835) (lf 96114251522628260181950494) (lf 13429788191944845393964) (lf 100615582834835)) (node (lf 53330676293649) (lf 14027432133) (lf 2056315) (lf 53330676293649)) (node (lf 128104984289417) (lf 16846119067) (lf 3277083) (lf 128104984289417))) (node (node (lf 24740957921293) (lf 855785096552431766) (lf 486445941139456068) (lf 24740957921293)) (node (lf 14564139161) (lf 1581121) (lf 69826438324327) (lf 14564139161)) (node (lf 2886000675) (lf 1728595) (lf 16846119099) (lf 2886000675)) (node (lf 59926672416781) (lf 68725718491165) (lf 3342667) (lf 59926672416781))) (node (node (lf 3288473613) (lf 12953542813) (lf 127558852821158) (lf 3288473613)) (node (lf 1810589) (lf 5167947781) (lf 130857723297968) (lf 1810589)) (node (lf 15302230178) (lf 14832836821) (lf 572024230804963390) (lf 15302230178)) (node (lf 16040468655) (lf 139103053652125) (lf 3219847) (lf 16040468655))) (node (node (lf 10537345171) (lf 35738356244511) (lf 7315742763) (lf 10537345171)) (node (lf 14966841503) (lf 468422744456331272) (lf 2007219) (lf 14966841503)) (node (lf 127005875364007) (lf 5973385241) (lf 3285391) (lf 127005875364007)) (node (lf 11879702701) (lf 53332690051105) (lf 2064508) (lf 11879702701)))) (node (node (node (lf 37384200716293) (lf 1499191) (lf 6913024035) (lf 37384200716293)) (node (lf 100066162565266) (lf 140200686117051) (lf 139104127639781) (lf 100066162565266)) (node (lf 123705863954589) (lf 15906480325) (lf 8389615675) (lf 123705863954589)) (node (lf 58827026571307) (lf 68725987057755) (lf 3195179) (lf 58827026571307))) (node (node (lf 9887797112474236461060) (lf 101717107875993) (lf 59380608049220) (lf 9887797112474236461060)) (node (lf 32437539397651) (lf 4362584096) (lf 16040943847) (lf 32437539397651)) (node (lf 1368227) (lf 745555) (lf 8389607516) (lf 1368227)) (node (lf 59376849494028) (lf 139103322218715) (lf 3211615) (lf 59376849494028))) (node (node (lf 5436088337) (lf 16980074653) (lf 7047274597) (lf 5436088337)) (node (lf 6375612447) (lf 55531042086981) (lf 1007735) (lf 6375612447)) (node (lf 56627600613411) (lf 531476438982475798) (lf 140204578824415) (lf 56627600613411)) (node (lf 16040583343) (lf 69825498701915) (lf 1277980) (lf 16040583343))) (node (node (lf 10470228114) (lf 69823350956087) (lf 16846266603) (lf 10470228114)) (node (lf 35736342749209) (lf 1794253) (lf 1859795) (lf 35736342749209)) (node (lf 1384489) (lf 14564360344) (lf 3195149) (lf 1384489)) (node (lf 11879686313) (lf 123710025212113) (lf 11879686313) (lf 11879686313)))) (node (node (node (lf 22541666230281) (lf 531454995955236886) (lf 15772459235) (lf 22541666230281)) (node (lf 396334361072549896) (lf 140200686117039) (lf 15906676909) (lf 396334361072549896)) (node (lf 123705863938201) (lf 1712209) (lf 17114833147) (lf 123705863938201)) (node (lf 10994736874783114616866) (lf 68725718605853) (lf 3277119) (lf 10994736874783114616866))) (node (node (lf 112161730035853) (lf 1531963) (lf 61029808136231) (lf 112161730035853)) (node (lf 837756402579759250) (lf 12953575601) (lf 17114718383) (lf 837756402579759250)) (node (lf 11476983971) (lf 1744981) (lf 16980599005) (lf 11476983971)) (node (lf 7449485359) (lf 123709890928845) (lf 3309923) (lf 7449485359))) (node (node (lf 14027071633) (lf 16979959965) (lf 15638257893) (lf 14027071633)) (node (lf 4228112407) (lf 15302492357) (lf 1007699) (lf 4228112407)) (node (lf 56628540137507) (lf 6510288981) (lf 140204511707326) (lf 56628540137507)) (node (lf 35737416622125) (lf 8523603999) (lf 123157785346106) (lf 35737416622125))) (node (node (lf 30238247673875) (lf 34638576148511) (lf 68726792478821) (lf 30238247673875)) (node (lf 35736342732825) (lf 1679437) (lf 16980549845) (lf 35736342732825)) (node (lf 57177356419080) (lf 6241869907) (lf 3244303) (lf 57177356419080)) (node (lf 12953460905) (lf 123709890961617) (lf 12953460905) (lf 12953460905)))) (node (node (node (lf 92919001391241) (lf 7010591510958326464662) (lf 15772442787) (lf 92919001391241)) (node (lf 12416393367) (lf 140200551866527) (lf 139104127590605) (lf 12416393367)) (node (lf 123705863905425) (lf 15101206733) (lf 17114816747) (lf 123705863905425)) (node (lf 837765199746654370) (lf 53332555702301) (lf 3195211) (lf 837765199746654370))) (node (node (lf 1433759) (lf 12819325099) (lf 4353927054535982366758) (lf 1433759)) (node (lf 50579682598938) (lf 869299194036617376) (lf 1144045712696983726) (lf 50579682598938)) (node (lf 15369314467) (lf 50583239802948) (lf 2089087) (lf 15369314467)) (node (lf 7449468967) (lf 123709890863261) (lf 3309935) (lf 7449468967))) (node (node (lf 1812127763) (lf 138551351410844) (lf 128108541542568) (lf 1812127763)) (node (lf 14966595743) (lf 5436383241) (lf 549504032302579762) (lf 14966595743)) (node (lf 127004935774371) (lf 6510288921) (lf 3195139) (lf 127004935774371)) (node (lf 35737416605713) (lf 140202833862815) (lf 138552693194836) (lf 35737416605713))) (node (node (lf 3691192343) (lf 69823216672815) (lf 68726792429613) (lf 3691192343)) (node (lf 53330676293661) (lf 7315497029) (lf 8523800631) (lf 53330676293661)) (node (lf 11342766217) (lf 14832853147) (lf 3211543) (lf 11342766217)) (node (lf 483379) (lf 1013431976714698912) (lf 483379) (lf 483379))))) (node (node (node (node (lf 1327250) (lf 12550856883) (lf 7181475939) (lf 1327250)) (node (lf 100615985504407) (lf 106115691405495) (lf 15906726117) (lf 100615985504407)) (node (lf 87046200935750735069642768) (lf 14832771277) (lf 8523849851) (lf 87046200935750735069642768)) (node (lf 8560118009301034123400) (lf 9224371956933029675162) (lf 3326235) (lf 8560118009301034123400))) (node (node (lf 24740957888517) (lf 855784546461073558) (lf 59380608049250) (lf 24740957888517)) (node (lf 7969822190145161576584) (lf 35738356162593) (lf 69826438291503) (lf 7969822190145161576584)) (node (lf 6644097059) (lf 696403) (lf 2072701) (lf 6644097059)) (node (lf 26391299309580) (lf 105180088500219139439820828) (lf 3178833) (lf 26391299309580))) (node (node (lf 2214731785) (lf 16980123835) (lf 130857454854310) (lf 2214731785)) (node (lf 2214846491) (lf 6778691653) (lf 130857723101360) (lf 2214846491)) (node (lf 15302230184) (lf 14564368581) (lf 572024230268092478) (lf 15302230184)) (node (lf 11745452199) (lf 9298154428528259072156) (lf 1245208) (lf 11745452199))) (node (node (lf 14295441555) (lf 69823350956091) (lf 7449960491) (lf 14295441555)) (node (lf 8191210140627843104918) (lf 468422745127436296) (lf 2056419) (lf 8191210140627843104918)) (node (lf 819750800968704162) (lf 6510288921) (lf 3293443) (lf 819750800968704162)) (node (lf 106114751783081) (lf 436900847076180000) (lf 2080894) (lf 106114751783081)))) (node (node (node (lf 1140924421) (lf 34638307581975) (lf 7181459491) (lf 1140924421)) (node (lf 1253401) (lf 106115691372719) (lf 139104127639725) (lf 1253401)) (node (lf 106113677910169) (lf 15906611405) (lf 8523833403) (lf 106113677910169)) (node (lf 32438613270563) (lf 53332555816989) (lf 3309867) (lf 32438613270563))) (node (node (lf 9887797121270329483268) (lf 106115288604825) (lf 9003074085041039229124) (lf 9887797121270329483268)) (node (lf 50031738724379) (lf 35738289045536) (lf 17114718443) (lf 50031738724379)) (node (lf 1400995) (lf 679955) (lf 68727664902236) (lf 1400995)) (node (lf 1417357) (lf 123709890977949) (lf 3277151) (lf 1417357))) (node (node (lf 2951695242168969035784) (lf 12953428125) (lf 57731273498665) (lf 2951695242168969035784)) (node (lf 2080595991) (lf 55531042021381) (lf 974947) (lf 2080595991)) (node (lf 30239724216359) (lf 531473140044840982) (lf 140204578824383) (lf 30239724216359)) (node (lf 8781505959783715651750) (lf 8523620447) (lf 1376296) (lf 8781505959783715651750))) (node (node (lf 14228357266) (lf 69823350956079) (lf 16040943787) (lf 14228357266)) (node (lf 53328528793625) (lf 1925325) (lf 1859763) (lf 53328528793625)) (node (lf 26940786663433) (lf 15034163352) (lf 3326221) (lf 26940786663433)) (node (lf 12953460909) (lf 123710025179345) (lf 12953460909) (lf 12953460909)))) (node (node (node (lf 1677860873) (lf 101717107859607) (lf 15369789603) (lf 1677860873)) (node (lf 48380659310600) (lf 140200686117023) (lf 16980484301) (lf 48380659310600)) (node (lf 106113677893777) (lf 53331750395921) (lf 16980599019) (lf 106113677893777)) (node (lf 10994736881380318601250) (lf 68725987057749) (lf 3309887) (lf 10994736881380318601250))) (node (node (lf 148437157003280) (lf 549473243359494186) (lf 4353927054535982596166) (lf 148437157003280)) (node (lf 1286173) (lf 12953575585) (lf 140203773485287) (lf 1286173)) (node (lf 12013854883) (lf 414379549934633028) (lf 16980549869) (lf 12013854883)) (node (lf 3154468903) (lf 139103322218709) (lf 3309933) (lf 3154468903))) (node (node (lf 14027202705) (lf 105565599924380) (lf 128108608659625) (lf 14027202705)) (node (lf 6375596055) (lf 843847) (lf 811091) (lf 6375596055)) (node (lf 56628540203047) (lf 729173) (lf 140204511576254) (lf 56628540203047)) (node (lf 35737416622121) (lf 12913288357932669026334) (lf 1523770) (lf 35737416622121))) (node (node (lf 1677910035) (lf 69823216705591) (lf 59930565189677) (lf 1677910035)) (node (lf 53328528777241) (lf 5436448837) (lf 16443547861) (lf 53328528777241)) (node (lf 468400752277372936) (lf 6241869851) (lf 3260687) (lf 468400752277372936)) (node (lf 11879653521) (lf 123709622460577) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 11275468937) (lf 855785096552530086) (lf 1053968771944571042) (lf 11275468937)) (node (lf 14563877015) (lf 140200551833775) (lf 139104127590573) (lf 14563877015)) (node (lf 123708011454617) (lf 14027432081) (lf 17114816731) (lf 123708011454617)) (node (lf 1053937981860438178) (lf 68725987057693) (lf 3244363) (lf 1053937981860438178))) (node (node (lf 11678236816) (lf 12819325083) (lf 4353927053985891008550) (lf 11678236816)) (node (lf 50579481247756) (lf 1613893) (lf 16040960209) (lf 50579481247756)) (node (lf 15369347235) (lf 50583441154116) (lf 69826438225983) (lf 15369347235)) (node (lf 7449600047) (lf 139103322218653) (lf 3342703) (lf 7449600047))) (node (node (lf 1237139) (lf 1564735) (lf 1925227) (lf 1237139)) (node (lf 12819095707) (lf 5973254153) (lf 2056437) (lf 12819095707)) (node (lf 100617059377319) (lf 729113) (lf 3227907) (lf 100617059377319)) (node (lf 35737416572945) (lf 123160269373598) (lf 1835104) (lf 35737416572945))) (node (node (lf 3691175955) (lf 69823216672799) (lf 59930162339885) (lf 3691175955)) (node (lf 35736342700049) (lf 7315628109) (lf 974951) (lf 35736342700049)) (node (lf 101716705222823) (lf 14967070931) (lf 3227927) (lf 101716705222823)) (node (lf 417827) (lf 1013431976446263456) (lf 417827) (lf 417827))))))
set_option maxRecDepth 524288 in
private def p2486715 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x139427982270bc2052436e45dd8b8e176c2ee81d10d06176413381d90d261bba341c50f0d06177c37885e109e6124429d85170a320bcc18e83fd098e132c1e484a308aa150427c85e28bbb1c542ee85d88e2b171c2ed86830bbe1bc42f084f3092214ec28b851905e60c741b684008d07094c34185cc8def0d8c12986f70b991c4e203842687170ca41c5833886270afc18946f186ca1bc2388c45302f11c3e13782710acd1c3607a870b84ce0ab2384c50f04ce1722383c07301251c1610f822301c21c0e02f808a8e03143c2e441cb8882072c37cc12d02cd193620286748bbb099c15545c989f619320b7c16f0bba17241ac86e087cb01f4193836307c91bd6202843a8b4705240ba43e58b460f9419c46f188a61a2a370c07d0dc105be0b785d6846307ec34e416f8de2083410185d90bb6171c37a825f04ea09cc12885d104a608c42e682bd06b20c9c03e86f902de0cec19c8091072603cc2bd81d1034e119417e85a48deb1bd42e346ff89e6178237ec2510ba10f461e683d10c291bee00a8101012d05be281835900fa1be410a809302de06b2095c18f081a04aa37cc359064e01f419c80bb01211bde07b839907cd1bd6101869c8de70cac19c46f18bca171c2eb82610d261b94377c5cd0ddb09542e846eb88ce1ba601b85bd09511b9e001858f03291b960ec82aa8dc7062c2ae46e18036024a36cc473084d013e0128319009d1aa627e82108b8b0e7c07e80bc8b870c8420045c18642132a2ddc4b7083211c2292c525070d16d627b841509e109061038299048116ce0ff82010abd16c60fd82128b5307ec10845a38a061b622ccc5190d51161e2cc85868adf16642b742eb8b620baa01bc5b1006d000e2d880028ac716ec2b145758b8215d22c5c5c10b1515fe2e0857e8ad317142b445798b8a16a22b6c5c50ad915c62e18570882316d420845758b661042175c5a305d500de2bc80368ae315c401b45678aea00da001c5670005158e2b180028c7b08b431e46df889e17da36cc3590db11aa619886a88c9f080c32746dd880a10e236dc29305791b66193807d069915de2bb80368b730e8c31541e583e2079401f459d85d612a42ce85c50b711b5e25a84c68dab12bc2aa46d38642131a09bc13709e11ad61ea83d30c29162601b85710b8616222cac4b70aa90a061408595006d15de2dd85768cb712c432d86b48da3126c26343c7816e0f1a367c4af0916131a2cdc59b0a5918f6110821f010e18f2366c6c5062200d2365c291051e00fa364c25f0c091af622a86bc8c4307cc31046c7853e0a8401f46c5803a0162361c4730a5d1b06193834e8d7f141c29646bd88261ad235dc1f505790f2e19683cb06951ae628385448d6f01f404946b589621102359c41b09e11ac624b853a8c4708a431146af858e1942356c39f0a5916962d282ea8d4b0c9c35246ab86c6025a354c3b1070d1a4619383570d211a9e205840d0be91a961cb833880eb01e403a855c8d47052411146a185ae10ea33dc3670cf5037606e83e08ae715cc01b469f8406098434ec07d0a06084a182c30509951a6e16b8405086d1a661a482bf0851029627484df014a0d2234bc161043d1a5626784288b3f167c175469381ea0ab2348c2c706750f961f280908d1f0d8c08180908d1b0764158468b858e1a2621484d706751a1e28a85e68d0b0e641b0833e8d070d8c33d433f858e0cfa340c1030ced19fe1b0867d864e0ce233dc0f70ced19e61b286778036025a33ac2c7085119ce0fa84ca8b4316ac2b2c2eb0aca1682338c14f04e608422fdc4f309ce10542fd853a8cdf14bc26984268cdb109c269852a8cd7113c334c15302e5199e0a9845102e9199608d81f3045e0af2142c037050a16562bb85bb0b29014e06e8053007d198e16883488cc312bc24484c28cbf021c01f465d87b2154a0f4c1e9007d196e27385548c4b12c431246338a2a18ca32cc1f903d600fa32bc5290b37135419c455b8ab6166c17546558a0e14aa05ac0df01691526193834c8a8f152426685468ca7143c11b4651872e18a2327c4fd04ee084a2c1c4a50a8115a62ce82ea85370a6c14e803e8517160c17585690b490a26144828a8c9b0f3c2a2464b849a1792324c2990441191e0d381ad08ca065a322c5170a320bca321c295052e00fa320c12d030d18fe14382208c7b057c01f463b80d6173231cc413085d18de0f6849909950c36186830b0a7518d628a853a8c6712c42aa463184c20aa2120c521048118be283862d88fa14aa315c50d0a5918a619e84d50a59189e0ad820904451896149855485170a2c01f462382be0a3c112421d82b6082410e462183ce00fa30fc187025a051230ec39f0181186e193833a8b1b17142c6461983ea131230bc5150aa510ce21985428c2b00dc17585730b8a1672309c39901fa0f9a308c0f50561183e1d1852c8c1b07ec302457b806e15a42bd460b873e0f9a304c0a901cd181628086048c0f0afc19d460582a60842301c1030559180619083fc8ac3030405e8027015a02ac2aec003006e15742e285728abf000c2b0855e8bff0ec41e082f28bfb0a4c14c82568bf70eb41dd82f28bf300e401d82a28bef101421345f580060bac2af85c10b3d17ce1db853a8be3143429545ef806e07842b885c30b2117b608c810d007d17ae22c8161030d17a61c783cb07cd) (q (ReplayFast.packedGroup 6 0x179435e86fb0bc11dfe27d85e70cba140c2e9829309fe178c1ae825104a6173407b809100e61dfc0a14649840e192232ec5cf104e20742f0881b099e208c00d8453096205e40ba842703a2052423984c7063a11243dd84e70cba0bca413c81b104b1af4411c4ff0bc5208626785f308e6114c213481f8a42081c278481d8b9e176434085de903713ec2f34819896a00fa40bc0d501290b8617084268d5b1334356480d901a174240ac349061a0b521f3c10307cd1cfe0288057030d1bee229801b099e1bec049809702f205d42c380c90e7d204e3ea80068d47093c2e6458b8d46024a1f3c70b0bad0be61f382f907d105662c58158902309142eb480f848e175a406c24b0bad202e07b809690130b5c1a54807810a088a0bbc15102ed2016082857a900707440bc480183ba1852354c1fb04da1aa23ffc56903aa07742b947f984061fe204ec1630efe027410f47fd89b2133c10847fb8a0e17223fcc2770d511fde1cb862a8613132418484c48feb15140df85408fe700dc2de47f188fa14ba36ac51d0da91fbe22584c48fdb11f43f5c50d0a5d1fa618c86148fcf11ec3f2c39b0a6116261158220820f1624083476383f614043b1467f873219fa3f1c6870fc313d41d8853a8f8f140c10a451389f61f1a189c51306251a961aa86a4809f03ec02747498a161d22095c20502551e9e24887a68b7714742dd4135826a05a23efc3a306711f7602f80a68ec301f41ae87608b2709842c947db8032004c2ae408d8072007404680a68fb30b2c21447d7880a113421347d580d217323e9c16108ad1f460ad80068f9f088c3e6c2090416001a3e5c6fd0bc91d7e09d800688af115c3af415d8836057422140b183aa02c237ac44d0de90c6618c83e88d43113435047c985860b2c2fa47c7879e172426a834a81c3088c070821e8f8b148414c85548f8714043b744a789f209bc25385428f83128c22347bf88fa17c22c2c1fd09b9144614a84b50aa9022610586cb007e022411040b18aee161430a80b10a2208e23dec3d90a3e155a3ddc419095a11223dcc20902c6088a00fc01f014d1ede1d1867c8f6b141c35647b385ae13ec1e7843709a615023d8c1fd0a1a08e23d7c49709120bca3d6c50908ea14aa1e6c38f079a0f9a397c4070e5d079e11781f303ce1b2c01f87ab810e08923c9c3950f251ea61168087014d162e2c585668be713d42f947a788aa1e96209811789e610ba085c11702151e8e25684190885042e085803e8f3f12c42a980e50aa916460f684c483c309a4135857b0ae216443cf838d073616940f087a18a1211e4295479f8ae2164429685310a12142c30a848103c11e761cb83630b351db61ac86b689fb09b427e876c8b5b16b41eb479b871a0e6c2b44799829e052c2ae44db842a136c1a7479785ae1b023cac38d0f27142c296479185560ac43558269020a18523bdc1df0ef51e3e00d835f012d1e3607a80968f170b1c30d47898b66137221fc149087d1e1e1cb86be8f0b09bc13886148f0710ec26b834a8c1703dc3054781829210f23bfc20902c6089a340c3670d011df6169842e8ef7041415847798696135c21b41c58996130c0e284bc8eef11cc36f477587120f9a0e5c1cb088919d6202844d0ce91dce193834a8ee301f4048476f85ae10da350c4050d411db603e85b08ed7135c214476983f609b43024767827e095a3b2c0fd05611d8e0a982148ec303dc048475f882611123aec6870e391aae13580f105590cee08186aa833f071c0cf400b812e002c19d475989fa1d620cfc135033d07a60fb81e88eb703d4048475983f609b4109463f840e18fa3abc0bd01820344017856d0ae5197e11586cb043e08840b2865e8e2711dc3894755865a0cbc2fa475380f601dc2ae46d183e20c7c36845238a460a6436a475182a605da3a7c50704da13f42a2474d89f60f3c2a0474b8036199a2c3c47d084d119611c805d046e08e423280b10b0e16923a4c3910a59186e1ac861a8cfb0d6433e470184ee1c023a3c20304ee18123a2c27504e6159a3a1c3a30d7d1d06195833a8e77099439d82ac8e7f06cc0f1473d837a06d40b9473b818e08e239cc0c901251cde0da859c8e6b101c212473388161372338c2030ce11c7e10180790e3d1cc6257851d0aa51cbe2cf84090abd1cb60eb826f055516362c685728d130b3c344472583be18522c9c2030c09078e01b859303c5120e24185b785d616da2d0c1df0e490e9e2d083a68e570a4c1104729819e08e2393c409084d1c9607f82b08e47005c04b472189aa144428982fb0b491c7e13a82128e3b13cc248853a8e37076c0bc46a382ea01cc3514719802a03cc04b471784be155238ac01501fe025a37bc0fd05590e4e13386e486f3098c15742fb86720bec19d4313865202bc1c9831306f11a0e0768265055917760eb826305550c4e1948373067105be06580cd0a8904262c481088067173c2f2816f0bb6171c2eb85d30bba179c34386830bb208cc01981d90ba2126412a853b0b9a139407a869304be155c2aa8221096a01cc071868f012200fc2ef83530b8500ce15882ab020603d412f85df0b9a155c2aa83d907ba12bc25a82f3007e0d641938497063a00cc189833a8d070a4c2ab85550792128c25884af096a1bdc2f185df07b20f741798659007e0d6427f84970b82152429d844b00e6) (ReplayFast.packedGroup 6 0xa942e380650e86141c42e842107c60d54205840d0d7e0e441d082eb067a129c06686550b1e1ad41338483032e07741588043034d0d562e38861099a14f4152806507c6176c19383550ba608b41a987430a0e080419e84a70199080612f82d70d820cf4039853f087e08920ffc2d7064e141c26682c909ba1b0419e81ff04020f542b1c5630b01218628385db0b9e1ffc42f840b0d7e0e8419e84a710961ad242fc5db099a1d0c29e82a50b8e01941f185cf0b1a175c3ff85cd10be1b9421a485f899a0b5c19e853f086d038607085e290bb178442bc6910bb5215633a85e090a7143c41846998efe0d22277c1d903be13ba219c01308650c9641883250d31213e24b848906620bca423c507099a19543c98846855f141c26686df0f5a1ae4253847b055e1ad20a7c50704da13343d6814f0b612106251874c875f0ebc179482182c2089a20fc8210b9d04e609c841e819b0ab4155804b01991bae0ea86ea8b6f14042db43198a060c622cec4ff0b3920c62668584902b13d440a40e1845a03822dbc44f0b6d20162818804867b13fc19e46a189fe1a822d8c4cd0b6116a626685a8905303e4158479984921732374c5070f4215a425382ad0d5303b43cc414f8d52053c13682ab0a8a150c0ef80d70dd120960fd84dc901b1ff421d40cd819a041a2eec72d055a03342ee46ad8992132c24484bc81c305843e6822301c2026c356480189e6116c24885fb085d1ffe22885ce867b0c9c1ab880885bf0b7c19e479981fe15ca3b9c1d90e211cee0dd84388dd71e84400430b8e3a0c2c3d346dd8d561ffc3c8454788fa14c2219c0190f31019603285e686ab141c0fd826d09ba10cc354416f84da0ab40b7885480cb177c2ec806506aa01ac39d4435849217421aac5db0bb201943758355079e09b436e86a90ee6151c21a878388b2178a36ec3cf04da1b7435487730a8e10d42f1459d86b6114416b8782862f12a42ce85bf062e15ea3e0c3b10efd1b762d487c10a8d16de0a986dc890b16dc24246eb8bbe1bac2ec480582a61a82157c1df01f20aba3e7c0f110091e6e13686f68dd71bac032873b84da2172032c0650ba51bae03585df0b9e17643e785da89bf11442f143198422084c03f8798843b1e6c2b940658bce177c42785d900ca08741ad816109be01cc11683cf069a135418c421d8e76019437585e306b6214c039821c8dd70d6c1e788568c97105423840658bbe01942ec409d81aa0d32032c5cf00ca01ac42040658bb621342e7864b0bc620342e680650f9a001c04e825f0dca174412485d70a1e07f438580f1020a150c11b872d0dd5192e2ef864b0bb117a617c85e90c29192e325885f0c9601ac41285ce8b0f101422785868c97192c2eb85db04ce143c2e781fd07261c2c41480f1020a01942a184a7006e001c32984a50b1e048c0ca464b8bb60d541e788310c96173242fc5d704ce01ac42ec6f70b9920962e680fd104a216e3da85e48f0f146c27a84f08c971e1c32548598d7e179242bc8310b9920a641485ce90ab0ab4155804b03aa041a429c2d70a270f3c1a8421d845a144c12f821d10a3019c003428b894a0a2a289c2d70a25213e42685db106a1792426c7870bc91cee12681c78e12175a09ac1c70269177615582ad03be041a2c0c5810105172602381068b1b143c0fe870b0bba1cec083826700960aaa277c58d03290c661e781610b92150412f84a3043e13bc22440fb81f60c62425c1df003205e23b9c3cf0ee50c2e185884985a61e9a423c47508f6150c396859c8feb1fd42ce8540908b06840a148438f3e050a420c5cd0f6a20342f2483f81fa1a32418c6130bb520be23e866c8f9f1f3c414c5cd01fa1c2c2eb87430bca209612588218d1a17423e7c78710621792232c72908c91e7e20d883e83cf05840f345958a3a1652369c7cd000e058c10f410f8236043c01f44cd899a20a22c8c4590b211a562e8849b09160bca312c493090e0bca1d9c3b30b9916f609e8006899f18ec2ed4003800616f2266c81b099a18942e38823045a1a5404384cf003a1ab60f485ea8d2b208c0b084df845a1f3a267c161107a00fc27784bb0891015e02b84c4899b173c40d8823104a178441085e5099a177c41785cf0c4a171c267836908a61a542c38427057e174423986ad09be13a428e851f06920ed417946ad89621e7c2aa81e50da61b1a266c6250b8e133435648218b9e20942f085151082177c410882e908314542e788250bc2208c31285c707c612c4319879f0aa60f7c417853d0fc6126403585fc8d5b1ab429685cd072e01ac2ed483f82c6111241ec6c70c7920ee0328006905f176c267882e9073145c28c877e906f0e5c41985da906b1afc419c39f0c75203607e82b10e16076440647c182921f02418c24d04aa175c1c985d0905f0b1c22984288c4b1894411482d8f7a0bca312c625105120ae02f80068c4b206c312816108b212c422343c5896e106422443b387660f14179406980d2001a413c4ef02c2111237dc1410ba11b6611487cd043d197614c8207044d18962e7865d1036189414988288c4b1bec40d865d104e178428185d309fe178c3de84cf096218942ac851d07ba0bcc32c831d0612131c22586d89053140c2e9481d8f9a089a3ddc3890fd51dfe16882f2882f105c27846fb8bbe13ec2f3865d054a13fc1ae85e30efe))) (q (ReplayFast.packedGroup 6 0x101422687d710621f6423f87548583178416085db00ca146c025835f049a173407a878d012201f42e982070be611cc3d783310f0e100c170842a85831e2c02541c580ca012c2e7801b0bc20d7c388878d03b21bba0a7c4e90a2e146434c406b879e025c008809105f20f341f480770e5e0b8c16e842880cb01942e984fd00950196032806b0fa6178c16b804b06be14f440d81c502da179428382c1029e0ab415580ed01fe129c2f7414f8ff61a4c0a742c180960d7c2f2859b07220e8437486fa85171bac1584201871a049a0e2c06500d61f4c2f1804b06be14f440d826f04e21794160828b0df60b5c1af8201029f1afc0e2814e84030d7c3c6801704010b06025835f0bca0c9c37d859b07420e4413782710a0e0b0404b80ff0f421852160c26f04e2004400b870f0c2a16cc39941b58726173a035c5e500d6175c133804b0b9e141c29e881b03fa168439686530d72150c315865508ce0bfc35a414f8caa1afc3d082ff074d049e24084790b4901ae2e7804b00360d7c3c685cd086a012c2e7801b034207640bc844b1086137a032c04b00ca177c1f385e50bc201942ef85070c5a17443da879880cb17842f2804b024e175c032816d04ce141c266862f0e161a0c15580ff0bde06d42a14065824e175c1f185e50b9e1784229804b04ce141c0fe86f100ca1c3403586830e5a0aac336883108ea10242778236824f012c09384fd0ba5049e2f0814f0096179409386930b9a18bc21a412780960d7c103825f0c5e174409385e3104201cc3ad8798824f012c31785d102da0f8c3cc878b06be03d40938096829f17842f285cf0582053c2e942c18096173c16086e50ba21a4c3cc42c1840e012c2e7801b0bc2114c04782a504be08cc2d1821e855f15c42d3831a8517141c08183cf0a5a0e341cd87e9094a1d32136c2a504b9080613782710caa1e843c984810c2906f624d84ca824f1134202862f04de09c42838011002e17bc3878611037a049a0ffc01b06be1e320e5c0b700d907161b9832d069506f6336847b00d505be0a486a0829f1da40a74127899a1e22035c66d0d7e11d41ba83a680cb114c161847b0859012e0de85c7024e019c2de81bd0096049c2e3853d054a1334032836900ce05bc035851b000e04ec12b41bd8b8e049c1528067037a001c0e2806b0ecd07162e38127099a14f4152806500960edc0de851b0e3906f62e78127099a14f415285c700ca012c1db84f50a4e0da42f08453038a06f42eb850f03fa0c94203816f00d6095c27485170a3208e42e681a106920bcc05782bf05ea121421641bd8096049c266853d054a171c03283690379071609384cd0a7a0a942e3806506d2099c2eb81bd8a3605be1db8815109e17ca07cc6d30bc5012e09385c70c76049c025816f0396171a025c1c50bca141c26685e10096174c35f8395074a16a43ac86b90a860ab43d681bd01ae03e430a404b8bc207140b785e50b8e038428384cd0d7e0e943d686b9094e0aac156804b0d6907162e381270c7605bc2e38127038a072e09e8850838b097c0b782670bae171c13685d3040e17942f086bf072a0e943d68785008218f20b7c5e50b8e049c2e7816f038a18ec28384cd0caa14b43c9854305fe11843728482838b05bc2e785e5024e171c31d82af108d05be2e381270c7617942e7865510b20e941ca85c7024e0714033842104da174c137827103ba178c0e5840b02dd077622a879f000d072e2f285cf0caa21641d28395038a10841378271099a178c26f82d7086e12940b7c48303b205ba0e2c5cf0bca171c09385e10d7e18ec1378271072a0e943d6872502df1e4c4148614824f049c2f2885d099a14f415285c700ca12440b7845b10020b4c177831d099607140bd845682df171c266853d054a019409385e510ba12442fd85cf02de07742e9860d0bc611540e541dd82de171c266853d054a01942ed81270bca217424884f308420f8c10681dd09b2134c0ff83890a76145c28c851b05e6175c17a8239046e0d5c1bb84690252167c2b2857f0aea16ac19e82d707520f5436080ad010507fe2ed84d706ae1bcc19b82bf05820b243d385e3067a0f4c35341dd8bb6049c2f2885d092213cc0ee83890a76146c2eb832710a507762ed8197864e0d5c19c416f8bb6049c2f2885d04ce175c125851b0ba20c2c38e81d90bc6137c1c4817902e6004c00c814d0e1e157c19582df0de5049e283885d0842176c266853d054a171c03283e302de07742e981970c1e1afc2e683910742045432a84630906049c2e7822d01c2129c1ab82d7067a1b04066807304be029c0be8224824f195423182eb0b1e1634372872d03b21a3413887850b92010c0b881270c8d077628384cd04da183c2d485450a8606f40664197832e141c2ed84cd0b8e174c11680e106ae0b5c0ff87410e921afc1d08201067a1b042a183d50516020a0cbc4cd0bb614f415285c700ca0f8c2e78743032e174c13685dd0e9d065e42f85db10ba178c22a85c70e8607720b7c50710ba176c266853d054a171c03283e30e86065c1aa80e10ba605040b785d086ab065c266850710ba10842ed85cf06aa1afc1c883a10e5a195423182eb09061fd420881d90d1a1ad4093804702e10d562ed84cd064e141c1aa88250ba50d562ed87430b8e21740cb85e308aa07762e6879f1075065e2ed84cd0a7a) (q (ReplayFast.packedGroup 6 0x178a17dc4410bc50be625885e285c310642f1426f8826178a136c431097909962f585e284c711542f14255890e130a124c1f508b6132a120c39105c107161ab81c4847b0cc440a4227839a12f210ec35f0d6d081e03e864e840b011c173420184ca098c10e862a8143043c050862283e303dc3b8407980f203ac04841d5801e00320e4c52d040214aa0e3c459104e1a5a0dec50f0472194c05580ad0dc5067e21482c305961d541a5417f8486175a09cc555039211c2094c40b0169040e16b845102a607ec2668605042a10ec333827f04fa01fc20687da80db001403640d384f608e4069854481ff01842e340fb847a07240ce40f58196205a05ac7f3095501ae13481d50555019624984ca80c301ac03282550b9a1a4c03580650016176c03085df04aa173407a851509ea097c2ab83c906ba02d424787750c6902d6035800b0bb60194030851509ea023c2ff80b50c6a0cc424f82fa816b13d42ff80ff05e5018628a824b04aa13d409485f3091e0bcc1ec87bd0b32018405a406581f61a4c03240fb8bca01ac03280f50342040c29080fb0bad040e12f806b0272019407a855702fe0f242eb81030bbe0d743054103840e155c152808f03e20f740cf83210936071c17c406580d6173c09c800b0bb60a9404785cd00ca177c08181bd055901960f680650a3e1474179849b044e0c74263854f04dd01961dc81ed00ca07c408c83210c021b3c2a883d90da20bca032c7bd0aaa155c0f884af07ba01a41798703041201920dec5cd00d609242eb81a101f70d7c1328263056203ec04b417f84ca098c03581a1056217bc020804903e2025c1ae85de8273174c2e7806b00fa05042f085b104be098409c85d7089611642f18521080a06f209cc25f04c2196c2eb85e30a42101422681bc80d705fc03582050016176c15284f50a2a14f42fe82570aae155431984af0bfe18d43ae87af06620e0440f81390481034606885c482ff01ac0bf85cc84b3083c37a417f81ea05fa102c26d00d70bfc035800b0bb6096410283c3011e145427a853b0f5e0cc417dc36f1029081600585db0a2a17cc28a81f10f5e122401d83d90409096600585db07860c7a035c5d10bca01ac2f0847d04b21414295425985fe01ac2f082a504b217942e8847d05320bea035c06b0b9d0bfe18d82fe863f145438e431b8ba6093418d42ff8ba60bfc18dc69f0bad0bfe2e985cf0bca1744290807d05fe01ac2f042ff83f6133423e821304be0bea035c00b00d6176a17dc55509621f5c2f142a388fa1f5a0dec55509461f0a0bfc35f0ee2174a032c17f0379002e02585e700ca002c34882678dfe1792102c5ed04ce0ebc30041f18d8e08120cfc523053220b2058c4890b75002e00580f505fd002e00582a30162180c2e540b185460c6c1268255033e07c40fe800b0ba2177c081833b0d1e0e2c19382a9009201dc03d82fb0161067e0cf85d48547173418d83bf0c6a0cd404787af07b2185c25f836d07f107060c581c081b7036c151431b8bca0196032831f06350c960108058863f0cd4047836d06b2002c2cd82ad071203a41fd84010b860f6418e82f30d8e1474102431b80160c3611885d285ff002c15642e38532087a138c2f30467122c2e84227863a126c13841f186c6177a0cfc6030017002c0c1c04b0bcd04a61dd80ff894218d204ec30d093a1e92005c00b020603fc07a8359099a0c9c04e804b05c61a1c0f8825f0b9a155c1e4824d0bae098c0fe86a90af60ce42bc85490c360bec39083a909ba0ddc11d812905921d4a0bfc221044e060c119400b86b21334193809d0122025c0bf85d704c607f4158800b067201243a9857b05f61c8426e840f025218541bb823a82ff0d64048807305a6174c171825f054a023c324865d0466060c0bf824d0496173402586870aae15541e4819f0c2609042ef8381040a1ebc2e042f98442089c119818302fe132a171c1f10bc90b86194833885bf0534095428b873202f20f8c04b0bce0a2c03241bd863e07c40de428b85be14842eb826304ca141429085d70a5614b41d084cd064e186c2c2846308461d2430a848301fe0a2a04ec0d901390b7e12f83590b360e241d18555096a0cd404785cd040a17b41b685c285bb0bcc17a861485a70d643b842c18e96173a138c3dd0a9a07960f284c684df0c741de855907fa12d42f642678bda0ef430042058aae15541ee8818838f023c381419f88de067a0e2c60f09aa1f7a0c7c205031e194a0dac72f085103ee02485ee80eb0844109815702aa01d2035c13d00d101963ce85de809703ec2eb87090bbe03ec2eb8065009601ac2e882550e1a1732035c0fb00ca0a940d08257077e01ac03281b5038a1c7441c8800838b01ac025835f00ca176c1938607100106d607d81b50bad03ee0e285df0096040c29e881b00d60194125824d0b9a1e6c2e9841f0fa6178c37b835f079e03ec16b810304e209bc1e7834b0bd213542c141c58096019412685cd01ea092c28d806b09e6107c4008491061a17cc169406b838a177c0e381c50bbe012c08185e100ca0d7c126806b0b990716032804b0bc20b042eb878b0bb6143c13381c50a7a206c16e81ed093217cc28b851905e60c7431b84c7089611642f184a30d350b762f085d70f16176c0fe82a50ba2095c34e82370ba6064c0c782dd0bc611643cf806885bb) (ReplayFast.packedGroup 6 0x175a036c22900be1744112824f00da20aa02fc2a30bc2017c12f86cb0526179c3fd817d88b60c8426484cb08d6089a02fc22905461784112805f0b79038604285c701c207d42e740898112001a0b7c0850b8e038607085d882c30e0c1c341418b9e058404285c70f0603842ec8229079a1c12070c04b00c2179a042c5cf01c2173c0a082e3010a17840b787cd0b9e08b404c85d90096179c0a0817d06b60b8c04285e107a61744111821f00e61e5c2ed87d708e611f42f284f50c6a0f0c2fe417d85c602141e980990bb2012c2f3822d04161f3441e822303ee0c84039817d06a60da43cb85da8417052435085e0810b082c04287cd0416057c088845b027a02642ec804b0bce20f400e81f70642132c02c883b092600d2105c22d041616f2042c45b027a175c04c85d90096179c11687cd107a021400e81f704360c44428836a862320ec2e680a700aa079c265839908e612443f585e4810b08b411080850b790b8e3e680990bb2012c2f3822d088a1f4417141418282173a161c3d9075a0ff20f9c2f906510506116814102c2082c3af4141845a04ec0a085e1000e05bc105417d823a05f20e3c5690b5906be05780ab0c2905160d0814482f70c841fb40a185221eaa04dc2c308fe109204cc1c702f601cc043862101320d4c05083d305ae1e5c2ed8369083610042f3409982f6026c04c81ae8137026c0bd41af835e1b2c25e41af835e05ec04386210836071c0bd807306b6179c16b8400835f05ec0438621010a0c843af817d87ee0314366417b845a188c087817d014e188c087822d035e08940bd82bc835f12cc11687cd0e561b2c0f98623021e08b41ea86c5035e030c18844b3845a0dac313885082fb08b40be801d0d960892188c035062212ca25ec22d057a1ea431044bb86f60f7a0f3c8510bb5071e0f381c6826704cc0034111823a044401f429b8666001a12ec1a104b9036e2a985570d8e0a6c0e680da896f0db41fd44b385da0c741fe80e507c112c60ed8108895b047c15e420f83be1d420ddc20f037601e40498091008e0a02132c4f504ca14ea255c09d04ca0f9a253c55506421b1a24fc4af0e620f740f242578342095a243c119007d049e09387e488630f642184485875a11be1dd82f288d302b405785f48893044c090803e883f027c38e43f38c9e11942f843e583f61f1a1eac32107e6107a1c2c2d7088d0c2e0f484c885bb027c185401f8072007a169c1210226112212ac35504a9045e26681fd0e3e0f9434e82d30eda09cc0238108813f027c01985d8813f012c3434033813e1a1c28c85170a361414129825105e60bd42eb85db0ba217340fe80330ba609dc11c80ad05b900ce128811702da050c0ee809f04a617342ed85170a320bcc29a80330cfe0cf408f83c9063a0ff2019c09f0a36176c08b816d0a6a13ac29385c7070a0aec019438587d20d9400d858a860b0c741fb4117822e173a0a1c0050285045e08b864485bb08e411b818f015602bc0c5819305ba17d401282c903a9045e29984e708b607d41828116829f033c2b1409f829e1a1c025809f0bb1053e28b85190efe139c22d8533022d027e052846f013d029612985cc813f0e1405b809f09e609942348369029d027e2e3851b0bae145c28c877f0d0e13cc2ff814f014a027c42883d50e02174a237c0b7011e11a6128806d02850e162e385170a321dfc343851b09d613cc1288535029e029404f8143025a088c2e985d70e8e173a1c1c383070a13c2231c113007d117614b83dd0ab11166239866c87f30c741da83f888af0c84321445587f601541fc4449807e19641b184c880eb140403a40d38a1e034a223c4ff0ef1071e11781c6882313fc404440189f6144a1f1c11b08210dae1f1836a86df0f8c1b7432387c60c8a1efc3e307bd0ffe1ff85de87fb0ff42ef43fb87f6177a1fcc3f90bbd0fde20085de823b04742ef41218242177a086c10d0bbd044608885de8227044c2ef43ad875a177a1d5c3ab0bbd047e08f85de87e30fc42ef43ef87de177a1fac3f50bbd0fce1fb85de86430c842ef43ed87e6177a1f5c3ed0bbd0f761ee85de87b70f6c2ef43d987b2177a18ec31d0bbd0ed61da85de877b0ef42ef43bb8776177a08ac1150bbd046608c85de876f0fac2ef436986d2177a132c3b70bbd071e0e38264867f0e8c19f41898406084411b81490312073a001c0030955111604286488417082c403444382ea052417f44418a2200fa21fc2f90aa9007e043801e88630be42a9442b8f060c7a211c78303ea12241aa84c4837b063c0de41c7838e0074365441f8d960af220dc22b0db51066306841384ee203a208c1f30d89103e25a82950ab110261d18656844f10c411341c7838e178a058c0b10bc5027604e85e2880f10c435641dd83ba178a0aec15d0bc50c2e18585e287d310c426f43e79092178a1eac7b90bc5079e0f385e287a710c441143cd904e178a1e2c5910bc50efe2ca85e2877318e42f143af878a178a1d4c79f0bc504d62188134874f115c2f143938f46178a1c5c7a70bc50e0635e85e286ef197c2f143758b76178a1b9c6b30bc505960b285e282c7058c2f143638966178a1aec4bb0bc50d6625b85e286ab12b42f1433b8836178a0b0c1610bc50cae218845c82d310c40b4416b886205aa194c4490bc50c7e22385e28637110c2f142ff888a)))) (q (q (ReplayFast.packedGroup 6 0x1782019c06d0b9e0fa4155806d0896107c2798033095501b6129806d0b9902c613d80b080db0374244851704ca176c06f85cf084601b4086c48905de1054279831081bf02dc244851704ca05b437e814300dd03763d782f30776107c2f080dd023e0c141a983690d16176a06ec3bb083e178412385d703fa1bf412985cd05ea014c2f385c70e2603742ed83650d120c4c0de856904ee09e413d85d30ae61c6400340dd848e175c12985cd07761bf420f82f500a6099427a84e901be0d4c06e40df8b8e037c07dc0f30e45037e20f85e103fa1c4c26680530bce143c058827b0a1e02c413c857b0d6a088c2df81c6816308dc11c818b035d014e058805307b21eba029c0df00a6022422b810c81bf14e4058c11100a603ec08f80b1058611bc02980df01f6145438e808907ba196401f84c709960be42a886650655044602983210c86145408840fb80a6145407d83210c86044608683dd088103ee029851504ca02c406f8449058611bc1b640df83d61b5a029c51501be047407d83bb047a0c741828139086a070c02982f90222132c2e3832b02da01842ec40fb81f602c417941c3896a070c263413981be145406d40fb81be145407d411d81be14543d780fb87b20eb406dc3fb08aa036a06fc0df07b21ebc06f83b70c6a149c133851504ca215a06fc0b10a2a03ec18e832107ea04342a984bf096a18d401f84e301be0e1c179410d8a2a155a07dc5150aae176407d80b1021a002c2e3811d07fa0b0c237410d8162043417185da821b03ec01d80b1092e0ccc17982c3021a095c2ed823f0b3103ee05884850a2a036c1fe40b18a2a12bc2a98515091212bc1ee81390cc2131c0f480fb016211c420a832a81f70f742578489027214540d08555025e03ea09cc3dd091214541f583210c6a00fc2708138833b04bc0ce4435892e0eec26383050386014a212c04b0bb1107632c84ac883705b40a342eb85d6163a08ac1150b99105e12182270bae16e42e6408d803a0232209c747080f20442e643f98f6a0f4a1eac8330a610f4e11385cc879b10d42e64245848a1732126c24d0b99032e0658284838f12a42a0417783ae05da06bc0d7038d0db61b683f680cb0c74032434984ee175a06ec0dd06910b560a8810881bb0b54176831d07f203741fb416f8036114404b82ff029205c404981db03a603240844081810205ba016c1d90d1a01ac3e7802c878b1d5c37b43c38fee175a1c2c4810db90b8e29e87e305c60bca109c4510edd061e22883848117101422782d70d4210dc0a684610ea9000e16b81fb080a133429e84290596022c109843702aa055c03f800282d705ac0c3419b883a066c238423d89e612741dd863483cb08f42e841a183ca17420a1c1a102850ec61e285d081f7068407d43938342187a018c0310ba106660cc85d0806b068401a419b833617421c1c48f0ba106760d0819c86d712842e841478342051a12dc1a104b50cd624d85d0866712642e841ed83da174200ac0150e35070639e81d302a2082c0e040d980e61822066c0cd01b2071a09dc13b0ba10cb60888304841f006410741978712065a188c45b0ef90c0624a85d085c713d41e0863485a7107c1c587c105b9069e0d382ab88a61782100c5070fe106e616984cb07fa0f6c32c413f89ee04fa0d3c1530292112c13782fe827f18941dc83930efd049e09f85d081e320ec2e6402d8f42049a004c0f103b21dec15587650372069c0d48009060211e4016856b0ade156c28581c881e307643bd804b05560ac407887cf0f42080414281278392142c0938790811b1f74046425189920c24102c3230e7e00ec028816b8c8205aa026c04d0409087e10182770ca5022e280843d0876128c38b87fc80c7087c031808a82ff05fc2e8407780ee157c03d856703ae05e20f7c1ef0ba1093e3638556847b12bc253823c84970f0435842438486174211ec48b093d08b612585d08387070c2aa4227849e1742112c55f0102159a111c2d708220d44196807b0c29086623b847f0ad1041607881050ae5082e0df873a828305042e941bd8a1e08e40c78468821b0434243405780ae0c8a0b1c33b02c60ca20d8c3670b8d05f600385d282df09ac109415b823607e402c410b86420ff2070c209082d0226207844907f90216290843e80e301f420985b080bf0ec428c823c80ab009c01282030379001e2e7808502de001c02f80390e0608a402a405f8b9e05bc02f815b02be08a404440558f9a1caa003c5cf010a0504070816f00be01c42ed815b02be08a42f3820b08b6001c0d880550216107c20383c10645015611481b108b6179c08582bd00aa101a085c5e50f6a204a003c5e700e2082c2ed815b04321b2c0be80070666042c2f287b50fa9042e04f841f0b6a17fa015c027005501c619a815f0452088c36d810b00e1088e11185e50b8e057c3ce822908920af4365817d10a9088e19a825300e106c60d88463057900ae0158468843717c42eb406d8c9a178202fc5cf02de03840a0805f00da1b620d8c121057901b62f2822904be1b2c14982870082179c2eb82530b9a09442e8806d0bc2116c248873f099501b60fe8405089a1f640de405f8b9e05bc0708141010a017c2e8806d05221b2c149828f050e086c111812106420ff41f082f104da06c40f242238ba207dc1cf86a284370e2414381f78c56) (q (ReplayFast.packedGroup 6 0x12e42f3414b853a179a0a1c2970bcd04e614a85e682470a7c2f3411d86ba179a08cc28d0bcd045e14985e6822312d42f3410d895e179a085c2f90bcd041e2a885e6820b0a642f340ff8a3e179a076c51d0bcd03a629085e681171344045400b8016045a06ec20301b9039e02e814e813b13cc04e40b189ea092a03bc51700ed028611580a080ef12343254009801205c2034c1d706f101863d686ab016100c602585e700c200c40ff85cc8063002c2ed80690246012c2f380610d02012c2f38061011e0a9401885e10112006c1af8381012e024c38a82d702ee01dc07682e505ce0b1415740cf87b2179a05ec0bd00960ccc3f140bd89ea02f4179836b078214ea05ec6ed0b9a171c1c182650096179c33d806081631f9c3ca80ce804f02f401380c0805707f426684f50066171c07b82df0056107c2f0844f080a1c4c36f847f002a070423985610c6a14ec1c785e70a0a02c430a402b871217fc05e80c108be00aa013c02708d1037e05b825a811302241f4838081bb098410840db842206cc082405780ae130a02fc5e700be1a5206cc0390bce0c840d084cb06560be2067c79103ae1852044c2ab01b2108413384e5019e174c1f4826f0112176c0c185d90896036c06e80e70b8e006c1b2879d00ca037c15c80e881b7036421082670112176c35280d90602108413383e9019e174c13780890bb6112c07f85c701b60ea441d40ff88e602242ed818308960d94204816e81cf176c06e85c700360d943ce80df01d20aec15c84cb098a0c841b18355007e0bcc1ed80ff01ce0df425b40ff842e0bfa074c7070441037e36582b50642132a06ec22b06ee046c0fc82bd09960a1c1e1832081b30fa4044844b01b2179404f809d07cd036e2e6847306ae102206cc44b01120fa40c185d9019e174c2ed816d01b21734113814303b903662f3850707461b0c1d183b9057e18a2067c1a7030617642f380db0112069c2ed81830bb2179c3fc85d7048e07142f240b98f9a0dda044c5e7055602242838183089605b42ec83e90172033c42080d881b71fe420340d984de0bea067c26f018e13140f78845025a0c6a063c4f707720d8c1aa84490efe0eac0dc8321007e0f6c1a383fa81730aac23980890caa179a044c44b07d21794019838b09220b4c168835500ae0952042c3990149010627b83b50cc500a611b8239032a02bc1754023800607bc26282f308be090c2eb8029057a008c11585c70452112c21085cf06560b8400d817502920ca2011c3210ba600340114029800607bc190842108920fb40cc8023039e174c0af832b02c9008e00181ef0066179402085e70a0e09dc0fd84cd031216c411c844901b200fa006c5d303f6000c0f780330bca01042f38507099a0fb415e8243044e175c2e68277061a171c11785cf0b6216a433886530472033c02e814b08661b9c05782cb001a008c01486148083000c22e8041063a0c8401f8643081e0f6436a82f28083000c22e86590066179426384c908e6112c042828d0bae022402080b904e1022601985e507b21eec04440b9806620bc2f240858006117432c84c90896131c239855907b2021417985f7077d0216001845d0cb2131c264844b00661794020c82f0669000e01880db084a179c00182f30082174c003808505f2058c06380dd08e602e206ec2f9063a00cc2f281a108fa02e2063c3dd0542156205cc453085a0b1c0f340858082174c003816d01b6000c179831d08420cac04284a30eee130a042c4050103133410940418082036c00182f3063a133401985e505460cd422682d7080a201421b85cf094607b426340418bb210942f382f9008216a40a481f3080616a40a484cd03f6020418f842b0896173c3ec884b0631010621285e70bb2097c13080850bad000e21285e7095e01042e980b90b9e000c3c182e105f5000e21285e70daa097c02085d30a3a117c22680028173179c36a825f0b5218340a483ae808310942f3851d095e00c404780330bca176400387c503ca1b542eb847d03b2097c363850d03fa1ec40208237035a0aa40c580c70172041a018c0db006617942ec84250bce171c07f800b0bb600c41c483b505e612bc28e80dd0ba61f140f287ed0bad03760fd869d00fa097c3b183be8063171c2ec84250bce03fc06d801b08a605d40a4835f00620c5418e82e705e60b5c1d740318bb210942f380ff0062171c1fe80e90f1d00c62ec84250bce03fc22985c7003605b401985e507ba0d7c3c685cd01ba0fbc1f880df007e05e43b981d100620c9206fc5c70bb210942f380ff096a114c00d877308b2068206ec5c70bb210942f380ff01b6006c1af878d0b9a0f7422980dd007e1e3c074830507ee0bcc18a82e70ee60b5c119819906e90376190811907ed036e21285e707b2147c34885db075603741b480da81bb10942f3805f0d22176c1d583d90a3e17642e380ff06be006c3a580970ba603a4085824e80bf147c218405386c61312019c033075a014c20f885c80a700cc1d6841f00be03740198519048e094c2e6826508e60eb437e841f00a6179c2e385e10bae0d7c3eb80df0b9e006c33b87190dc2114c388817501d61c9c0e9815881bf05b4103814080bf0da402f40dd80a610942f3403380a6179c019842480db0da4196403380da112c3d7803303ea132c18e82f30c8a108c132844d021a) (ReplayFast.packedGroup 6 0x178405780450006178404684cd080a171c0be81b1089a1f6407b81fb101610a4048801705b2096403a40458bc2011405740b783d60af2022c5e1008a00bc343816d048e175c05b85d3015604e205bc60d0b6e199c36f81bf04ea006423b80b4808b178401780030b9e113405b80450bca11f41cf866e808b1784001802f03ea02dc34285db0d0e13d43eb8473008a14ec1a28060816f0294057c2a30bc902ae08880878456045c0878123010e00fa046c0a5005d018604c811b011900be01785d8808b1a1c29d83c10bfe0c8c0d7402f8062171c02285e1000600bc03080b70d0a176c0d380ab0f06042c0ae8850815713d434387d708e614ec2ff810d02de060c0a584ba80c3176401885c70bc200bc31d85db0cea1e0c085815d01e10116017800300c217643778333031e07b4343816d02fa001c11685d7008a176c27a853b078202bc2ff40458a0203f41cc80dd051603043188157015601142f740af821a131c19185f902dd01862ec80310bca176401780030bc205b40be81fb099a1abc2ed80af08ea11ec3ca85690f220184156826103c2175c022861d079902be1ea85c680c30a9c06d402f828e00bc03085db0bb21a1c05e802f0bb613d43438333028614ec1e0806385e604340cd885080c3000c2f086850dde00be2e785e50bb200bc0af85e1000618ec155866d08f611d43ca877b0dee1d940eb80d10c2900be01780070bb2176c00185e10bca0e5c2a383970c56175c1e680fd0ca20ac416682cf03ae077c1e2402f8bc2000c2ec85e50b9e174c3bd8060800700cc001400b8bae174c00585da801b19f42ed40038bca000c03180ed001a05b42f0817d01b204842eb823104e6133438f821d0186005c00885730aee15b42d783d705d20e5405787ed005e02fa06cc0d90019000e076800d0006171c117811f0d750486074817681db00340b6817d04be08c400180a3024200340b685e1000e171c117815901da03662f0800307a611f43eb814080c71784006806302da05f41e480c38a0601f41af821d069a0d4416d82d90ed5018e0b1800d0006018c06c811f0b8d018e001800d02c6018c05181590b8e04842f08621011a0da41f785db0d8a0c9c16383370746030a0acc12106a6171c046c22f0119018e08b806301b103b60468369067e176a06cc621057a08bc2e34087810e02840b482090b110206076815902dd01261da8304804716a40b9817504ea0122006c00d0046179202fc11702cd008e2f0847d0b9e0aac336400d8006178400685d3022e017c23981ef0046178420285cf06561314251808080bf173c00185d3022e178436f805f004707bc072810b01fe131c18e8022801b179426685cf00060a942f0820d038611cc23a800d080a054c306844f0ec619ac105817501aa012602481e2801b000c0f785e10216131c06c80a3001a05920e1c5cf0bc2000c36f866d00be07bc08587ee836b091410d411d823a05ba0cbc0ed05e5063e08583b0829f1a442f0409d829e02720c5c111013905ae2ec815f8062171a089c0e90385000e00185e080c7045c1148099022611240af80630c45059e115841d01be021c31f415b845612b20a0c1f50f0605020a1c5190fc1031606283f6820f041c1fe414182161324190804e8273045c0b7404f8216028c02780e4826f0434238412383f20af2072c10b02dd031602c83ff098e0dec0c48106815308ac050841c806b12b406f803505120c841f1409d824605ba02cc09d0066179405486250bc20c3c179846b08da11cc1c4866f089a114c02c85ce813b00cc05486250d2a0e2404e40a98756065c2ed401d839a06540b5801d0147050c09c803e813b179410085e080b31e0c0c1816f07d603941854051823e00cc365832107fe0dec06283c706d2047c08b86cb05220c840c483fe809f139c17d4021809e042c343816f0286060c01983df00a21e0c0278687021605bc15b80a50dfa050c32c8139007e015c0c1811705da0dec1bf809d000a00d40b3832909c214ec26080590042019c42e409d85da1a1c019806f102a1f8c1b784c1014600d40ad4051809e1a1c085816f05661bf40a18659027200fc02b81170306131418484c9091214dc02882f306fe0c7c04e839302cd014e0f58052813b0cec09b40558cfe176a027c05703a213d401984cd0bc2091c37e80a50bae07f4027844b0556173c0a084230bfe027428c853b08e60dc413b850f043e08e402a818f0326062c05480ad015606b43e485990792152c39b8317073a0c0a04ec423048e175c13b81f503fa143c37e80a5099a00cc3d782f3098a0bd4251821f047201540c7854b0326062c05680af08d20f443e481d4809f015c2f086fd009e106c0a0404f848e175c0fe86fd014a00cc007c2770a1e087c11c818f0e26062c05680ab015e1f24216847f034606d40e7800f009d015e019809f05a61244131809d06aa015a0eec7830ce507462ed82dd0bc200cc34280a4839f15cc30a82190e69071e16b835f05c9070e082816e838310f41e484a302c906f61b2801b0e7219e20dcc01b088506be08684c6833f13340cf40b7816e09720d3c0b704ad01be05b806e806b02dc01a4199877a1732061c0c30b99031606285cc832b14f413641898a7a0f820c1c5530bcd05de2ab85e682df15542f341658ab2179a0b1c3dd0bcd05661ac85e6829f))) (q (q (ReplayFast.packedGroup 6 0x1d8c30287450abe20dc02e852f034608ea00ac5c70072001c33d80010b8e00e4003801b07d208340d885e5005e0a941e982450bae07f4286801502f2074c022857b006e165c14182370326068c297839b071a1692022c0ef01ea1ca404a40398b8e06c42e981f1001700042e985c70582171c12280e10015005e00081170132005a00ec001045e01fc0fa801d04a20444087401d800208bc03f81f5057a0944086801c805f00bc01c867f014900ee117805a80732134017c5db000200e4017804501320d6c3ff82d7079e023412386fd0bfe00ec2518446808f061c000403b8002027c0588075013201dc09a80a10cb2131c191803b0339011601c802f041a171c02b817c80730004023802f041a014c047805f0bca1ffc1ad80450072175a022c0010a0e019427c82d707960112032c481073614a2022c00103fa1ecc25285690afa00041e782d709f2034c20880450801017e1fc85e480a7014c0008047005e08342f285c702fa141c1b3801b0ffe000404b810101de05d40e481510af5014e017820d0b8e05f433d83d2808f00bc0b68006805f0004023805300be00bc2e9405f807e176a02dc00100fe01d404681f509960c1c10240578cf60292029c0470b8e01c42e9404790b6133c02380010b8e0b042e940478bb6216c07040438cd20002017c4190b9d008600081170456026405b80868003000401780470bca016c02980210bb6010c02b874300bd015e2f2805b008e010c02980a7075203c2021c2a500a6001c01085db0b8e0d9400d8679037a024c1208073014e015c28387b700ca02140b8825f050e010c2eb848103fa1192042c053000e01940b881491039010e0d481ad036e010c084406583a612c202dc05b005f1094017405b8bca008420b85da80a700bc02980330bca141c01085db0ba607ec02d85d704ee183c315839107420fca02dc0210bb610940e28244806b08bc0fa8065006900f6164803c80af02bc08582fa80a70004023c0210bb61a942f240398f6a0912010c001004200be08580a7015e0bea015c0cf07560fea010c4250056008411585e5005e0da4033811f017203e4014c039005100be28380af014e210417d4029864207e40624021804208340be85c7011202bc05381b8804300a42f2802102d500a6293802b099a174c0b585c703f601f410a8149015600a2015c4250bca00bc41a80a706d2047c015803f108a04b4061831f0756031c25f83f6807f019c05e402f8bca015c28385d30b8e03743da803f08e603242978371074a08c41af821d0ee2072c13e827f008e004405d805b0c2a00bc0d5403f814e038c0538053015e0184042808b0c32077405e829b06aa0c8404d803f07560f6c059852501bd038e2e780c70112006c40184c481c3022c40940dd8ba6036e0fd840704ee1a7202bc5e507f200aa000c057000101060208000818f031c000407780ee0002044c08900010366124800080cb019400040c98c4a0002061c13f000102f62de8000816b0384000409f813e0002057c26f000102ae1d38000814f098c000409b8efe0002048c1270001023620f80008007000c241408b827a0002042c42f0001020e20a800081030c04000407f88b6000203ac4910001018627b8000809f000427b80ff019e0eac198816080971bec000402b8002098c18081ef018e1312014c00104de098c085804f063600ec37c400388420006001842500021bf4015800310b600a2022c32f010500f600982e48057000c01e84248053053c2ed8003084a00041e98061023e0da400081ef009200a4115804a80531784022800100c21f2c1b4811f0ba607ec0018507099a0aac0158075071219bc23a82430bae09dc10f87f90ce20494014407583f6000c28384cd00020fec1e482430bae09dc10f87f90ce2152c0928467005100ae23d802a80c300041e9804505560a942e3801b02f205d40d9835f00021c6404b80930192078a028c07f0449011602285ce809712b4365805102f501160018425008a0004030404582fa171c000800304860d24118403d80020f4a017c18d03221572015c3a50a51003e0c483fc8003000c000862f0bc100062f285e1099a000c02585d900660084202800f089e0d6c1e782d701360d2c0158477033e0004045402b8dbe1782007c5e50006012c2ec82470bae000c0be804b0bb207f42f08021006600ac226800e805700ac2f0862f000500ae001804b0bb202942f2402781fe065a00bc087015600f409c802b02c9000e0228017005e000c013839f048607da030c13b10a101162f280170dfa00ba013c01707a600ba00bc027008a005c2f28003073e178423e82ab0cdd005e00b8021005d011601785e1002e02342f287bf00c100ae07f83de804f00ac01385e1002e00bc00185e5008a01862eb80e902320392022c39f0fd900ae01385e1005e179423e81b4804f05f404680270b8e1d840014027805e009c04685cf002e1a1c01585db09ea011400b814502620d041b94045805e176c3438061014604740408177021e00fc2ff82bd01c6205405384ed0302061417f402b8bc21a140014027845e173a00bc5e1002e009c2c385e4804f005c022802f000617840468687089e133420285c7002a1c4c213847f00ea174c09c84a30872053440785c701ee00ac01380850bb501d630685b70ec606fc06a80b4802f) (ReplayFast.packedGroup 5 0x4a01cc7f70025001600284248023004402a400d822a0032000c2df0001003e00780cc806f164c000403580020cf400940318b36004a017c339002500ae31480128053102c00040278732004a011c3a1002500861c88012803f0c9c009401d82a2000200dc397002500661b08012802f0d5c009401585ae0002009c5db002300140068067026621442128011002a174c3e68013009e13a41a180c9025e04dc179818b00d9005600080170ffe00542e74017807e003200ac0050002109416b85d9099a054c406826904d610f421d820f0251004e006801106d20104030804f032e02d2008c005001a18ec03385d910a2004441f8090802302f42e7400f8062002a006c00502d5002e2ec8005801a0014005811f0042002c002800d0002003c2e984cd002e173c3ff803302a617940e285db002219a433382d703b6074c00987630876103402840118102047c1b4802b0092009c031400f8002174c15280170b9e1ffc0a983d30cd2199c0ed81d300261d8c30680d5050204ac028400b8036171c2e9800f0016003401985e5000a0d7c00c400f8002174c2e3804b058100160008011002a08ac04c800d023e00cc00e800f01be0a1c0ad80a9083a07ac0b4801f000a0da4037400f800200cc08f808103de056c14782910d960c8401481a106d2065417782f1078e003a00ec00105ae00cc2f28507000e0fa4106808f099a18ec1e982450bb6175c1ab81fd05be0cf4360803d01ce08e412f853f0f0202a200ac001001a004400e85d30046005408185ce8047174c02585cf02fe1d1c000401d803a173c04580f0803b000420985d28023004400dc001003a171c006800700360fa416b835f012e03ac07981c705ce05d417b8151055d00762e3800d0002001c00d83e9054a0b5c1af8097012601340ba807b05a900462e985c7003a000426682d700fa0d7c118821d09b60d3c03c80fb04fa00440aa832f0ab900762e980db0b8d005e08f807f045e1aec0fa80168033149c152807d04620f9406f82350375005e051832101b2132402c8106802b00cc03f8034801b00bc00a800d000e005c02b85c6801b00040178015048e175c2e9800d0b8e00ec2e787ff03fa133401c400d802a02341c4802f00ea015c2e7807f03ea131408685ff00190056000802f054a179400a80170ba600740fd85cf0ffe054c01b839f0046199c33480130032074c3b1860501aa0a042b3850d0256157c29780ad034a02fa011c001005e005400b801d0b9e1ffc2e98153099a0a9412185d70ce2008a01cc0010d9200040a9859d05ae070201bc001002e174c0a981fb07a6091433386690bae004c00c850d0256)) (q (ReplayFast.packedGroup 3 0x1582004c0050022003c004809f0006023403a83b3010602740ce8136802300443778008801f00441268009801600140018007041a179401c85d7001e0f34004801d0dca1a343bd80ca801f00140058003000e00e410686f70eca1dec0eb80d10509000e001808d071200cc00c801f005d000e00585e50ba6000c2e7800f03b20224021400f8016004c1e680370bad000e00185d300961794009800b00d6005c01a87a10062002c00280230042003a001c5e50ba600ec2e780030bc9002600581d90011000e005801b0f2a14b42988509005a006c00182fd005500ee2e9800b00361e542968531009614241c24013838a) (ReplayFast.packedGroup 2 0x2c00080330bca000c2eb81fd0a1a0022001c00500020034001800701d204140898177094604341e480cf05e606641828353008d002e000803300261792004c01f002e00bc0028015002e007c00084cd0046008426e8035069e00a406b40018016000c003800f0bae0044000800901fa009c0608069004a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486715 : (runProg 6 (evenMask 217) (s2486715,get4 s2486715 0) p2486715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h36 h43 h56 h58 h60 h64 h74 h82 h94 h100 h107 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u136 := (R Z3393 u208 208)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2486715 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 (R u26 Z1245 26) 57),(R Z2487 u128 128),(R u1 Z6 1)⟩,⟨(R u43 Z512 43),Z1577,Z2773,(R u43 Z512 43)⟩,⟨Z776,(R u37 Z1915 37),(R u57 Z3014 57),Z776⟩,⟨Z1002,(R u101 Z2317 101),Z3427,Z1002⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z1390 u123 123),Z2541,(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z579,Z1598,Z2799,Z579⟩,⟨Z804,(R u120 Z2057 120),(R u121 Z3144 121),Z804⟩,⟨Z1076,Z2346,Z3666,Z1076⟩⟩,⟨⟨Z334,Z1499,(R (R Z2641 u99 99) u123 123),Z334⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R u36 Z1723 36),(R u120 Z2897 120),(R (R (R Z678 u10 10) u30 30) u142 142)⟩,⟨(R u82 Z903 82),(R u74 Z2147 74),(R (R Z3232 u64 64) u191 191),(R u82 Z903 82)⟩,⟨(R Z1151 u151 151),Z2372,Z3854,(R Z1151 u151 151)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1554,(R u37 Z2703 37),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u71 Z748 71),(R u36 Z1834 36),(R u121 Z2932 121),(R u71 Z748 71)⟩,⟨Z952,(R u36 Z2234 36),Z3322,Z952⟩,⟨(R Z1205 u56 56),(R (R Z2434 u103 103) u107 107),(R (R Z4155 u60 60) u124 124),(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z1276 121),(R u57 Z2497 57),(R u1 Z36 1)⟩,⟨Z531,Z1581,(R u120 Z2781 120),Z531⟩,⟨Z782,(R u101 Z1934 101),(R u57 Z3110 57),Z782⟩,⟨Z1023,Z2329,Z3469,Z1023⟩⟩,⟨⟨Z265,Z1425,(R (R (R Z2565 u18 18) u58 58) u178 178),Z265⟩,⟨Z599,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2829 u39 39) u56 56),Z599⟩,⟨(R u1 Z830 1),(R u57 Z2070 57),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z830 1)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2353,Z3743,(R (R (R Z1098 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1534 94),(R (R Z2646 u99 99) u123 123),(R u7 Z340 7)⟩,⟨(R u7 Z710 7),(R u36 Z1727 36),(R (R u120 Z2910 120) u128 128),(R u7 Z710 7)⟩,⟨Z917,Z2164,(R (R Z3236 u64 64) u191 191),Z917⟩,⟨(R u71 Z1169 71),Z2382,Z3958,(R u71 Z1169 71)⟩⟩,⟨⟨(R u74 Z473 74),Z1558,(R u37 Z2719 37),(R u74 Z473 74)⟩,⟨Z758,(R u37 Z1875 37),(R u121 Z2940 121),Z758⟩,⟨(R Z966 u67 67),Z2262,Z3328,(R Z966 u67 67)⟩,⟨(R u120 Z1215 120),(R (R Z2460 u64 64) u176 176),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z1363 u28 28) u155 155),(R Z2511 u33 33),(R u36 Z156 36)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1585,(R u120 Z2790 120),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨Z791,(R u101 Z1940 101),(R u57 Z3123 57),Z791⟩,⟨Z1030,Z2335,Z3545,Z1030⟩⟩,⟨⟨Z287,(R (R Z1444 u90 90) u124 124),Z2594,Z287⟩,⟨(R Z621 u5 5),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2837 120),(R Z621 u5 5)⟩,⟨(R u82 (R u65 Z845 65) 82),(R u121 Z2096 121),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2361,Z3756,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1541 94),(R u36 Z2657 36),(R u71 Z367 71)⟩,⟨(R u7 Z719 7),Z1755,(R u57 Z2921 57),(R u7 Z719 7)⟩,⟨Z924,(R (R u43 Z2195 43) u171 171),Z3257,Z924⟩,⟨Z1182,Z2392,(R (R Z4014 u60 60) u124 124),Z1182⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1563,Z2748,(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,⟨Z768,(R u101 Z1901 101),(R (R u121 Z2945 121) u123 123),Z768⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z2276,Z3382,(R (R (R Z991 u18 18) u28 28) u148 148)⟩,⟨(R u120 Z1224 120),Z2468,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z1378,(R u121 Z2525 121),(R u36 Z160 36)⟩,⟨(R u74 Z573 74),Z1592,(R u120 Z2794 120),(R u74 Z573 74)⟩,⟨Z799,(R u36 Z2029 36),(R u121 Z3137 121),Z799⟩,⟨Z1053,Z2342,Z3613,Z1053⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1470 u30 30) u157 157),(R Z2616 u179 179),(R u71 Z320 71)⟩,⟨Z654,(R u94 Z1643 94),Z2847,Z654⟩,⟨(R u65 Z856 65),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u94 Z3204 94),(R u65 Z856 65)⟩,⟨(R u7 Z1143 7),Z2368,Z3820,(R u7 Z1143 7)⟩⟩,⟨⟨Z386,(R u94 (R Z1548 u90 90) 94),(R u120 Z2680 120),Z386⟩,⟨(R u7 Z725 7),(R u36 Z1822 36),(R u57 Z2927 57),(R u7 Z725 7)⟩,⟨(R Z943 u3 3),(R u43 Z2227 43),(R (R Z3262 u123 123) u128 128),(R Z943 u3 3)⟩,⟨Z1193,Z2411,(R (R Z4076 u60 60) u124 124),Z1193⟩⟩,⟨⟨Z499,Z1568,Z2762,Z499⟩,⟨Z772,(R u37 Z1907 37),(R u57 Z3010 57),Z772⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R Z2299 u173 173),Z3388,(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨(R u120 Z1228 120),(R Z2482 u128 128),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z1248 57),Z2488,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z514 u3 3),Z1578,(R Z2776 u56 56),(R Z514 u3 3)⟩,⟨Z777,(R Z1931 u166 166),(R u57 (R u43 Z3015 43) 57),Z777⟩,⟨Z1005,(R u101 Z2320 101),Z3430,Z1005⟩⟩,⟨⟨Z258,(R Z1391 u123 123),Z2547,Z258⟩,⟨(R u74 Z587 74),Z1600,Z2806,(R u74 Z587 74)⟩,⟨Z811,(R (R Z2059 u100 100) u103 103),(R u121 Z3149 121),Z811⟩,⟨Z1080,Z2348,Z3668,Z1080⟩⟩,⟨⟨(R u7 Z336 7),(R u94 Z1528 94),(R Z2642 u123 123),(R u7 Z336 7)⟩,⟨(R u94 (R u74 Z695 74) 94),(R u36 Z1724 36),(R (R u120 Z2906 120) u128 128),(R u94 (R u74 Z695 74) 94)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u74 Z2150 74),(R (R Z3233 u64 64) u191 191),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R u71 Z1163 71),Z2374,Z3866,(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z427 65),Z1555,(R u37 Z2706 37),(R u65 Z427 65)⟩,⟨(R u71 Z749 71),(R u36 Z1837 36),(R u121 Z2933 121),(R u71 Z749 71)⟩,⟨Z958,Z2236,Z3323,Z958⟩,⟨(R Z1206 u56 56),Z2435,(R (R Z4159 u60 60) u124 124),(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1277 121),(R u57 Z2499 57),(R u1 Z39 1)⟩,⟨(R (R Z541 u67 67) u107 107),Z1582,(R u120 Z2783 120),(R (R Z541 u67 67) u107 107)⟩,⟨Z787,(R u101 Z1936 101),(R u57 Z3111 57),Z787⟩,⟨Z1025,Z2330,Z3501,Z1025⟩⟩,⟨⟨Z267,Z1426,(R (R (R Z2566 u18 18) u58 58) u178 178),Z267⟩,⟨Z602,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2830 u39 39) u56 56),Z602⟩,⟨(R (R Z833 u18 18) u145 145),(R u57 Z2074 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R (R Z833 u18 18) u145 145)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u150 150),Z2356,Z3746,(R (R (R Z1101 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1535 94),Z2647,(R u7 Z342 7)⟩,⟨(R u7 Z713 7),(R u36 Z1728 36),(R (R u120 Z2911 120) u128 128),(R u7 Z713 7)⟩,⟨Z919,(R (R u43 Z2191 43) u171 171),(R Z3237 u191 191),Z919⟩,⟨(R u71 Z1174 71),(R u43 Z2383 43),Z3973,(R u71 Z1174 71)⟩⟩,⟨⟨(R u74 Z479 74),Z1559,(R u101 Z2729 101),(R u74 Z479 74)⟩,⟨Z759,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2941 121),Z759⟩,⟨(R Z969 u67 67),(R (R (R Z2270 u100 100) u107 107) u124 124),Z3372,(R Z969 u67 67)⟩,⟨(R u120 Z1217 120),Z2462,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z1364 u28 28) u155 155),(R u121 Z2516 121),(R u36 Z157 36)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1586,(R u120 Z2791 120),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨Z794,Z1957,(R u57 Z3124 57),Z794⟩,⟨Z1032,Z2336,Z3550,Z1032⟩⟩,⟨⟨Z288,(R (R Z1446 u90 90) u124 124),Z2607,Z288⟩,⟨Z638,(R u94 Z1633 94),(R u120 Z2839 120),Z638⟩,⟨(R u82 (R u65 Z847 65) 82),(R u121 Z2100 121),(R u94 Z3193 94),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u7 Z1135 7),Z2365,Z3769,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1542 94),(R u36 Z2663 36),(R u71 Z368 71)⟩,⟨(R u7 Z720 7),(R (R (R Z1760 u66 66) u97 97) u100 100),(R u57 Z2923 57),(R u7 Z720 7)⟩,⟨Z926,Z2223,(R (R Z3258 u123 123) u128 128),Z926⟩,⟨Z1183,(R u43 Z2394 43),(R (R Z4047 u60 60) u124 124),Z1183⟩⟩,⟨⟨Z493,Z1564,Z2753,Z493⟩,⟨Z769,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2977 121),Z769⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u37 Z2278 37),Z3384,(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨Z1225,Z2470,Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z1384,(R u121 Z2529 121),(R u36 Z161 36)⟩,⟨(R u74 Z574 74),Z1594,(R u120 Z2795 120),(R u74 Z574 74)⟩,⟨Z801,(R (R Z2035 u39 39) u56 56),(R u121 Z3138 121),Z801⟩,⟨Z1056,Z2343,Z3661,Z1056⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1472 u30 30) u157 157),(R Z2618 u179 179),(R u71 Z321 71)⟩,⟨Z667,(R u94 Z1644 94),Z2850,Z667⟩,⟨(R u82 Z891 82),(R (R (R Z2141 u10 10) u58 58) u170 170),(R Z3205 u128 128),(R u82 Z891 82)⟩,⟨(R u7 Z1146 7),Z2369,Z3823,(R u7 Z1146 7)⟩⟩,⟨⟨Z387,(R u94 (R Z1551 u90 90) 94),(R u120 Z2686 120),Z387⟩,⟨(R u71 Z739 71),(R u36 Z1828 36),(R u57 Z2928 57),(R u71 Z739 71)⟩,⟨Z945,(R u43 (R u36 Z2228 36) 43),Z3318,Z945⟩,⟨Z1194,Z2412,(R (R Z4137 u60 60) u124 124),Z1194⟩⟩,⟨⟨(R u43 Z500 43),Z1569,Z2770,(R u43 Z500 43)⟩,⟨Z773,(R u37 Z1910 37),(R u57 (R u43 Z3011 43) 57),Z773⟩,⟨(R u82 Z997 82),(R u101 Z2304 101),Z3390,(R u82 Z997 82)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z2484 u128 128),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z1253 57),(R u57 Z2490 57),(R u65 Z31 65)⟩,⟨Z522,Z1579,(R Z2777 u56 56),Z522⟩,⟨Z778,(R u101 Z1932 101),Z3105,Z778⟩,⟨Z1015,(R u101 Z2322 101),Z3446,Z1015⟩⟩,⟨⟨Z261,(R Z1392 u123 123),(R (R Z2562 u58 58) u178 178),Z261⟩,⟨(R u74 Z588 74),Z1606,Z2817,(R u74 Z588 74)⟩,⟨(R u1 Z823 1),Z2064,(R u121 Z3150 121),(R u1 Z823 1)⟩,⟨Z1092,Z2349,Z3670,Z1092⟩⟩,⟨⟨(R u7 Z337 7),(R u94 Z1529 94),(R (R Z2644 u99 99) u123 123),(R u7 Z337 7)⟩,⟨(R u94 (R u74 Z697 74) 94),(R u36 Z1725 36),(R (R u120 Z2907 120) u128 128),(R u94 (R u74 Z697 74) 94)⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u74 Z2156 74),(R (R Z3234 u64 64) u191 191),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨(R u71 Z1165 71),Z2375,Z3868,(R u71 Z1165 71)⟩⟩,⟨⟨(R u74 Z467 74),Z1556,(R u37 Z2710 37),(R u74 Z467 74)⟩,⟨(R u71 Z751 71),(R (R u36 Z1842 36) u164 164),(R u121 Z2934 121),(R u71 Z751 71)⟩,⟨Z961,(R u36 Z2238 36),Z3324,Z961⟩,⟨(R u120 Z1212 120),Z2439,(R (R Z4165 u60 60) u124 124),(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z1341,(R u57 Z2503 57),(R (R (R Z61 u10 10) u18 18) u130 130)⟩,⟨(R (R Z545 u67 67) u107 107),Z1583,Z2784,(R (R Z545 u67 67) u107 107)⟩,⟨Z788,(R u101 Z1937 101),(R u57 Z3112 57),Z788⟩,⟨Z1027,Z2332,Z3519,Z1027⟩⟩,⟨⟨(R Z269 u5 5),Z1428,(R (R (R Z2567 u18 18) u58 58) u178 178),(R Z269 u5 5)⟩,⟨Z605,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2833 120),Z605⟩,⟨(R u82 (R u65 Z840 65) 82),(R u57 (R u43 Z2076 43) 57),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2358,Z3752,(R (R (R Z1102 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z343 7),(R u94 Z1536 94),(R u36 Z2650 36),(R u7 Z343 7)⟩,⟨(R u7 Z714 7),Z1729,(R u57 Z2919 57),(R u7 Z714 7)⟩,⟨Z921,(R (R u43 Z2193 43) u171 171),Z3251,Z921⟩,⟨(R u71 Z1175 71),Z2385,(R (R Z3977 u60 60) u124 124),(R u71 Z1175 71)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1560,(R u101 Z2734 101),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,⟨Z764,(R u101 Z1891 101),(R u121 Z2942 121),Z764⟩,⟨Z970,(R (R (R Z2273 u100 100) u107 107) u124 124),Z3373,Z970⟩,⟨(R u120 Z1221 120),Z2463,(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1365 u28 28) u155 155),(R u121 Z2519 121),Z158⟩,⟨(R (R Z571 u28 28) u140 140),Z1588,(R u120 Z2792 120),(R (R Z571 u28 28) u140 140)⟩,⟨Z797,Z2011,(R u121 Z3132 121),Z797⟩,⟨(R Z1046 u5 5),Z2339,Z3610,(R Z1046 u5 5)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1447,Z2613,(R (R Z298 u66 66) u69 69)⟩,⟨(R Z646 u69 69),(R u94 Z1634 94),(R u120 Z2841 120),(R Z646 u69 69)⟩,⟨(R u65 Z849 65),Z2117,(R u94 Z3194 94),(R u65 Z849 65)⟩,⟨(R u7 Z1139 7),Z2366,Z3773,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z369 71),(R u94 Z1546 94),(R u120 Z2674 120),(R u71 Z369 71)⟩,⟨(R u7 Z722 7),(R (R (R Z1761 u66 66) u97 97) u100 100),(R u57 Z2924 57),(R u7 Z722 7)⟩,⟨Z932,(R u43 Z2224 43),(R (R Z3259 u123 123) u128 128),Z932⟩,⟨Z1184,(R u43 Z2401 43),Z4058,Z1184⟩⟩,⟨⟨Z496,Z1565,Z2758,Z496⟩,⟨Z770,Z1905,(R u121 Z2978 121),Z770⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R u37 Z2281 37),Z3385,(R (R (R Z994 u18 18) u28 28) u148 148)⟩,⟨(R u120 Z1226 120),Z2472,(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨Z184,Z1388,(R u121 Z2532 121),Z184⟩,⟨(R u74 Z575 74),Z1595,Z2796,(R u74 Z575 74)⟩,⟨Z802,(R u120 Z2051 120),(R u121 Z3142 121),Z802⟩,⟨(R Z1070 u69 69),Z2344,Z3663,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1475 94),(R Z2619 u179 179),(R u71 Z330 71)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R Z1657 u128 128),(R Z2858 u103 103),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,⟨(R u82 Z894 82),(R (R (R Z2142 u10 10) u58 58) u170 170),Z3211,(R u82 Z894 82)⟩,⟨(R u7 Z1148 7),Z2370,Z3824,(R u7 Z1148 7)⟩⟩,⟨⟨(R u1 Z398 1),(R u94 (R Z1552 u90 90) 94),(R (R Z2697 u100 100) u124 124),(R u1 Z398 1)⟩,⟨(R u71 Z740 71),(R u36 Z1831 36),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u71 Z740 71)⟩,⟨Z947,(R u43 Z2230 43),Z3319,Z947⟩,⟨Z1196,Z2418,Z4138,Z1196⟩⟩,⟨⟨(R u43 Z503 43),Z1571,Z2771,(R u43 Z503 43)⟩,⟨Z774,(R u37 Z1911 37),(R u57 Z3012 57),Z774⟩,⟨(R u82 Z999 82),(R u101 Z2311 101),Z3424,(R u82 Z999 82)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2485 u128 128),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u121 Z1274 121),(R u57 Z2493 57),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨Z525,Z1580,(R u120 Z2780 120),Z525⟩,⟨Z780,(R u101 Z1933 101),(R u57 Z3106 57),Z780⟩,⟨Z1021,Z2325,Z3449,Z1021⟩⟩,⟨⟨Z264,(R Z1393 u123 123),(R (R (R Z2563 u18 18) u58 58) u178 178),Z264⟩,⟨Z597,Z1614,Z2824,Z597⟩,⟨(R u1 Z827 1),(R u57 (R u43 Z2067 43) 57),Z3158,(R u1 Z827 1)⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),Z2351,Z3689,(R (R (R Z1097 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z339 7),(R u94 Z1530 94),(R (R Z2645 u99 99) u123 123),(R u7 Z339 7)⟩,⟨(R u7 Z707 7),(R u36 Z1726 36),(R (R u120 Z2909 120) u128 128),(R u7 Z707 7)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u74 Z2158 74),(R (R Z3235 u64 64) u191 191),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨(R u71 Z1167 71),Z2380,(R (R Z3957 u60 60) u124 124),(R u71 Z1167 71)⟩⟩,⟨⟨(R u74 Z470 74),Z1557,(R u37 Z2716 37),(R u74 Z470 74)⟩,⟨Z754,(R (R u36 Z1843 36) u164 164),(R u121 Z2939 121),Z754⟩,⟨(R Z964 u67 67),(R u36 Z2241 36),Z3325,(R Z964 u67 67)⟩,⟨Z1213,(R (R Z2458 u64 64) u176 176),(R (R Z4166 u60 60) u124 124),Z1213⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z1358,(R u57 Z2506 57),(R u36 Z154 36)⟩,⟨Z546,Z1584,Z2788,Z546⟩,⟨Z790,(R u101 Z1939 101),(R u57 Z3118 57),Z790⟩,⟨Z1028,Z2333,Z3524,Z1028⟩⟩,⟨⟨(R Z270 u5 5),Z1437,Z2588,(R Z270 u5 5)⟩,⟨Z609,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2834 120),Z609⟩,⟨(R u82 (R u65 Z843 65) 82),(R u57 (R u43 Z2080 43) 57),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2359,Z3754,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R Z360 u136 136),(R u94 Z1540 94),Z2651,(R Z360 u136 136)⟩,⟨(R u7 Z716 7),Z1732,(R u57 Z2920 57),(R u7 Z716 7)⟩,⟨Z922,(R (R u43 Z2194 43) u171 171),Z3252,Z922⟩,⟨Z1177,(R u43 Z2388 43),(R (R Z3996 u60 60) u124 124),Z1177⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1562,(R u101 Z2742 101),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,⟨Z765,(R u101 Z1892 101),(R u121 Z2943 121),Z765⟩,⟨Z976,(R (R (R Z2274 u100 100) u107 107) u124 124),Z3380,Z976⟩,⟨(R u120 Z1223 120),Z2466,(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z1375,(R u121 Z2523 121),(R u36 Z159 36)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1589,(R u120 Z2793 120),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨Z798,Z2026,(R u121 Z3136 121),Z798⟩,⟨(R Z1049 u5 5),Z2341,Z3611,(R Z1049 u5 5)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1469 u30 30) u157 157),(R Z2615 u179 179),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z652,(R u94 Z1635 94),Z2843,Z652⟩,⟨(R u65 Z851 65),(R (R Z2138 u58 58) u170 170),(R u94 Z3202 94),(R u65 Z851 65)⟩,⟨(R u7 Z1141 7),Z2367,Z3816,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z370 71),(R u94 (R Z1547 u90 90) 94),Z2677,(R u71 Z370 71)⟩,⟨(R u7 Z723 7),(R u43 (R u36 Z1773 36) 43),(R u57 Z2926 57),(R u7 Z723 7)⟩,⟨Z935,(R u43 (R u36 Z2225 36) 43),(R (R Z3260 u123 123) u128 128),Z935⟩,⟨Z1187,(R Z2406 u39 39),(R (R Z4062 u60 60) u124 124),Z1187⟩⟩,⟨⟨(R u43 Z497 43),Z1566,Z2760,(R u43 Z497 43)⟩,⟨Z771,(R u37 Z1906 37),(R u121 Z2980 121),Z771⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 Z2285 37),Z3386,(R (R Z995 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),Z2479,(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z1389 u123 123),(R Z2537 u97 97),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u74 Z576 74),Z1597,Z2797,(R u74 Z576 74)⟩,⟨Z803,(R u120 Z2053 120),(R u121 Z3143 121),Z803⟩,⟨(R Z1072 u69 69),Z2345,Z3665,(R Z1072 u69 69)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u94 Z1476 94),(R Z2620 u179 179),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R (R Z677 u10 10) u30 30) u142 142),Z1712,(R u120 Z2888 120),(R (R (R Z677 u10 10) u30 30) u142 142)⟩,⟨(R u82 Z897 82),(R (R (R Z2143 u10 10) u58 58) u170 170),Z3231,(R u82 Z897 82)⟩,⟨(R u7 Z1149 7),Z2371,Z3825,(R u7 Z1149 7)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1553,Z2700,(R u74 (R u65 Z415 65) 74)⟩,⟨(R u71 Z745 71),(R u36 Z1833 36),(R u121 Z2931 121),(R u71 Z745 71)⟩,⟨Z948,(R u43 (R u36 Z2232 36) 43),Z3321,Z948⟩,⟨Z1199,(R (R Z2430 u103 103) u107 107),(R (R Z4150 u60 60) u124 124),Z1199⟩⟩,⟨⟨(R u43 Z509 43),Z1572,Z2772,(R u43 Z509 43)⟩,⟨Z775,(R u37 Z1913 37),(R u57 (R u43 Z3013 43) 57),Z775⟩,⟨Z1001,(R u101 Z2313 101),Z3425,Z1001⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z2486 u128 128),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486715 ok2486715)
