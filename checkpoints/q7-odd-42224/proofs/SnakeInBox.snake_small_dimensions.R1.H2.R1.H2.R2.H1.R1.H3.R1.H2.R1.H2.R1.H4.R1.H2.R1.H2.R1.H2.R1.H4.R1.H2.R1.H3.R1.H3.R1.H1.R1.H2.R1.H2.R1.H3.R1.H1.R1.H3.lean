import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2477452 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 123158724870216) (lf 548869) (lf 548869)) (lf 8486285992611741450374) (lf 13758931085) (lf 8389615675)) (node (lf 918828891648401540) (lf 12819243183) (lf 1810525) (lf 3277117)) (node (lf 7895918115861830975622) (lf 104466155389082) (lf 7181475939) (lf 17046757502)) (node (lf 123705863954589) (lf 55530236715013) (lf 59930565189677) (lf 126455380754476))) (node (node (node (lf 4630814725) (lf 16913129596) (lf 4630814725) (lf 4630814725)) (lf 101716168319113) (lf 6510223433) (lf 572024230805094462)) (node (lf 5436219409) (lf 106114751783081) (lf 139103053766869) (lf 3178833)) (node (lf 1269787) (lf 69823216705567) (lf 1892455) (lf 126454038577176)) (node (lf 2885984291) (lf 8412670172895966150788) (lf 1135037413930598604) (lf 139650191573046))) (node (node (node (lf 581639) (lf 138553498501216) (lf 581639) (lf 581639)) (lf 102816082649251) (lf 121510330671253) (lf 141304291885248)) (node (lf 10403094675) (lf 409636) (lf 9298167940976811278492) (lf 10201653272)) (node (lf 88521223397517) (lf 140200551866551) (lf 57731273498665) (lf 125354795368476)) (node (lf 3020201989) (lf 128106595131529) (lf 1076488969238724782) (lf 13423345736))) (node (node (lf 110512261111941) (lf 792728653582860428) (lf 6510256201) (lf 3244303)) (node (lf 30238247673875) (lf 106115288719529) (lf 140202699579551) (lf 13422362631)) (node (lf 6375596055) (lf 869299194036617376) (lf 128108608659625) (lf 125355600674856)) (node (lf 56628003282983) (lf 1794255) (lf 2072805) (lf 14228676692)))) (node (node (node (node (lf 1106053) (lf 139651399532616) (lf 1106053) (lf 1106053)) (lf 26940786647049) (lf 8707854109071898083468) (lf 2072701)) (node (lf 1187975) (lf 16040452267) (lf 68725718605853) (lf 3350935)) (node (lf 17593863946248) (lf 4094124061) (lf 106993846205060452603936802) (lf 100065759117336)) (node (lf 88521223381137) (lf 97926681079912863791333380) (lf 7315693613) (lf 12886392886))) (node (node (node (lf 11074084997) (lf 123159530176596) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 123709085556937) (lf 141304358887615)) (node (lf 14026940557) (lf 106114751733905) (lf 139103322218709) (lf 3211615)) (node (lf 120407194837147) (lf 11732696719070832476190) (lf 4353927054535982366758) (lf 94568469331996)) (node (lf 11476983971) (lf 98531217821735768159698950) (lf 1957999) (lf 109963645616186))) (node (node (node (lf 1630343) (lf 139653278580836) (lf 1630343) (lf 1630343)) (lf 1053944579064422562) (lf 52232641372183) (lf 3187075)) (node (lf 117108257235091) (lf 34638307581975) (lf 69825498701915) (lf 11275395112)) (node (lf 121506572230797) (lf 140200551833759) (lf 7047274537) (lf 94569274638376)) (node (lf 125905424130211) (lf 1044945627757707400) (lf 60480388137008) (lf 14362869846))) (node (node (lf 110512261243017) (lf 1062944631225090188) (lf 5704851481) (lf 3227927)) (node (lf 47832446984211) (lf 105565532897448) (lf 1843297) (lf 14227767303)) (node (lf 12819112095) (lf 9445602264933327044768) (lf 128108407095464) (lf 100067101294636)) (node (lf 88858040197222780681601030) (lf 1925339) (lf 1040503) (lf 15301640259)))) (node (node (node (node (lf 1204359) (lf 14362992726) (lf 1204359) (lf 1204359)) (lf 468400752277356552) (lf 778319) (lf 68727664771132)) (node (lf 1433735) (lf 8781505959783715651750) (lf 68725718556749) (lf 3227975)) (node (lf 101715094462601) (lf 68723570860061) (lf 59930162274341) (lf 13087473688)) (node (lf 123705863938193) (lf 125908377215173) (lf 68726792429645) (lf 12214460470))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (lf 10994520702001000833058) (lf 941365585509941392) (lf 140754602934462)) (node (lf 11879587985) (lf 483379) (lf 139103322218653) (lf 3342687)) (node (lf 102815008776339) (lf 140200686117051) (lf 1071984270166769830) (lf 10469531676)) (node (lf 55528088969251) (lf 8486466157489704943750) (lf 7449927727) (lf 117660227125306))) (node (node (lf 22541666230281) (lf 97318390292645) (lf 14899929238) (lf 3285391)) (node (lf 117108257235077) (lf 105015777091735) (lf 105784551419033653416149022) (lf 12214919222)) (node (lf 990879889489084564) (lf 106115691389105) (lf 7047258153) (lf 11274838056)) (node (lf 125905424130181) (lf 876621) (lf 1007735) (lf 16913006716))) (node (node (lf 9887797121271134789636) (lf 4228259887) (lf 598041) (lf 3227943)) (node (lf 100615582834835) (lf 1531963) (lf 141302345474257) (lf 15033491552)) (node (lf 12819095703) (lf 581699) (lf 15906726059) (lf 13087637548)) (node (lf 127004935774371) (lf 6241755205) (lf 8523800679) (lf 16912449603)))) (node (node (node (node (lf 1597603) (lf 15302516836) (lf 1597603) (lf 1597603)) (lf 101716705222823) (lf 1827023) (lf 140754468831452)) (node (lf 927837191354318982) (lf 3288670225) (lf 105180088500219139439820828) (lf 3244363)) (node (lf 828750302635278484) (lf 11658900734477227884572) (lf 486445941139210276) (lf 116558433779736)) (node (lf 123708011454617) (lf 125907840311429) (lf 139104127639725) (lf 123157516910646))) (node (node (node (lf 7231862348606289805445) (lf 138552827412566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129204361732267) (lf 5704933395) (lf 141304359002305)) (node (lf 1204243) (lf 3691405347) (lf 139103053652125) (lf 3252619)) (node (lf 981886983952621714) (lf 140200686117039) (lf 1908841) (lf 13892812828)) (node (lf 55528357437477) (lf 3837283095438648967176) (lf 140203773485287) (lf 138550948364346))) (node (node (lf 84122371432581) (lf 130303739125925) (lf 712789) (lf 3326217)) (node (lf 954846693886673028) (lf 104465954168982) (lf 140202833862871) (lf 1572999)) (node (lf 1302559) (lf 141300197744801) (lf 860201) (lf 13892911144)) (node (lf 1026915284316102788) (lf 1695949) (lf 1007667) (lf 1695811))) (node (node (lf 112711552868493) (lf 7449468967) (lf 14967087323) (lf 3244331)) (node (lf 118209782161559) (lf 105015911211163) (lf 9445746397716005126304) (lf 15436144742)) (node (lf 18143888220177) (lf 1630403) (lf 7315742821) (lf 116559775957036)) (node (lf 127005338427555) (lf 14832771277) (lf 7986667575) (lf 13422420040))))) (node (node (node (node (node (lf 286739) (lf 125357748158536) (lf 286739) (lf 286739)) (lf 8486322024707295297670) (lf 15906611405) (lf 8523833451)) (node (lf 918828892453707908) (lf 16040468655) (lf 68725987057755) (lf 3244351)) (node (lf 7896026205551489900678) (lf 12550750362) (lf 6778806307) (lf 85772107743256)) (node (lf 106113677910169) (lf 55531042086981) (lf 68726792478765) (lf 138550008840236))) (node (node (node (lf 306264566675865605) (lf 17046683727) (lf 306264566675865605) (lf 306264566675865605)) (lf 128105521160329) (lf 5436416017) (lf 572024230804963390)) (node (lf 2951695242168969035784) (lf 106114751766697) (lf 121510733455517) (lf 3342673)) (node (lf 10404368998033204142098) (lf 69823216672815) (lf 4353927054535982596166) (lf 138548666662936)) (node (lf 2886000675) (lf 1630279) (lf 1135037413930598572) (lf 12886425658))) (node (node (node (lf 1122439) (lf 139653010145376) (lf 1122439) (lf 1122439)) (lf 129205167055019) (lf 120960574849172) (lf 1157564759124213952)) (node (lf 10403111059) (lf 4026941476) (lf 9298154428528259072156) (lf 10469212167)) (node (lf 121506840682651) (lf 140200551866543) (lf 860263) (lf 126454307012636)) (node (lf 6778363941) (lf 128107132035209) (lf 1144045712696787118) (lf 1572943))) (node (node (lf 92919001391241) (lf 1062946280693907620) (lf 794709) (lf 3260687)) (node (lf 30238650343447) (lf 106115288719513) (lf 8265145767599913156766) (lf 13422878792)) (node (lf 6375858207) (lf 1153027620231119024) (lf 128108608430249) (lf 126455112319016)) (node (lf 56628540153895) (lf 1925327) (lf 2072789) (lf 14362894422)))) (node (node (node (node (lf 1204357) (lf 14227767375) (lf 1204357) (lf 1204357)) (lf 468400752277372964) (lf 1695823) (lf 68726792364093)) (node (lf 1302673) (lf 12819226791) (lf 68725987057749) (lf 3178821)) (node (lf 84122774184073) (lf 8389107771) (lf 1876069) (lf 102264782405656)) (node (lf 106113677893785) (lf 97926681115943859833552900) (lf 8389501005) (lf 12214362166))) (node (node (node (lf 13221568645) (lf 125358553464916) (lf 13221568645) (lf 13221568645)) (lf 8560118005452542083208) (lf 123709085556881) (lf 140203773386943)) (node (lf 10805715081) (lf 797232803100295312) (lf 123709890928797) (lf 3244383)) (node (lf 102814874558611) (lf 106115691405495) (lf 131407277777095) (lf 100066027552796)) (node (lf 93469629776035) (lf 127008023060679) (lf 7449960551) (lf 12482895930))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 122609976533143) (lf 3195139)) (node (lf 117108525670547) (lf 531458844581576742) (lf 69825498701911) (lf 11543085063)) (node (lf 121506840682637) (lf 7084410014100092207262) (lf 57731273269289) (lf 100066832859176)) (node (lf 125905692565667) (lf 1044949476249747592) (lf 495455339618631728) (lf 15033958496))) (node (node (lf 7379382255801213173892) (lf 1062946280693858444) (lf 696345) (lf 3195163)) (node (lf 47832447049751) (lf 105565532897432) (lf 123710025212113) (lf 14228185172)) (node (lf 10671579287) (lf 1153027619828400288) (lf 7315742763) (lf 102266124582956)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 974951) (lf 15302418532)))) (node (node (node (node (lf 1335431) (lf 15033172047) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 909391) (lf 68726725247036)) (node (lf 1433759) (lf 1450033) (lf 51132995575837) (lf 3342663)) (node (lf 101715094446217) (lf 4094009373) (lf 486445941139456068) (lf 109961363914776)) (node (lf 123708011454621) (lf 117111478853765) (lf 68726792429613) (lf 13893025846))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (lf 10994736874783114616866) (lf 1008921229322190992) (lf 1153061708313116862)) (node (lf 14027071633) (lf 417827) (lf 139103053717709) (lf 3228003)) (node (lf 120409073868947) (lf 106115691372719) (lf 127558852591782) (lf 13087506460)) (node (lf 3020202019) (lf 1646665) (lf 8523735087) (lf 123157785346106))) (node (node (lf 40134926016521) (lf 97318390292621) (lf 14430027926) (lf 3293443)) (node (lf 117108525670533) (lf 105015642742935) (lf 123710025195735) (lf 12482723847)) (node (lf 990879889489084556) (lf 106115691389089) (lf 7047258185) (lf 13087604776)) (node (lf 125905692565637) (lf 745539) (lf 974947) (lf 17047224446))) (node (node (lf 86321394720901) (lf 7449485359) (lf 1794139) (lf 3309863)) (node (lf 118207768879251) (lf 4501284810151336230954) (lf 1153045214564942032) (lf 15301640199)) (node (lf 14966579351) (lf 680003) (lf 16040943787) (lf 109962706092076)) (node (lf 100617059377319) (lf 7315497029) (lf 8523800663) (lf 16913031292)))) (node (node (node (node (lf 873787397950718084) (lf 15435874383) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335497) (lf 1958095) (lf 2089087)) (node (lf 1187857) (lf 11215841098488869093392) (lf 123709890978005) (lf 3260747)) (node (lf 828746454143238280) (lf 1564735) (lf 15906709733) (lf 117657945423896)) (node (lf 123708011454609) (lf 125908377182341) (lf 139104127590573) (lf 125356540198966))) (node (node (node (lf 73735) (lf 139652339056726) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 6107586579) (lf 141304358772929)) (node (lf 1812127763) (lf 3691405331) (lf 9298167940976811344076) (lf 3187075)) (node (lf 1286173) (lf 140200686117023) (lf 7047274597) (lf 116558702215196)) (node (lf 2751766533) (lf 114912455614601) (lf 140203773485231) (lf 139650460008506))) (node (node (lf 92918464454789) (lf 130303739125901) (lf 794711) (lf 3244301)) (node (lf 954848892909928580) (lf 101167352037526) (lf 123710025162911) (lf 548871)) (node (lf 2080595991) (lf 106115288670369) (lf 7047028777) (lf 116559507521576)) (node (lf 1368103) (lf 1679555) (lf 811091) (lf 1597519))) (node (node (lf 95118293049477) (lf 7449600047) (lf 14832853147) (lf 3326251)) (node (lf 118209782145171) (lf 104466155389082) (lf 1153045214564843680) (lf 16912449543)) (node (lf 10625756950164884652056) (lf 1613893) (lf 8389501035) (lf 117659287601196)) (node (lf 127005875298467) (lf 15906513101) (lf 8523849851) (lf 13893173320))))) (node (node (node (node (node (lf 548883) (lf 126457259802696) (lf 548883) (lf 548883)) (lf 1384489) (lf 14832738445) (lf 8523833435)) (node (lf 385041) (lf 11745452199) (lf 68725718605909) (lf 3277119)) (node (lf 7896026205551422750854) (lf 104466155389082) (lf 7181492323) (lf 92369177608216)) (node (lf 123705863954585) (lf 55531042021381) (lf 8389501029) (lf 139649520484396))) (node (node (node (lf 9463472261) (lf 17047347326) (lf 9463472261) (lf 9463472261)) (lf 6789194545579406164104) (lf 6510223377) (lf 572024230268092478)) (node (lf 10805715085) (lf 97318390276241) (lf 139103053766813) (lf 3195229)) (node (lf 87421711769747) (lf 69823216672799) (lf 4353927054535982596134) (lf 139648178307096)) (node (lf 11208532131) (lf 56630687899719) (lf 1067481769849749676) (lf 12482797626))) (node (node (node (lf 1237127) (lf 126459138850916) (lf 1237127) (lf 1237127)) (lf 129205167022243) (lf 1761367) (lf 141304157438144)) (node (lf 84672462880915) (lf 491556) (lf 9298167940976408625308) (lf 10470088732)) (node (lf 86322065875085) (lf 140200551866527) (lf 7047274569) (lf 138548935098396)) (node (lf 6778298373) (lf 1044949476249747652) (lf 7449976881) (lf 1695936))) (node (node (lf 110511187435657) (lf 8707655931444491223180) (lf 6510256153) (lf 3326223)) (node (lf 47832447000599) (lf 101717107875993) (lf 9371954918371161129118) (lf 1695751)) (node (lf 10805829787) (lf 1153027620231119008) (lf 128108474212521) (lf 138549740404776)) (node (lf 56628540137507) (lf 1794243) (lf 1876181) (lf 15033172035)))) (node (node (node (node (lf 1335429) (lf 14228774996) (lf 1335429) (lf 1335429)) (lf 468396903785332744) (lf 663631) (lf 68727664902236)) (node (lf 1433745) (lf 16040452263) (lf 68725987057741) (lf 3227973)) (node (lf 101715094462613) (lf 33539064438813) (lf 59930162520101) (lf 12886147096)) (node (lf 123705863938201) (lf 117111747322053) (lf 8389500973) (lf 13087719478))) (node (node (node (lf 10000375941) (lf 126458065109076) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123400) (lf 123709085524113) (lf 140754603065566)) (node (lf 11879456905) (lf 864788446912512144) (lf 139103322218701) (lf 3277151)) (node (lf 120407060603027) (lf 106115691405487) (lf 130857454854342) (lf 102265050841116)) (node (lf 1351717) (lf 7896134315035445444742) (lf 8523735147) (lf 13893058618))) (node (node (node (lf 22541129293829) (lf 139653412798566) (lf 22541129293829) (lf 22541129293829)) (lf 33538393350181) (lf 14899929286) (lf 3227907)) (node (lf 86321931657349) (lf 531458844581576726) (lf 69825498701855) (lf 11543830572)) (node (lf 121506572181645) (lf 9371810785588483047582) (lf 860261) (lf 102265856147496)) (node (lf 95119098552453) (lf 1044949476249731208) (lf 60480119504944) (lf 15302393956))) (node (node (lf 7379454313395251101828) (lf 1433647) (lf 794697) (lf 3244321)) (node (lf 84023517438318590189256710) (lf 101717040758936) (lf 141302345490653) (lf 14362402902)) (node (lf 12819095707) (lf 1597507) (lf 4501501009324950700074) (lf 12886310956)) (node (lf 88859811120685952352403462) (lf 1679437) (lf 974935) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 15034081376) (lf 1335443) (lf 1335443)) (lf 92919941079177) (lf 1712335) (lf 17249050861)) (node (lf 1695903) (lf 3288719401) (lf 68725718556701) (lf 3162443)) (node (lf 6789122479188201341064) (lf 8389107757) (lf 486445941139456036) (lf 10201194520)) (node (lf 106113677861009) (lf 125907571875973) (lf 68726792233005) (lf 116560447045686))) (node (node (node (lf 13221666949) (lf 125358687682646) (lf 13221666949) (lf 13221666949)) (lf 96218878664867) (lf 5839167571) (lf 140203706269886)) (node (lf 14027202705) (lf 417811) (lf 121510330736797) (lf 3285391)) (node (lf 981871590655615122) (lf 106115691372703) (lf 1071984270166769830) (lf 109961632350236)) (node (lf 6778298403) (lf 44535120453641) (lf 69826438324327) (lf 125356808634426))) (node (node (lf 40134926082057) (lf 130304007577771) (lf 122060220711062) (lf 3326211)) (node (lf 702645114753925252) (lf 855785096552431766) (lf 140202833862875) (lf 12483354682)) (node (lf 990878240020267148) (lf 141300197744825) (lf 7047258153) (lf 109962437656616)) (node (lf 1026915284316102818) (lf 876635) (lf 974899) (lf 13422362691))) (node (node (lf 95117487743109) (lf 3154468903) (lf 6376104027) (lf 3326247)) (node (lf 100615985504407) (lf 4501284810151336230938) (lf 1013431976714698912) (lf 15301927012)) (node (lf 14966841503) (lf 811075) (lf 130857723322538) (lf 11543371820)) (node (lf 127005338443943) (lf 7315628109) (lf 8523800631) (lf 17046683715)))) (node (node (node (node (lf 1089541) (lf 15436734566) (lf 1089541) (lf 1089541)) (lf 97318121808009) (lf 1712209) (lf 69826438225983)) (node (lf 3288473609) (lf 97318524526761) (lf 139103322218715) (lf 3293515)) (node (lf 828750302635278472) (lf 69823216705591) (lf 15369543845) (lf 123155503644696)) (node (lf 8264866511433774596240) (lf 7822338331541218279556) (lf 130307497500845) (lf 126456051843126))) (node (node (node (lf 188423) (lf 125359358771296) (lf 188423) (lf 188423)) (lf 129204227498147) (lf 1744981) (lf 141304224555201)) (node (lf 369322658980085779) (lf 4026941476) (lf 8265136760400524181660) (lf 3219847)) (node (lf 51131384569883) (lf 105015911309487) (lf 7047274597) (lf 117658213859356)) (node (lf 6778331173) (lf 128107132035269) (lf 140203773452463) (lf 1572931))) (node (node (lf 92919001325701) (lf 130304007577741) (lf 712777) (lf 3162383)) (node (lf 954848893111279748) (lf 855785096552431766) (lf 140202833862815) (lf 1597447)) (node (lf 6375596059) (lf 141300197695665) (lf 7047028777) (lf 117659019165736)) (node (lf 30239321546787) (lf 1794253) (lf 811059) (lf 1695939))) (node (node (lf 112711552966797) (lf 11879702699) (lf 14967070875) (lf 3178801)) (node (lf 118209782210711) (lf 12752216234) (lf 1153045214430625952) (lf 16912539772)) (node (lf 88521357631641) (lf 55530505183301) (lf 7315742765) (lf 123156845821996)) (node (lf 127005875364007) (lf 14832738501) (lf 8389615723) (lf 116561655005256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138551887888456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 15906480269) (lf 8523833403)) (node (lf 9961593105864873607174) (lf 12819226795) (lf 51133398294557) (lf 3309887)) (node (lf 1253401) (lf 4094124077) (lf 6913024035) (lf 94568200896536)) (node (lf 123708011454623) (lf 97926090784102505085681668) (lf 7315693645) (lf 102266795671606))) (node (node (node (lf 10000343173) (lf 117661971955796) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123428) (lf 101553310987325458780586000) (lf 572022031244836926)) (node (lf 11879456909) (lf 106114751766673) (lf 123709890928845) (lf 3277149)) (node (lf 102815008792731) (lf 11732412989545260630046) (lf 4353900032388126785574) (lf 92369446043676)) (node (lf 11476967587) (lf 98530627489893313900199942) (lf 1135037413527748780) (lf 13087752250))) (node (node (node (lf 1368199) (lf 138553766936676) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 6376054807) (lf 3162371)) (node (lf 86321931657363) (lf 1499191) (lf 1826911) (lf 11274616839)) (node (lf 121506572230805) (lf 140200551833775) (lf 7047274537) (lf 139648446742556)) (node (lf 95119098552483) (lf 936859236700815496) (lf 60480388137040) (lf 14228652116))) (node (node (lf 110512261177481) (lf 1062946280693907596) (lf 696393) (lf 3211543)) (node (lf 30238650327059) (lf 106115288604825) (lf 9371950412022486253726) (lf 1695879)) (node (lf 10805829783) (lf 1153027620231053472) (lf 128108541542600) (lf 139649252048936)) (node (lf 56628540203047) (lf 1925315) (lf 16913301716) (lf 15033983072)))) (node (node (node (node (lf 1597573) (lf 14362001487) (lf 1597573) (lf 1597573)) (lf 468400752277372936) (lf 647239) (lf 68727664902204)) (node (lf 1302663) (lf 16040583343) (lf 68725987057693) (lf 3211591)) (node (lf 88520954929289) (lf 68723570860077) (lf 55531981545509) (lf 10201096216)) (node (lf 106113677893777) (lf 125907840344261) (lf 7315497005) (lf 109963377180726))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034107016) (lf 1008921229322191048) (lf 140754603065534)) (node (lf 14026940553) (lf 450611) (lf 123709890863261) (lf 3318163)) (node (lf 120409073885339) (lf 106115691405471) (lf 130857454854310) (lf 12886179868)) (node (lf 2751766563) (lf 8486430125394151096454) (lf 8523735143) (lf 116560715481146))) (node (node (node (lf 22541666164741) (lf 139654889193596) (lf 22541666164741) (lf 22541666164741)) (lf 59927477723173) (lf 122060220711062) (lf 3252619)) (node (lf 117108525703317) (lf 531454995955236886) (lf 69825364451415) (lf 12214255623)) (node (lf 720662262378037388) (lf 9371806279240076607646) (lf 7047258185) (lf 12886278184)) (node (lf 125905692598437) (lf 630851) (lf 59380607877168) (lf 15436611686))) (node (node (lf 1155085) (lf 3288719399) (lf 794649) (lf 3211559)) (node (lf 87421443301523) (lf 105565532782744) (lf 123710025212065) (lf 15033171975)) (node (lf 14966579355) (lf 565315) (lf 16040960235) (lf 11543273516)) (node (lf 100616656707747) (lf 7315529805) (lf 974903) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 15301640271) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 1695943) (lf 16980484317)) (node (lf 1695919) (lf 3288703017) (lf 68725718491165) (lf 3195211)) (node (lf 720660063086346376) (lf 8389107741) (lf 468429893160960036) (lf 13892780056)) (node (lf 123705863905425) (lf 117111747289221) (lf 130307900350637) (lf 117659958689846))) (node (node (node (lf 13221798021) (lf 126458199326806) (lf 13221798021) (lf 13221798021)) (lf 102816082665643) (lf 6107603027) (lf 141304359002337)) (node (lf 7674638256168252833928) (lf 3959873587) (lf 139103053717661) (lf 3342703)) (node (lf 981886983952629915) (lf 140200686117047) (lf 130857387475110) (lf 10469629980)) (node (lf 3020234789) (lf 44535120437257) (lf 110621361574202983892762670) (lf 126456320278586))) (node (node (lf 79791760533807327459983364) (lf 95119232770189) (lf 122060220711062) (lf 3350935)) (node (lf 954848893111279762) (lf 104465954168998) (lf 123710025195679) (lf 1572871)) (node (lf 990879889489035404) (lf 141300197744817) (lf 860233) (lf 11274936360)) (node (lf 1026913085091496068) (lf 12175328519692063703106) (lf 1007715) (lf 13423370312))) (node (node (lf 95118293082253) (lf 4228243495) (lf 6241869907) (lf 3195179)) (node (lf 118208171548823) (lf 4501284809600976371738) (lf 1153045214564941984) (lf 15435874311)) (node (lf 8191210140627843104918) (lf 1614019) (lf 1941613) (lf 13892943916)) (node (lf 127005875314855) (lf 14027432133) (lf 7986798647) (lf 17047249022)))) (node (node (node (node (lf 2483101701) (lf 16912449615) (lf 2483101701) (lf 2483101701)) (lf 128104984289445) (lf 6510223437) (lf 572024230805094494)) (node (lf 5435957257) (lf 106114751783085) (lf 123709890977949) (lf 3342667)) (node (lf 828750302635262088) (lf 69823216705583) (lf 1062977070777794724) (lf 125354526933016)) (node (lf 2617548835) (lf 8412634141899923931268) (lf 139104127393965) (lf 138550679928886))) (node (node (node (lf 319495) (lf 126458870415456) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 50583239802948) (lf 141304291885280)) (node (lf 10134659219) (lf 491570) (lf 9298167940976811344028) (lf 10200743943)) (node (lf 88521223397525) (lf 105015911309471) (lf 57731273498697) (lf 123155772080156)) (node (lf 55528088969221) (lf 114912455598217) (lf 1144045712696983758) (lf 1597632))) (node (node (lf 110511187370117) (lf 130303739076749) (lf 712729) (lf 3211535)) (node (lf 1237015) (lf 104465886920854) (lf 140202699612375) (lf 1597575)) (node (lf 4228112407) (lf 141300197630113) (lf 128108608659657) (lf 123156577386536)) (node (lf 30239724216359) (lf 1925325) (lf 549504032302579762) (lf 14227767363))) (node (node (lf 918820095555379332) (lf 11879702695) (lf 122060556427418) (lf 3326257)) (node (lf 6715326495144419672198) (lf 12752216218) (lf 6913040483) (lf 17046683655)) (node (lf 106113677910173) (lf 55531042054213) (lf 68726792478821) (lf 125355869110316)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 8389615707) (lf 117661166649416))))))
set_option maxRecDepth 524288 in
private def p2477452 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x278c4db876d13d227ac3e689ed837a22ba4f5c4030aee1f143df84810b2e0fac24f872f062e184a4f4c9b713d21db24efc78913be26dc3b689e313d3120445f87a3055e1f143df82bf115e0c5c0d6872f095e127c1f5823f04d205260a4830293cf0c6c17e49e581e611424efc9b70eda1f143df84810aee100c4ef87cd0b2e0fac30983170e5e127c4f1c4630f95277e2018577136e1db436c87c5090210f4304850b0b420fa442f856f097613a445f860d0f4617ec3e9845908d61f2438684d911b218d43168343068a13c404c82a513bd27862bb851e93bf01dc4d949dd839e147a4edc0f908a1233616c82d701ea23324ecc1f305ad275e0c58199097d275601980da93a70c6c4e8c5a90c41273e0b8809892af11e422643fd8bd2255a1e2c3fd07f20f1222ac3ab0a5a1154443c5a9110d22761b2836b02e222724e6c335066602624dcc63b09b213ec21689b89397070c0db876093930abc43b49c78ea6220c39349c586ee0de41e249c3836e25e24e0c2a9113926fe1a38349013126f621684fa937703e408e49b991a618c24dbc481136126d622c84fb0832136426e86ed013126ce03180b690bf0f7c42f49b1862a26a24d7c3db07ca12ea4d6c4210b9d26ae0fa85bd0a5d131618a891110ed12fe26283dd097d26a62c68612934f175415f49a58bf618424d1c0450092115a4d0c6d50131267e06f84c708a126762b982469337071c4ccc23b04c1265e11d81aa932b06b4457499380ce08b24c8c911057d263e2fd86228d7701dc0c481568c8f1aec32380068d1b1ae4346498d80d208b2455c2e11155262e15183629313123c3084987837a15441084985855e0b3a4c1c309057d229e16d82d90516229a45fc30b117d2606034818b023e23444bfc0cd018e006a4bec069079125d6025897492f70eac2964979855e24ea434c0e301c221a24bbc30b10d925d60ed820e8bf303942fc82cc92e7049c17d4971854e0a7c04c465d85361974043496f8cbe021a4b6c4ff0a4525ae060813892d305bc09c496783ee0b5a4adc53d12b5259607d82da92c717bc3d049618d320f5a4afc0f908a5153e1bf854f0a312576025821092b713fc2c4851492b303e416c49578bd621324aac0f905ca0b624a9c1ad058125461498360929f062c30c840702ad253608782248d4f07bc16b469b8d4e19461eb86510d35252e03e826a9293175c28a4947860e0ac443b494581f20b6a4a1c3ab0abe14ca4a0c5f703c60b2a49fc03d007e0b3a49ec54103c6082a0ecc32b05fd07560ea800d03b124ee18a82bc9273100c2b883ea926f065415482e706d11a1633186b50d0924d62c2860e926702c404c493183a6072c00d492f81ee1142494c73f125224bc39e83ab0a721ce4362854d0ab21d04393853303ea179439d846b0e0601a41e5842d0132136c226492f88b21cec2a685e50e8124b607a8098925706b415e49298a861d0a493c05f07260f2234ac0b105060262324c6490d2a0f5a492c0f91185248e2d784cb0c49248627f8514923f0ec42b183ac923b0bfc23e86348c5317ec30742c385620c2c16146278c52170a312c6270ba2189248dc5d50bb2188a48cc0771219245e15188ea922b17d418e82cc917b066445e49138aee099a488c5d90c21243e26d8098921b23fc04c8127067e0bfa47fc23711fd23b611b88ec921716bc2e3490985620b02483c3ab08ad241609580c4920708ec17d49018d2e0f5a47fc33d05f923f626e863091f7049c0bb48f98f0e0c1c3b448f786860d1404c48f58c6e23ce26c863091e30c743e948ef85fe23b6093809891d7071c11248e984760c0a34fc18d022d195e32b869e91cf0ac418482c2915b0cb445648e5846e0cb417e48e3915e1e1a470c4cb0c45232e17f830302d2232a46fc29d013123761a082d891b708dc1a182fc91b3062c0c687ca91af10a427e48d58c720d94469c33906760262468c22d034a08ba467c32b05b123360f9809891970a1c04c48c9915e1d2a463c34905b123160fb822a91870eac22948c18bf6164c30748bf8c02184245ec63d06d522ee0f782da917322bc3c448b7866e18ba45ac01b11670ddc1bc83c891631e54457c2af058101fe1308263080e01fa456c32f013122ae0f988a491530a04453c1690131229619982d491470a840f9822c9143105420b83ca913f17943bc489d8542026244dc33105fd19de27f853d0a2d0e861e583c907ee0e82335c3ab0a65199e33386bd0cd519be11986770cdd2266064811a8cef1af433b47e18fc2006a44bc7a70daa006a44ac6370f95224e3e68199107922460cc811c911f05bc09a488d863a188a2d8c5b10b560bd604383d70cbe1af434b412182420bd2445c5610a5d22260b580c301fd221e263861e910b05b423f4883895e127c1f5488188be1ffa43fc5770c1d21f624a861090f717dc29285dd059d21e603b826a8ccb021c32b866490ef06dc15e487583860af2077c0ef018921ce0d4820290e3061c0cd809890df06f415e486d85620afa435c26b04ce069c1244869800e021c32586bd0cbd193e003864f0c99219e15882bc90cb0abc15f4863800e0f5c32688618d721a6242fc3e9098519f6300860e8cbb197435d867c90bb0be4133485b8322060404c485983260d9a42bc3e7003521560f385b10a49214e413845b105121462a685431089) (q (ReplayFast.packedGroup 6 0xb32518c33105f928be29b881c944b220c11f814904cd284e23387c0941705c411149fb8746114a481c36106d60cc431f48018c3618fa1ddc4530dd9088e2338463100105c64db89df120605c41dd8223135f11ac38343bb8baa17bc1dd8a3303261caa111c22312ff11ac38482af08d628cc3814223844611ac3844223844625fc24084eb087a26bc4dac2a7053e064c04c88ad024e0c0411f82531106053c00b800f01b1088e111897f88d61b02111c1930902088c176836b06c218ec27589b512fe27d6046808b069d26d624088ad00ee11ac39287110bf6220c11f8a1304cd088e240843d0c1213ac11189ae92ff0c6c469897e935f11ac45f870a92ff0abc16688bf01be1c2c3dd85f90bf61ec431088c30b5e1eda275c46b0e2d088e24f819309d622b442c836109e228ac1bb8379138a088c1e344eb885a019c4fd4171887a18244eb83bb02e21da415784eb14661ca2275c2af0eee1dc4304843d13ae120444184eb052625fc3a48559117e1dac4d781e30f0226d42fd87850c760cc44dcc5b90c5d26d630685850efe285c47e49af859e0b2c10780df0636012c4d7497f8eee1b3415082a905ce01a404c889101ee23f2275c609087a275c24088bf0ed613ac2fd87850d3f18ec4fc44eb8902182421e89d7055e13ac3a4860d0b0a1dfc34f88fd88b21dea34fca17059e0b2c06f831b06ce13b422844eb85ce01a444880df06c20c6c16641718c1210f44eb8171077717bc4ff89630da21e4c4dc41718d3e0a9c0b888fd0c1210f424089d705460eec14f84eb12fe28c2275c63b136a13ac318497f855e116451a8a330dbe1b1404c46df8e7a13a426d872712521cf407b86de91fb0d444c08a248dbf28bc22741718902182421e89d70d3e0a8c1dd82a7053e05c450d8459146e116424088bf0e9a1b543d887bb0ab2026407b84db089e0e8c1d588a10f6d0eee3c98759138e0abc31d88250bf618342c288190776116440843bb882e106422780df059e076c0f18943103905c634f82a3053e0a9c0b88609087a275c08383bb013225fc1bc84590fc603dc26d844e878718ec47e43bb82761b7c4fa41718c1210f44eb848106360d5c1a88981138e22b404c88d3143605d40b884fb11220eec1e182af090222fc50587bb059617ec31081db0b5214c24e3c419082a13ea4c0c0450086224234fc9810d3e271a51bc8bf0daa26e43d849c78c1210f44eb848106c20d9c173863b09e213b44e38a318e5628343d049c788b2182421e8a2910be0abc51a85fb055e13a424086110c1a0c5c2c28929138e1cf45188740946b1d1c519c317057d28c6517844f01be044416783cb03c6157c3a14a2f87460eac3a188a183c616bc294469f91421a7a4fac9f51106051c11f83008d3f182421e89d713020d8442c84ed0c76120434f8a1a942b0c2c4d2469f88b20b9c24088bf0d3e1eec0a685fb142a22ba34fc2af117e1eec3a687b10bf618342c287b50d3e0444228469f8d3e037c16781db03c61edc4a18a2d88b21ec2450c609087a275c4c0885909e20d8417384ed0c76120422c8a2d1456105c3c98759104a204415785fb0c1a161440c844f022204344504a2d86ee0de43f183c70222113a450c69f1142037c2af82cf03c62072515c9eb11052606304843d13ae28744c08a2500220114004804301b6045a512c609087a28a442f88d3115a27de24088bf13ee1eec506c31713492606083813b095e127c4c086df0dce1b444fa83eb029a22bc0d6826b0ae209824c0c609087a28742408a0d1436116424082af063622fc3d687a70f62234c3dd85fb0c1a16143da89811416250c0ed82ca93030b9c2b28980941b182450e89d709020cc445688250f2617ec1578a250c1a05342bb8a0d058128a61ec83e10985289e1dd8530944b0c6c20c84150f2613ec15782cd06aa288606f8118943b275c2168065016e27ec03b807508f213ec1aa8891023e02fc06d4903942226dc48184630ef926be4d78116942f076c0f189430f0126be0a382fe9207182421e89df13ae285c50e8903053e26ba50fc97f013126be304843d140226bc25f848108c61bc404c8a2112ff049c180823b04a625fc0a74903943e240a511c29505321ad619486858d0a021a331c6b50cc5286e45f87869207182421e89df142e28744eb89030902286a510c8bf0f65287650b8609087a12fc4eb82a700ca01dc05b836107f212ec23d8479029e04342288832942f0c6c50b8a1d143f118c3784a1d8c1210f45008481115a286e45f8a1988c61eca50bc609087a12fc4eb89af01120234153806500ee02dc1fc84bb08f6053c06380cd0036285c23188330f321d7c15788af035a06f4130883d128206a44a1883e942f0b9c0e388d1122e09842b18872942b18340d6857704d5284e2bb860c92c717a44b14a1188c611ac38e4a07837a1dfa481c9af097e281c0638147019a240c00d4a079406281c507c403097528360d6826a941722fc3c3874d0f6e282615789409067118c22c8832940f280425f8a03097610140a78a0591da099a501c47b05fd28061ec83e1097527fe2f685ef0f2d27f618d898f0e0222b43dd49fb816e101403b84c293f30cc41b349f78f4e220c39649f5808a010c362869f0d8127ce09d84c293e30b9c1b549e9855e21ba4efc78913be27a43a749ef8f4627ae11f82fc93d3) (ReplayFast.packedGroup 6 0x9d4046808b00ee1aec1a78153018e04e423e8463148218ec27b42758c1222b403b86bb04ea054c06380cd10ba15dc4a9807704ea232403b8275035a0bcc160878d0bba24c42ac85150f3523260d688c892a726cc4cd81cf07f6006c1f385a08343296c502895303421b643e2867b01622432454c0b1115128165028a5a943b122c3084a058cf61efc0d08a1d13d61f140a486d912a6293c0a9812f07d604ac0ab843d140a036401a890d016a102412a82fc940b1b644a981490f7e28745278a04943b19ec0d081490c122872528c5dd0a29254e4a9835a947303ec16c42fb93d6266452e807d04ae0fac09782fa933328e44cc8a5094c301dc13a8a5d82ae054c019812b01b1254e33d89530342297452d4a5f892a264252ec6d90f8a0624486495392a6296e3978a55892a287a50ec4630f961b643e28341067a0cfc3208a1d0131254e36c87c50f7e052452a81a10db21f143df8149067a0cfc04c807712a61aec13a8577018e06b449887cd0a9a296628a8a578bba0b0252ac0ef14a7266450241a18f1206840b8872e834306841ad4a5191da055c0a98261025e04ac2b880d907d6009c51dc3fb016d28e6131826b047601ec00d835f82560bfa1adc46b0e1906863c481a114720d6c527835f1475293e12982fc94771b643df8149140b28140ab435b86b628e651487a29457037c0ed82ce94530c2c4324a1d88ce13f421687c086b71b643e2835b031205f450ac099046e0bf2502c0c7019a006c4dbc23b05f903be0778953136e095c17e49b7940a054a4a9c0770d76099c06380cd14710d6e15786d90f8a1efc0a4835b12a626d21adc6d90f7e05241ad49b581de23b44ccc25b05f923b60a988ed04c10d6e03b86bb018e0334457801b035a2662077c26b00ee09ac131807b046e08ec04c801b024e031c07741a183421e240a4835b0cf725dc3d14643847a06aa2b5c48b117d0d6e14086d90f8a1efc1ad809900ee02c415281530e9e04bc17c88af035a06f413487cd09db16742cb83ea86b705a40b6815304a60c0a0d0c1a114761e241ad86d90f8a1824276818d031223dc32144ed89da1e220d0c789063617bc3e187bd04961214248856b0f460abc0d0456b8f12122c46c84ed86b61b643e281490c120bcc47b864086b70d6c1afc46311b10d6e18d85ef02920d6c4f141a183420b2a1adc45909ee1f2426384d9131e1f4a179c077132a09d60a9823385f209820d0c60106160bcc15e860f034209d42b5823307ae195c33d4149936e05241ad876d06be1ca4261c317090226421afc9af09da130c1ae835f090222fc3b581d9028e116408c80f90ef5130e26189ae9107131c22644c38902130c21e860913ae0b8c1b0485f917e1daa276c9af0902130c21e860913ae0b8c1b244c3866e0cac3c28a150ed50d6e0a4848109da220c50e885f136a1204304843d097e0a7c1538a2b14520d6c261835d149e243c524435b830e0d6c5274a4988b211ac38d490f81fa0b62261c609087a12fc514885f053e0a9c4da84811456280c26183f908b211ac27d871b0d82243a4dac43d0c12217c14f89d709020a9c5158a2905c626d4524809894970b8c16c4a2588f218c24fbc403080a099a42fc85f0bf627dc240846b0e060c5c308485f8902217c50eca1b1321217e42f8609087a28a425f84811406130c201840504ce08dc500887106ce18ec50f87469403011402382de93ef182421e89d705c6217c1b049b580220114004804301b6045242fc32b066e182421e8a2910be27dc25f48cd85ca2332441c4ed0902287c39744ed829228044418a2509da13ac20b841908b2204449cc0f9089d13b62408939053e0a9c51584ed05c62872276c481032624e414f82a7145610f41b284ed149e023c52589b513dd293e04c8a4d808a011c16a4a4b81ea05dc0a3811894570cac19a88bf13431eb44d049398326120449c836105c613ac45f8a1d88d61c2c3888a2a9273120445f832b127227be235870a92730cac3d686d5139a10f43048a1d08ce1ea2441ca010f8a1efc44189ef0f8a280449c82810f7e220c0a48481149601dc51d86d90f7e08fc1a083030fa604ac51e85770b0a09a449887cc94971b643e281490902026419f8a3a948701a408f493994021f143df8883127227be4f78a25890222fa49cca0102921f143df86d9093e12045128577127228f43e98341137e1e8c03b82b1061624ac1304a3d8bf61832512c7c50f7e12045128a3a940305244f18a3d0902290c153829f0c1210f45008099139a2844524c2e3148f03d416c4a458e0a06f438f4a3d93c605242408a3d1487290c45f86d49487011c022832b05bd28f64f18609087a280451e8148948325dc3d94a3f86160afa51ec4631066284411180f911b20b8c1b0811d00ca273251dc8bf0f4528e611d801a946f1ca40b8c31710c905260b889b70292119c3b94a1b862e0c2c3964a0b826a0bfa0a4c14902e2119c235871293bf037c22b4149941605c424089df146e1e3c50d8609087a275c24081490e56287e18b899082931e4c368878d143e1e4c3c68883047e052451282610aee165c0d6854f0f3528de4ef8a0b02e212042338a37117e1ea251bc467055e182421e89d7146e28cc39a4a3788ce1f5c37187fb146e287e14f82a7115a287a51bc4670ff61f5c441823f029226541304a219442))) (q (ReplayFast.packedGroup 6 0x142635c85088ce31ae433846698d7219a2348c6b90d21198635e890089db1af427646538d7a1a92284c6b30a110f5e34e83d6810f198404340078ca6001a32ac655000d11562af845487870cc41e1489d808a2272434c03d10d10e8645983a0914712e44a748558bee2152444c56113b921ce29e892090d70de448f4861856e2452429c2e1114507b601f81ec83d300fc0f441eb807e07aa284c3750a110e261b783888b6f104c2db44d1882213421c5c36f07150e1e1b7838680af00ec02b43a980820ea21d3c041074d109e206842681db00f40764833868218d234ac41b0d290e761bb839c80db010c036406b808601aa218c415086110ce20a8432885f10542174101808a0402082c045020903fe02280fe8207011408147db850a21ca100c0470401170620d85c083ff011c0ff4203808e080a3d3c83310a5139620c84e4873f0ddc1cf45bf883616fa2e1c41b0b85139e20c84e689c7106427143b186f20ec21d6c37907590ebe1bc83ae8c9b0a244ce40ef808a2222011c02301de193236fc5af0dbb13fc29246bb866e1a1631d83688cbf18ec26c84f68c9b286c52f823592ee1cb20d0c317092a2692077c02301de295439c40ef8342008c077823506560d9c2358a110e0618ec18b8495134a1c9211ac0ef004625fa077c1a101de0b8c195836081df008c0d081490d0a08d42fd80ef0e560c5c43e4239875625f2077c45908c6119c1578a330e6a1cfc39e89290d761c9c36f85fb055e28cc0778733115e0afc0d682390c1a15dc1358263046e08fc04c842d00f213d426983ea84730abc39b87310d8617ec24284910c161934191865f083a1b742d685af04711b7630f84c709e9193615785fb0c4225042d682398c9a218411c46bb855e0b9c1b0831b115a0b2c031869983b61a5e4ca82248cc7198c04346858baa17bc519872a846b06840118463046a27e431d873f04eb05c43cc42358f420abc51a4023804613ac011823504e9195e15a82b30376193a325c6210b920a543254239890a08e2326c6b30c9a0b040dd81af037a001c28484390bbd192e30f85c902c60a6417dc685064d08d611a80230342052421e832b05f6005c00780d91232055a11ac02309d608d401182748c4f07d4148451b81ca1ec2276c64b000d09d623589770e1508d601181a1029210f411a836105da09d43c6899914ba07340e38257003604ac1804275887a05240d08023046a09d400b800f01b2055c0a880770d2d0f9e050865c86db016c1124275932a266211aca611159008e0d08149004608d43c982e306c20cac136c9770f5908d611a8a290f5908d620a841909ea08d211cc49107ad08d615785ef0832106c304890305ce1d6411a83670c6a18fa11ac417083604e618d82cb128201be0ed8a2e804706840a4860900460b8c1b5836106360cdc1958333066a273403b86bb02a6031c066813907ba0fa41f2886b003615dc31385a1126209840d4806f07fa29a43dd87b70bf6044e2d7862080df146c297402383420524011836706c20b9c11c863b00de044c4bb878682270db4089412d83c60832089c977022504961ba85de822709d413688af0f4e06b40de826b1296098c3da807b024a0544063810d003608d411e809902260faa092c125025a02621b6c9630aee0f9c1b68a690f4d0f9e3d087870bf6299a1b6c57708b20db453482af0aee1e9436987ab0e9a1ec42ac88af147a06f424284910f6a03bc27684d309ea10742e782950cbd0db653487ba84eb28a43a6411389ae05da077c325059a05844c7406f822603bc3c6826d00de22ba136c077132a09aa089c46702261a64233857712c61824157865707b60f9c1b686dd0fb61fdc3a987d70b4217ec2ac8a3d090a124445781ad11da096c1808127013209b413a83250cbe107427a89c5098e157c30f85af0fdd044e089842d0fae294a34cc78d14a5197e2e385cf0b5a0a6417a4657932a26d211cc65711c50496094812507d6006c498823d04c504b611c823507d604b400d411380ee1aec08980b68caf008c0a4865f0cae03ba34bc1271429197e529865788c61f9a179c48b0c1909d6165862103b616a4148406f835a098c11b88ee804706840a48a6312ee09d417988d30cae008c464807d12c60c6c3c387bb0e9a0abc2fd82cb059a25044fe862103b6037c3db84c70b5222bc0de87b509ee0d5452d88910abe289c27a402389d2195c17988d312c609d418d86090aee29a43c387bb0f4a1b4c3d5874d055e17ec527806f0ab228f4242849105960b344a089fd0c42077c0ee81610b5a0f5c34c86970d721af432686b30cbe1aa404384d1053210d407485cf0bbe001c04f8509070a06ec0114a698c02299e185860e94c705240d0827511c7118c3cc8a290f65195e13a82f311a60b9c1b58a050cae1824527807b00fa258c18d88e3013205d40b68151018e298c4bb87a714ce006c0ed891691c70a1c13181ad12ee238a32bc609149e01f42bb825f12c60c6c32b809902ea298c11281db12ee299e3c38a65855e0b2a531c06914b710c427a4657840a258c18d826d12ee1e1c3dd87a50da61eac15788af059617ec3108a3d033e16b42d78485092207ac1eb86570ce9293e0a98157119205b4060834f02720a1c1ee83e907ca098449885a0940b182431f495389d218fa464c15304ce05b4143834e85e7) (q (ReplayFast.packedGroup 6 0x2b9e2ec860e8d172bb43d1868b117a1dac556c31303860b1245ec2e7054622f2345c68b0e161d340de82c5062e2bac3dc468b8e9a06f434587b912bb0c5c162468b8d161ea42338afa91af178c3dc46d586f6295c28b468b837a1b543d988d715cd191e323868b070d235e24788d68dab1e8c36a863d0c761ee43dd858510df0c5c31446d58f4606f42aa87ad0daa21bc24088d70f7212a43d78459115e1ec43c38aad01f20b8c149895d1121235e18b8911057921be3d18199037a155427e88d7085a2bfc3dc83170b0a21bc28a4aff8f46066427b81bd15fe2c0e0de82c4960316243b54aff8f5a1b5418986190ed616644ce84d712e22684457836706661e1a57ec5bd067218ba57dc5e30f5d231617288c487730b9407a811c87530ee422e83a890df17744374af9857a177428b4af7836a193a57ac1bd0a312bce0c7817f01312bc64a18aa912f5027604e809f0b9d2bbe0c589f095db1c2c575c5e308d61eba574c33706ca0d8c56a869495cf1ee42f18a2588c61eba06ec479144a03743164ae59282078c2ee85248b0717f42c1860e95c70abc2fc40ff82e603fa4fdc2cf0a4e037c4fd4ae18bea14cc0ed8a6495bf120c56ec5ff0c212b6e308860f07ea120c4b04ad98bae144a56bca51057924862c281bd12412b560b382d895a715fc4b04ad18aa206f41054acf8af617f43074657858a195c15f4acd804e00cc1154acb839a01ec13582610ae209224b6c53b0be216bc4b646df8a761b7a564c5d70c192b1e0fd82de958b114c2268173017e03fa561c1130bae148a1d2c3a50a5129c62bc8a70942b16bc08986250c062852560c6050c3d2afe2c485c881bb0ce42e040d781ae002c06e4abd831e2aee154836a9573072c0e98856956f1e1c300879e8d1f13b434783a695670a145594ab5838a0b02559c1a9048d2ac61d3869112c12ab617180f9155a2242557c49b09aa13da52dc5d90c4124b617189cd05ae0b640fe892c8b03160452d4aad85c6066403289cd06d12aae0dc8297127917ce2f984cb0c3d2aa614681fe954f163430745b18b9e1724212841f0b612a96040815690f30a9c43c4a5b8a02296a550c36506d60a9c469427384f209cc105450392c2140c32749ef954227bc3d74aa388720aec2ef4aa192ee2a2254fc31d0c412a7623887fc953716b4310469b8d36126249fc93f0d9d2a5e20684130b8d06c628181b095132a2454b4a99866e23ca54bc75b08d61c12027c04f037e084201cc07b00712a265448a958e462a4e235882e95230cdc16b4a8f866e0b62546c5a90ae92a2e4108019001e005c3b84a8995121ebc15885e1150620aa3dfc80d0f7d2a26235870b0bc22a1438f4a8785260d9a542c2b1150706f41604a81864a0c8c4b74a7f837a29620d8c1b10a29007e105801f041d225644a86390c7a210a44ac8950fa529f620684130b9929ee41186390f8529e62f087cc94ef17844244a758d521342266c4130822187a092c37302490c8630384cd06410c7e303831f0b661882537c75914dd29ce2d4852e94e3161c4b04a6f801e006400b86ae94db131c535c5af0be2187a533c0c101b1298e2bc85010a2929862d685790b910c86190862294bf082c0ed852e8f7f003c3df4a5d86d60d9419a8970938b1f144e24999801e2662503c1b7140d296e0dc851494a715bc2e04a4f8f26006400780170ea5238630388e0948f181c0894a3585061702517c37f0a2d28a62d485c891c317cc47041138be2044a132c0a904c92676007899c82eb05b40ba847e944f15dc30c4a158992133417a49dd80aa156c1084123801e048a4e2c019002e003c39949b58b12153a333c4c70746113a091c01700321a9205dc0bb0246199c076499d8032005c44b49998032005c35e47bf80321efa4bfc6ad09a125f62fa82ca92e716e4296494f907a15543af494b82d6030c082421b83b60b3c06f811704360462498c5b90ae924a611d81c703de06aa48fc32b05c60d84523897092330a8c1738360922b27ac00b490192022052481c71108be1b32480c45b102123be3c784710e1123b639284711011220647688810e2523b622e84710e35238e2368712860b0d0418248c9825e0762459c2b3056a193a435c5e907fa07ec35947f78fb60bfa3f9c34105f91fbe02d80b68fcf0a7c15387e68fd716143b047e7915a25cc04c47e38c26183c24484970bfa25823f0c727037a1d023eec2af05991f6e09983e48faf203411d823f001e1efe00b86ea8f1b1f1411f800f0f8a08ec11f80170e65006e378801a8ee31bf43df47118d821c423a9c6d10f191cce36c87708dd71bac3f046cd8dda1d4a362c6f90e651af636286bc8d731bd435c46b38e021aca357c6c90d5d1a9636686a48d3b1b8c34e46e7882e21aa1bcc04906f11a2602387da8763105c1d843ad882e0eb21d7c417075d0fae37386888753103c1d443a7881e0e9a1d4c37107510e9e1b883a6803300641f5400f801e0faa00bc01707d5006e3f3801a8f7f1fcc00d47118e22006a3c6c78d00351dc63df801a8ea71f8c00d47338fde006a35ec73300351ae63f5801a8d671fdc00d46af8ea6006a352c77100351a763eb801a8d131f7400d43e587ca006a1bcc37900350f6e1ed801a86ef0ddc00d46558d12195233fc6890cfd19d634486748cb31a2432c43d78d5e0f5a003c6af000d) (ReplayFast.packedGroup 6 0xb5c07881db026a082c0c589509733105c20d81a90a6d2e5e20c841b0c692e561f5807b019a055a0ffc1a903fd2e4e20b8419089a24025c8c1b705892e3e18b898897170734016826a951b105c20c845f15192e261958364965317a45948824970b117c4808717138f06644e34b8387c20f8c20c83d9083618042fd899d106620925bec3e107c60f64185899d0f8a0b845974a8d889a20421a6c61b0699266e419879285770aec07082ce92fb0adc4be416182c22072474c63d032612c427c48df8c7218ca0b0c1611173178440c416182c22d0c3bb48b18c722ca21f3c1db16a1058627f85430bd61f14372840b049608ec0e389b7054628c418d832b04c620943c985770b5e0abc16688550c4a17242e3816107cd0a2e0de8844850305243e3425f96fa08ec12f82810c1206ac14585e68d031a0419589b68d0308ec12f801303560a043f382610d0206b400988b08dab1a0400981ab001a005411d825f0fce09845be82810c121b540ab80d9123e06b4458c02311611b564fb84ba8d03004c579832d136d0c664f68798855b267c3114281850208ec12f87f314622df43e88b8304d206b445c428191d22df411d825f0516092c17887d10fa61f3417e8303063605b446f874f1706099c1498281055a02d42a685e90f7a1f0c3e8813b037a298c36a8019151a172431085870bb2181415e86510d020c6236ac4b90daa1022474c01316fa08ec12f828b0fce266c1338b8304c206b442387650aaa2e220d5cb7d0476097c14588e9132e2e145c789b7171606ac0d6855917220cac45782c10f36177447b4b9197121f325c7c23b11d22e2c4cb825f170a004c5be828b0fce2e3c2ac81ab035a1f342c28a58971f004c11d87e7171b178c3e84b8b91d2265c12f8b8500262df411d828b03b6069413082930fce2b443e6425f84be26da4cbc1f1132d2e16009823b170a2df411d828b0ec209840d6854d1713295c47b4b858fce1d3a46fc01313360a9446f48e991d226da47bc26704c215dc0d6851491d3097c2f188e916fa08ec1458b8504c206b447b832b170e22bc3cf8b2d0f352e16474801316fa08ec12f828b0bc61f9c47b48e984be004c4cd82a505022e144744b87915e1e7247bc74f0f9e23dc3e84b81895613d247bc9210f990a2e0e582690b2e2e0212fc23b00262df403e8077003222b447b830302da24341a6828b051e097c2ba4b8582da02625c1c59f0b3200625c0c59d003114ee29d85510a8e211229dc7610a761d8a5bfc5850a3125f618e897c96fb04bc4744b7b865a0c025bcc31b131d2dde0e088b296eb09141814b73825e054a121c32d04860bf25b8c4b50946293a5b7c23704c12db609782fe96d715c417e4073831e01cc0ab49cf80860dac1b28281015a273a5b4c591091a184a5a0c1bb035e193a4cbc1c7132d29ce0ed8a72956304bc23f47f786e22ac2325c0110fed14c620b841b0a61169e24589a48b47168c1ef85a6899b133432545b194fa16c21bec36f06f903761f480dc95cb17dc5724ab188222ac20b5c2e102d52af61708abc9243151c490464786de191a565c00d1595229e5a088a6933315844cc406b85c201aa578c55f15e12d9e158898286db0a941b64b3b8aca2cea435c86b12c5048e3bb8122933b1eb44ce46e780921b9a1d8c04907610ebe02483ae96cb055c0a8807b02561aca5aec825001e2d725b1c1a9040128be23c84e68a7f13fc29f8a2e96c308fc18141058116018c082811c96bf126c253801896bb209400c80170d652d6e2cc8618966301d400580370052094412c82ff016e10240a181348fef04cc00a800b07d21fdc598830296af07dc5ab4b2585522c925acc2930b9d0db60e6836c8cd707dc2b1866a9563132c2648ab0969b084c1b04abd969a2af44e64b578ac214ca5aac31b11c101ae42981f3054201ac0148226875b01241d6406b811a01ac4294b53939a243c04c4b5186560b5a5a7c1f3067a0b5a02dc2a900b608ba5a6c36306ca0a845794b4b83e214ba5a4c12b02a90e065868ada86fb0df41c08862968f0d0431744bd87be12f25a2c02b04492d0e2c481c310e52d06022804705b52cfe18583070f052cd62c686289647030c591416b86560b6416b81f3166a0aa404c816b03b12cf62d785f29677018459cc1d1045d2cde2fd8112897b0fa425e4b3595e60d82599c31d148d2cc61438246965f0cac1b14b2d8b0a21ca595c58514791b7e2f886de9653106c20c862c964f13fc29d8524964b019c1174b2382d60402590c0cf08852c7e0fd82da80db01b408e4b1d8232009c08e4b1b801600540eb4b19844e02b41154b17862e1f424c4c5fb131126660e881c906f214ca499c739133105960b289328a6b158c1d5853485170a1c14581aa962b105c20c8456962706dc3a54b11855e0af2587c1bd056a0b02586c5fd0afe183a2c9c5930386294449d4b0b8b260c540e1854d15ad2c262ed8512960f0abc50cc31310e9235e0fb82da8d17076c112450391ae1a2c50c45018a02140a582c5af0a492b7617382a90542273404c82dd81ea0b7246bc7af15ba235a57fc0f111312bee154836095bb1a2c3d98ad3891e0c5c2c28612943f123c50f49118bf624d2345c6d30f4a1eac34587b9062e25740e28911057d12262448adc92230c5c2ec89111166183c244849715a52bb62c98aeb9276)))) (q (q (ReplayFast.packedGroup 6 0x271e31d85ef0bda17844e0c79f153220e24dfc00f002e0064366499d8bd2266e2f0884e92f3005c0078019003525c62308806924711ac491495183f621224a7c94f1095248e491846f1051253e41f8a1f0e85248e2f2892308de20f44a78416925b16e429b4397872e003a491c5e50bc607ec423491f802e006400786c4922b16e445b45d38bca212220bc5d3082d0e5e25a839691d323a446585ed0f9213642f587cf089a0eac23887c091d31f2c474890d88ca1f1a480c1fb0f9923a63a785e30ba617943e887cd037a155420a48df8726110a46ac0190d39234e2f587ce919b17b43e448cb8bd21f4a45ec0450092114a45ccae9116d22c641484b10e7522b62f0880691530a94275425f9396281c3a440ff81fe1132037c06f04bd1a0603786808dab01bc36a48a780de273a44ec06f138121c60378b5e835701bc0d5416580de059242dc06f15b905ae037816a904b01bc5a9482180de2af240ec06f15e520660378aa0902b01bc496481180de2972007c06f001d005e0378016901b01bc48a47fb80de25c23f3c06f0fcd006603780188fb301bc48f47c580de27323d6c06f11511e4e03789be8eef01bc469475980de227239cc06f13f91c5e03788cc8dcb01bc45346a180de21c2324c06f119514c603788d489d701bc486445780de22b204cc06f0131106e037885a88331e1418a884e882f06f420ac5850a290fae3a583e383f61e6a1f0c07d04c227dc0198156874b1f4418a876c873316741cc439781a60e5c221439983a60e6428f4327962e1cba015c1cd045200ac013844284db02bc05a822c83f7175454141618aa2145204bc391088501be03781fb10422ca42f488250c721f12037c06f0f89025604f85cc80df07ec410806f11622092037c06f063609b420b8097012a106c30d81610f5a0d3c523881d03ee14da0b0c06f02c2204418d832b0f260fac3ee4247862621920b0c06f02c2091c3c9832b0f5a07ec4108419082a23a45b38738848f01bc0b0831b048e0e9438b424783f6208431e89c682c301bc18d84170836205447089230f5a20741958793173e2992037c45709d61eb419383e105fa09b458a881100de14c42b1845d0ff501be0fd882104da01bc04b83e30c920584123464983f6208413688bd17250f8613681fb104201bc1f08097012a0f8c17f80c3026a062c48c82fd048e2e640b0432789d61eb419386490d0f03bc17f464997421c5a275c3270f2607ec410841708320adc46f84eb0e2e17e416689df102113ae193879310ca09b418483070e721ddc267c18b1231115e193879303b6115c26787ac88af0c9c22b82fd0f260abc0ed841708320b3c06f844f03f6208413683e3156622f4480445783b61e4c38b84cf0f5a115c40880e51309115e22b82fe899f07ec41082b711be0b2a22bc417083203bc22b432783f620845cb882504da0b84193881d0b5e133c0ed8b271171133e136840b85c20b5a193c96704d907ee4bb8327104a07ec3e243eb81be2c52193c7c50c12105420c861b064e18fc205819907d620340a484f488171c5c1f5846b10190fae2f2861b0c120c9c31f87c5082a106440c85850c5228f418b84810e72064c27a43d98546008a193c32707b217a43e2826d07d6177415882af0f5a1e4c19582d703b607dc40e854316090fae193814914661ce420583eb0e2d102e19385fb0f8a09b420a8419031613e440a82f30b1a1ddc1518aee87d711ac19343d98f8a09b417384ea864f20341ec854d0bf61f1413683270f2624d42c98b7d05461dda193c58507d620442f485fb0f8a09b43078315062e0c2c3bb87390f5a0a8c57782c7082e106422b80df01de0c9a1f5c445170a1f121ecc5e510310f5e2458990874b03943ee426d80de1d6209cc58b0c2501be5d5826d0f260abc2f78417083604e403782fe84db1f144a8806f03b209b2193c7dd06360bfa042c58b092e184a037c06f010907ee1f183e107b2267420c841b066218d2042c09507c204d405c83d907c624cc5d2899d12a21f64372840b0832106c18b8acf0912021441288330f260abc15e8b410fc6162c4b0408592a218a44d28585092a2e8c40c406f87c60f841ec8ba5133a266c20b841b010a1e4c0fd831b141201bc53241fb8f8a0f8c1f083d9174a267419387770832106c31a81fa864f25442c6897883f720944a885fb151a062c1f183e107b22e944ce812b03f6183424089b7172907ee1f183e107b22e944ce895102562a342c2881903f626dc1f541fb8316254403d80cd02ae05245d1408587c60f841ec8ba5133a1f1419583e307c20f645d2899d08361064419882512a22e0c163899b02562a3430485590fb21b94205818b05c60d941b0863f052613a416c80f9102207ec40e85af022629ac26685cd02c6133c2c5857b07ae192434386a1064e021413b83a5084d07ee2ac82d703b607ec10783eb0096033408f499b8832106c2f485ef133620925d5cba50f592ea63008ba7861624d25d2c97712a12e8e2f2880c97432c5422f881092f3254420c841b036e0c543148825106625e43c948df8832106c18d831d11be20925cfc1db0a6d25464a88793104217844f68818973b06641b2495192a21eb441082b10bc22a0c40c4b9b85c6062c1b049518f8a208419582ff0bc220640de8951151b2a3438b49518ab20f8404a82e31496) (q (ReplayFast.packedGroup 6 0x1d2c275866b0f36105c3cc841b0f3e174423085850c1e27f4454466b8bde17541f1802b0e1207ec3a5841b0f3e105c36885611356268c33587990bca1a043ca466b861619ac19887868cd70c5448c8768882f17bc3c483e38bda106c2ea802b0ba220ec0fb8417066e0b8416a8a4d01f219ac391871f07c624d2438c0f905ca0b6a41dc5ed03f61754015870501f21d3c36ac337149517b60fd85d50bda00ac38d875d05ca07dc54888cc883717bc20d85d513fe00ac38481fb0e961b443c4863915fa0b9c4d186d5067622741b546d5926e2a6431844eb875601a42b1823912e60f2c1fb8a4f09be113220dc5d50816243420bc40b119a03e423481fb0e9d102e2ea81fb00561c14205870c83f7106c0fd883b0baa105c31d85ef005627fc384879f09b2066432f81490f2a2abc438441b9076175419b802b0bda105c31d841b05c62e7220dc63b066e23cc38d441783f617bc27586d50f321e7c20b868108361e52340c5d11439105e41d85d50bde0c2c18b83150f0e1cac3b483310d02062c1af87530ab2033403d815702921e542f284170f351b5636a89a692a324d42f288348dab175441d833709d60b8c52681fb0bda1b5407c8a4a8dab20e45508317062a1cf43bd818b0fb113ae01585d5107617bc38481fb0e460f8c38e85d1126a1c7c2f28a1d0e310f8e19b830b062e0c5438587030e0e23240ec86d513d60d7c47f8a011202049c38884eb103a1fec01189510e3107ee2ea883b0bde07ec48685e107c5243619b82e3149a22e20fdc02b0bc207ec38f4901801e0064486483b8baa17bc2f6883b12021f243c484d913b52406480896393c62292465c189022d22962f287c6907700ac38645d58bda17a401589630e4a1c0441d80f90baa1f4c435c2e3134607f445245d592c617a401587250bda20ec46580f905c62c7408c85e900561c942f6883b12c603e417188cf0f76175416d886b018e260c3a34a9d85ca07dc16a485b83ee216a54cc4e101312a0e0fb885b045927062258634934706540c1809888c31e3c2308794933b03e4467494f80ca047a486c0170e2123ae08c811f01ee018c04c48d78312026245ec00f002e006435c46e794062ac2295c0650a55191603280988a57062408f446985ca235a215c05d163a046c3d6803304490fae06387328057191401585eb0bde11a431d83eb106e2a643ce441b8ba2179449a879a87d7041c1f58645005617bc234899d134e18ec26c852b08361e7c1858315062e1e1c3b4872b06620a8c42c441b8c76136429586e70da2106c4798afd0b720cc43bb878708560c2439546e78bc61b9c3cf88a9862e1caa3c9c5e3106119ae17081f712ca19ac2b0899900d62c6441246e7832612ac32f452b866e18c220dc6370c590b462358a9c81fb14dc373852e8057269c4698a830c8a0fac2f4890d0fa6233452e834114020c9c1d2802b0f8e136431a85bd08361f44185802311521e8a015c8bd09b211340fb845101f603f40158635068e1e4c168841b054a0db45c08379015e23aa015c4ab0b7a14ac04c841b054a2e0401580af06f2071c114490d8c8a0fac2f481070fa618dc46684d90bc623cc31683410b7227044d18347068218dc3c9842b8962106c30c85e109f210ac05a80a90b4a055c0a98acb14cd19161f584690bd617bc48686450f3a269c19b82e10d4e2af445c884b129e0c2c0b587b6917318e445c4abd802200243624645921a17bc23483eb0c8a102c3cc4645921a17bc322846907d6102c2328794954320e418587b0951b20bc18587ae921b24343e54a838bde1e2252ec7d106161e8a486c6451219273e008800900261cca4e0c7a306121cba333c0df0ccd19161f585d10c8a27042f585ef0f3a179442285e31096253c0b58ba70f6d05ae170816b008e2d4241bc5eb0bda20da4e0c64508d217bc4e089cf0f3127062f7864508d20fac2e889c1143e273c39585e50f3624d44fec6d106160c544fe87870ed2034c15181cd00f6098411f823716e220740ab49fd86160c543c387690662265c1af8752939f102c1f549c18bde27044e3c5e30f3d27061f58469081619124cec9ff081707dc19b840a8c8b11a41f585eb0bda17bc5c687cf0f921e2433587c10bca1f343e585530bde1e2430485d10c8a24d42c284210616171c3d185a9168d248e097897891d307cc04c44698bd223a4418896307d60ff42f6883b0cd611a440448e98bd2258c46583eb07fa07dc1708b510f7617442f1884f0616179449a884887d717a447483eb0ece17b42f7875d0e960cdc491863b11e5254606984b500e5248e1f5846f0ebd21c643885b90c5921c62538871001e005c1bc844c87d723a44a8899d12460cdc2f783ea924723a449189510c76267447989ce92a317a44a8899d91d2248c4e0810713fa10f44ce833113dd26764ce88e9124627044e385ed0c761754479863113fe1cf426e8193057e0c541b38a010ff61dea4fec5ef13fa0cdc2f2879493fb17b431d88f313ef179441349c78baa28ca4e0c923133a23a42f489630e0218242ea85e5106228cc15f8747061610640c987bb00460a9c275499d924623a44ce89c70c7617b42f789c10bde18ec4e784d90bc623cc19b833b06721e5436884670d4202644de878e939f17b42ea8a831069271e4748923133a17a44a8499d938e26724e6c3090e89) (ReplayFast.packedGroup 6 0x181c54f4bc1836e082a351c5990d45219e3d18a5d10cd2b762a58adc977f030417f4bbd85fa15cc3174bbb80de1c1a2d5cb6d101912362c18613091a2582282c5ab0a092ee615881c3060e0af25dbc45716d52ed611f87e704cd2dee40e823716f52dfe2a68b7e9763091417e4aed806606b42f285e315da07540eb8bb105892bb62f187d10bca1f3401981ad15da1ccc0658327176716144694aed8fa206b40e3876d074a2bb25d8c32700de29725d7c59d0b2e005a49ec5c51279234e469860e975b0f741f485a496ef0a5c5bb4bab8b5e078c2a38ba51076199c2944ba58b5e151c0f1887a9747034c06587328dab07bc36a4ba1832e268c01c4b9f806600bc0a74b65837a0842182cb6506092e7607288389733161441548d5963223541134b97896a128c4bc4af7838a2bda0aac155014a05425cacac90a292e4e2eb8160970b21943cc4b83855e0ac43c34b8186820b5a5bec5430a490bbe17782d88ae715cc14485c096ef15440dc820a96e71d14257884096e329cc431491d93c61d32447c47d111d20ce419891d111d2d262488b4896cb19343174b498b2a184a09cc491027129ce2ff8a728a03140428b4401969201f44fe4031880200c25b1c06f0ed12d7e03786c4927706cc0f3c1c1058906ce32788b3036624ea0f2c2cb059a079c0f2886896a70adc2fc42338466053a282c5050a450e762fa839c968f034c0ab4b3d8196034c00d42ad8c0e0ab44304b319312110a46fc0d111bd0e6e1cd80d1088515162d785450a452af601b83768e23032c0698710923712d435bc4a313f919d633a86b68b6720e407c872283bf07dc16f415d8b66077c4ed415b82ba056c48d82cc87070e0c2c38abc964f0f7459349df8bee277a2a0c5f70a8108e62b1823896530fe41fd8618915300ac4544b2781162cc2541c2e1150520ee2f8883a867b17c419e450186ea1402215c009085527be0378b6493c708144f745418a82278a36ac0130da926f60cb89bc933b0b8c4ce47dd80561f72532c02b14c9164e2748592931310044c441ff850a07fa58ac0630449176e2ed843e962317843a04b098ab2083a1f7c5c90b9a0fbc21348d5853a0262007c017001e2352582c59f149d143e287843e95e7068c0f54ae986de0dd42894ac382562b0c0a84add80aa083a561c49f095e27f255ecb09087d2ace031811e86e30dc41ba852294e712143084a0b95660fa4505495b8372256a1cec97d14e61882018c0310739278607d845084ef09dc29246a38b3e271232cc6590d450e1e346838693570afc5bb82c4933f166411f826290e312945b943f587e20fd22c9c46f14221c622a9c55514fd00e601c87d2872f06b44f0403980721f2a19ec5af158506ae0e381f1045100e619e878911960e5c41b845b13561f4415787c9133e0c6c18e87a303561f042f287cd0aa621c40348abd039a0e4c01c45538eda0e9443a41ab8fa22e3c39785e50f9a154c2c981ab0ed9267e3e4899f0fa12b2e0e18b10957b2414037873295630c4449a45b58b0a1f322b6c5b50ad92abe3e788c30f812aa620984110c492a7614e8b6e872f0e5c3e549ab819e0c9c432492581922492454c2ad0fb90e5e4d5833d1196178c454874f0f121f444cf831b063a1e8c2f287cd13d20e940d5c2fd05fe06ac11f812f072d267e157899e835724140d5873295331fc42fd812494030bf4500830294f317843bf499f859a267c4c74a5b872a147a41dc5af1075293621a843901d928060b6813493ff03dc22749fd82562d8400b49df83c61524294887b0746277a4f1c1e30db9276e52d82ca91af0e8c29343a1874200dc1e441bf837e235a02bc01f00ad2416063890493570cf43c4874f0e5e2e3c3e889a793da29e24c4c031073d102e20587cc87d703341f5490581e624121fac3f50a3123ce299852d034a2aa246bc3850a2d0cf619e87d2907714942eb8a6a867b1f2c19e88370db223cc3e8883b10e321c4397483b8f9e17ec19e88d71075226644c80d106f123ce47988a8924b034439948e991d21f32462c1f70ac2266446248f383ee0b9407c895f12ca2a7445d842b06f1235e17280ab018e235a474c4ff0a7a149a46bc2e501f202ac4af88bb019a0de2469c5d905790cf63e5833d0f9e22a449288cd88da1f02465c4630f8d13ae09384ea867b0cf43e548a988b61f22055c0f90236046405586e4867b118c3e3833d019e1cbc2f187d110e30c9c4c4433d8e9e118c3e3833d0f460ac42f18a5d057a06f42f287cc867b20dc3e8833d162e262219ec7d10bf61484397833d10772cf43e4433d81f20cf241bc46308350fce1f98646867b20dc22981a900920cf219fc4590f910cf619f833d013217444654837875e257a0cfc19f0a4d1b560e38225053a0a9404c468183e60892335c6070c41197e0be88d68c8b293447482d48bdb0bf416b85d5850a2d8a275c17d029d06a60d484ea8ba3010c32241a985be06a417e44eb85be0bf4142820088c3140c3da441b8bc61f1a20bc1bd14f1102e2f087d087fb0ad415f43e3819e031c06686ea83f70a4c130402b83f620dc2f585ef0f3a00ac39080f907fa1b5446981fb8bde00ac2ea81fb07c6102c4ff87090e961364275841705ce18ec0cc865f09f60fe455d8430882f17bc3c4840b907607dc2f6887108150f8e2f783e30baa27fc015870903f6))) (q (q (ReplayFast.packedGroup 6 0x6643f6884d10960a2c1978675166a1e0233ac4a1105a212c1458029107e14ec3e7819912322f5457544a1909600a441f853b0f9e066437c814912ee1edc25087810fb219d43ce81710e851286014883f0f9e14ec0cc814909421a143f6884d05162cd23f6c63b09ba13da342c7cf0df222743fd876303f61e02250c029107e14ec3e781990df2008c3c0858d03f61d8c173828b005220fc29d87cf0332183c3148ac30d0a2132145c029107e0a2c4258867103620b2145c029107e14ec3e7819900561be431e87ed0ec60a2c27e84f70c32107426385e30bc215dc250882d108a155443a8805085a14542e785d705260d9c18d87770c462132145c029107e1f3c31e87ed0ec614ec37c84b10bc21d0c145831306121e043db84bd170d21d640d884b0c3217842bb84a10a9e211240dc149062a0c5c18587810e8619d43db47ed8a761f3c1738029107e066437c836b06ca2274151832f0f020c1c3db472185ce2f241b282a908ad1bde014883f0f9e18f429d8199128e21dc3db82af0f3a1ade1718b888d4325dc3db4675805220fc29d87cf03322d7c5b881568b6f19d42db44eb89122b3c27546118c5e18c4308864d05f9184600a888f05fd14ee3e786b70a7620b4014883f10ce1844350876305c22f6a187c601061d1ade29d8bec8c231c845ec86110ec61a865eb8029107e206c3f686f70c12219c0fd8acf0f0221b43db87cf0d421d0c24484eb810a13aa350c0290d6e20fa308c7cf0c2200a441f86a10bc6219a350c2bf10ea0abc158879d0f6e0cac1b282b10f6e0abc3ce8029107e1be45a786a090eb1844014883f0c7a212c433863b109a244457546c5862a2cd2308c53b1059166e2c48bf68a7711ac39044a1836e0a2c2cd8780846701a407c89bb1156268a014c2330ec600a4590848110361fb437b84a11096184c56786110b1617fc275c65712c11306171836105261fec07a811512ea0b5225ec7d911fe268a119cbe504662f5a220c87503862942202c441023d08ce5908481046622fc3db423380522c84240823313521e02119c7cf0c1200a42378721097a08cc0d681cf17662112119c2a305ce2c8427486f904d608cc1318405098208dc23d89a303b224643448b1508ad12f60148b21090215dc30942338546062c2678b5f16e208ca014c46f0e422c8437c84a110961f3c18b830b062a2f7c3a187b70f02062c0378b71029e13ac23d812b0ff61b140148403123e08fc13081cd08de1c8425087cf10962f7c59083170e86062c18587b7062a1e045b8814f08f613ac037812b0d8a00a4201891f0b2e21142bb84810ec614ec1458b9480531be43fd8b71164213a45e9826704d612ec11b802907f202dc04c44a1964212842598be489432c845fc813b097a247c2508be4897b2c8427485e309792fe65908743096e2f925fbc1c314b12fc619582fc97b311ac4164b7180de1be45b84bd58b0a142c3b1828b11a52c865ea8bf1108a21445ec874308de11b42318721100a20b42f18b2110960dec2c28af50ec61f3c5fac18b05ce290a5f9c1cd15392f665ec8be497e3118c5f7c5e510592fb62f1882c97d700841624be980d20b9c1174be7863624625eacbd517cb118c41649b1891626c25f1c48b135104fe09f8b7a97c30dac1b282a708ad2f7e1858315062e1edc3c0874316bf031c0668b5e97ab2f543db82b1057e0c2c5eb4bd597aa1e042f1884b17bb163418a8ae795ce0afa1f5c32b07d52f6e432879c97230c4c5c84bd597aa1d0c5ecca1f17af178c4254bd581a6032c5af4bd380de1be448d84b509461b1448f807b17692f461738bc89747246c0a84b9b86562e6a59cc05d16712dc603b807b08ae0d7c3624b65903a2dec11b814104cd120e2ff84830c190576191815c911b181c446430f861e2a9a5a3c57714792bae2f28844958718042fd87b706622132528c58914a12ac624a8b2a92c70dac1b283351139244e3008ab091b724145af486790960c5418b830b0f9e1e043a187b70d6f064c255806f0cbe1b140658ac28cbf01ec5a344c58c7a18621f5c2e10d4d0e965bd81528297177415f403980721f340a5896285d3122c262414b829611ac01c88a50f9907ee18a81b703f5052e3e88bd109d200e43e686d70f861ef438688d9031a0ba40db81bb035e1db40a587a30c02183c2c5857b114a0ff45b8418d831a2972174c4e911b21f445e8886702961db41d281fb8b1a2baa0c6c3a5029701bc1f58bd2807306f42aa87d11616219c3b6806f00721c3423587c71746052c5e984810b0a2e520a5c55516161db403781bd08d61f1c5d186d9031a12040a58143096a128c3c68301172a1eb4489418d8aaa06f423587c70b0a14641bd8442807306f43e8802b10ce2c2c3b686d903f6063432f88db007107ee03783eb0aaa00ac1028bd302922f443e38039096a128c35b878d0e661fcc03d82e9023e012c01481fb16c92f4e037815702a201ec095873297a3052425587c6979f01a42b1822a88ef11dc2ef489980d20b9407c895f1176226408d4b498b062d245398960979b04342294a5b8aca296a4b4c47d12d12f2e01582b10c0e177a331c2950532198a079c0f308a52f261b58363032a115a036cb1d00d903b616782cb02be03b24e6ca1b13992f1e0ed8a6483ab07540d280fc8d471a8c3b64bc580a62f0e14c820e953f) (ReplayFast.packedGroup 6 0x25ee0ca867491830c5446049638a7601a436c477d92c61e64111877d062a204c3f286ef0b1a07ec3af89ab0fc629a439f87b302d61f2a4bac5e51079258e4b1877c92e70c54565496785ce26324b1c22312870abc498c315057d24ae1118331140924463f387fb04a6049c1d24841875603ca111c8410bc6088a481c313139105961708164918f018c08e485b908a0d823d3c84d02391c7644c8531811e257a111c2230f95093e22b82fe8447240c111416586560bf40ec8009165e09f40b24223849e210438e87a70ebe0b9c42d884504461e6437c833501ea0b5446389111085088e42d884503061c843d982a905ce14c4111485b85ce2bbc39f885b12562e12111c8431666088a495c89d0f660ac41738aef0e7e216c495836906360cdc4218a47044524ae173884d115607cc087892b0449216e184885b0f651e9e3d3871d121224c43d9424f849e250c15882c10f4f1e9c42049439082093c3e587b312061c743d389318ab222bc3cc82e3065612f43be892d8d2e076c16b490388d620a23d3c1bd12051a5e14b8bc0849f1d7c34b8a1110510936127824d0b911a5e42087cb112a00ac11185af0f4e1e6454f87b3126224b43e582e70d2e018c22b836105fa062c426873f046e2194189877c926300ac2d78799153e1ecc15781db0a66279c165492d85461df45a189028d2f1f2c1738696923f0c6c483c0df0fb91e9e3e58841112a088c48387a6922b0b9c1ab82dd1089244642081db0dbe240a483c2e7133a1ecc523831b12b111060158a9e8447241c3e582e70bc220f411181db03ee07d43cc884d12fa29943d9831b06c20bfc48c8845024e1df439f83130881088e3e582e7105224443cc89950f9e088a488c2e705b603e43d349078a9a240e2f0883c91eb0b943c048f385ca07dc3e748eb81ea026246dc9d305ad23560fa8098918b22d442d81830ff5230e15489b29173005411d806f140101ce039886a801300244b1472180121c82119c0090465130600484c0897b002425e413f801204fa45ac00917c122760048bd0911700245b243a580120e92444c009174121d60048bb490d700245db486780122dea42ec0091579216e0048bc887b300241ec485780122352428c00911711be600486f8909b00244d1484b801223aa37ac0090de91b6600486d8908b002444e416580120592412c009104920860048820903b002440e483f80122ae240cc009103119d600486749023002440847db80121f6a3fdc0090ff50dde004837687cb00241f2482d801222d240dc00910ad1f9e00487e687b700241ed47d980121f62011c00900451f1600487c48f5b00243d6477780121dda38bc0090e2d1a5600486948c9300243244531801214c222bc00908ad026600480988d3f064c34f48158012136447a89bd0eed050e00483f9080601ec09381430ff60f84135885d046e2c9c04c48058f0e2d8c39540ff81fe114a2b9c1d505f914862908a3483ab14842b9402983aa00a23f6c52117791f3e5e780288f6f1484529439d873a00a20efc1df00511e765a580288f03259c014476396ae00a20d5c1ab005117b629085ec8e87231401441a98a4206a2380c8f300511bf658f80288df3216c01446f7911600a237ac86b00511bc64dc80288ddb245401446e3925a00a211cc23900511b66541802888d311a401440fd81fa00a22eac5210ba91b4648380288d93265c01445358a6a00a2360c99900511af657e802881bb148406e46bb95c200a2350c97b00511a2656380288d0b2bc40144675902a00a2313ca5f0051170649880288b7f25cc01445bd8c4e00a22dcc8890051115622a80288b63250c0144567918600a20fcc1f9005107f60fe802883eb07d401441f183e200a21d5c3ab0051158e2de80288ac316e401441f783ee00a22afc561005114ee2b180288a6f157c01445338a421a22100c521040114be29085c084071484101452d8a6e00a2250c52f00510eee2998028876314b401443af8a4216fa16fc52110a104b629083b0812314842b3408f8a420eba044c3310c5d01261b3836505460bb2023c2af130501160f18b7c808706dc457401380aa04b2008c4830b61002602480130012011400880430036116c1dd40438092004c00480450022010c22989028087004c00480110e660b7c1578047087a128437e80430026002402280110332045c1f18a330d79011e16f85ef0122023c0448049008e010c0098009008a0044375845908c6119c23586ed0de21b8c360844f098e1364380888d13421b644c0819905ce045c36480db115e27b40db86f50d4a250c5d588da89430b7c02180130012011400885e30dd6118c23586f10d821b6444882e70d9227b429d42df85be273c15884a10da2011c02282db05c21b2416081bd0a77178437a44a185be25dc37e42df8da202440478089008e004c00480450022268416f832b0e650f0e00c8248862303044b4428b862219f2014c4a1005220fc3e783c30c7a0a2c29d81990df219d43ce88110f021a1437b87628d0b00a441f87cf078618f4145853b03321be4390886d0f6d19d6145886489430a2c3e7853b05c62f6a1e1c28b17b6212c1e18685051600a441f853b0f9e066417186bb109a244442284a117dd0f0e33a848110960a2c3e78029107e22fc4d287b70786213233ac84b0d4200a441f87cf0a76)) (q (ReplayFast.packedGroup 6 0xe060d5838086fb06ac1be47e3835628523e5c1ab15b51ad60d586b48f8706ac54042f583560bd234dc1ab0d3519460d586508cc306ac3304665835619923d9c1ab12dd1eae0d58960810f06ac043479183561f8a3bec1ab14451dd60d5886884030694100475f8ec607dc4b283ac8e7307dc37b471584b21ce2354c2590c31146e4be82cf0a361c2a2dac2b10a0b0c1c15f441380ee115a1cec5b50fa1088e0d586ab0d521a4433083a70a09075e216819b003506ae0eb82230356205a111c39d04461fe21cec39d0e2a1d7c235880a881b1314226439d8ebe202c1ce8459101d0e763af880b0a6e0eac2d886a1051a0e7423184db0132174421683ca873b0eac3af880b0da203dc04c85d10796118c21641ab8356207c209840d07391d7e0d5881f082610342f28817073b16141ce47578756113239fc4f7016613ca39cc4ad0c3106ae0d587c2870f131431641ab870e06ac39bc46304b11bbe0cc84f0835706ac3ab8387082610342ac85cd0526178440b81bd08c611ac38a819906d622bc17187908043161401041e58bee0792156c5f505591a7e1a088328a971ddc39c40138a96004a0aec5f502b9056e2fa815a833b0b9c0ce463d8ab62f12182c341060915162f885448c770b9c4c64637832a230a2d5c5f5111908ce171823280130b8400444fd811a222227dc2f1139913a625488b0897713a425d443389d210ca217c4e9085d139627484e489c713a427144bf89d212fa00dc4fb003513d627a801a89f313e400d44f789ee006a279c4f3003513c627e801a832f065c00d419b8336006a0c0c181003506160c2801a830f061c00d44d389a6006a24fc49f0035127624e801a8937126c00d41998332006a277c4f1003510b6216801a89bb13bc00d44db89b6006a26cc4dd0035135e26b801a89ab135400d44c589b2006a253c4a7003512be257801a895b12b400d44298852006a255c4ab003506460c8801a896312c400d44a98952006a208c6370035103e31d801a8327064c00d42598c7a006a0d5c5e10f86205c11187f903ae06ac3d5840f0e2a0964237801a881f14ec209840d0a9a29f42e382930b1222744b3877514f607d4554884d17cd06ae12c801b102e075c11187f90a762ee43ba82a308de116c38a880f00d22fa411c8841035621721cec54d0b8d096612c81d704461fe429d839d00d21f0c36c863d05ce06643c888910e42037c43087aa873b1c5423583878bc6202a18cc3ab0775096611187f91046178c31b880b08d6116438a880f102a1f0a111c22308ce202a111c2590aee088a12cc7c30aae11b400d8a9704b2161440f84a90989088e2ab8a9683af075c405822308c6006a0ebc1d709fe09662f2881684471f0c2a182231046075c27f88170bba104c206863b04b21e4419b85e1103e1734149885914661cda12cc543081e00ac20985290446208c0eb84ff102e078c12c877510ca0c542f0881e84b31d5c40b82a30bc2207c432831706161cdc34f87aa8447075c2eb8411082600ac30f41d78056150c20784130a45074e18e839c82ab06f44ae41418b0a2e4c306401b8f9609640a0877d0446055418b830b0e7e1ecc0378b3d03a60e1c31f81d7003616ac18c89a08c7f197c472881c870f1df4111815506161ecc18b873f0f9609645cb823f070e28c44214387844612040e98b2b107905563e581410ebe088c40987e50dde18fc3d984eb107a05541c344eb8b0a06f4469438789d61cfa0e9c5e504b1055612c877d00de2cf40aa807b03a60c641c3463f84460964300893512e90e1e12c877d02aa197c03d8387172d09663e582231052096452a873e84b3246c3d9863f10861df419889b706be006c03d82590f3208dc3f388790132049c44d47e792361ecc3be863f10860cc44db835f003601ec12c8799046e08fc18c82230c1209544958a03141d1e663f38260863305fc40e87fb16dd096648d87b30c7e210c3be8331136e0d7c00d81410ebe074c41e879904b21fcc18c47998efa00cc128807b1116055c5cf81430f31094612887e68b571df403e85aa92571df403d8157074a009c093812f013228ec4bc4923898e05da31fc8290f96088c30d891b0f661df4304863f124624ac39f8149122225340c58022929b05043af855912361ecc3be82ed11920cac1b389eb111625e42bb859d14fe20f2495c223034220a2491c2231052186c304863f12361ecc3be87cb118a2842400c8b502fe20743fd832d06c516ae3be806f00f601dc00d84570b551e663be814f10ea248a13ac2a5053a02620cec84d03e625344554141844629043e5814104ea1e6419582e110022b5438b819c90031f2c3be82e105460cac1b1878113d60504046880110862a3c44d852f018620ca400c2230c1220023ccc799044605040b8873e84eb1f2c3be81410e7e0a8c111892b06ce0cac13a492b8446050439f83170f961df4151892b06c20b845c249a387562b12495c92b0f9505063e5891b0f66268c3be806f103a219c095814117e6006a4d1c2230efa01bc3e582a3004620a459e89a10036073403d865f04c208fc5cb49a182562e8a48dc977044505563be806f003604ac48d81550c9205421c3c23f0b2e09a2010c54d0c1e175c28985150c2602143f18021092a0e1a4ccc1f10f9d265e0ea8634931b06545594983832a1dda4c0ca0b17e1) (ReplayFast.packedGroup 6 0x87e10f84051069087e22e877310062024460866a834b067417281a511a2211410bc33505b9069e096886700521c74429884d05ca0ee442288d10d3a1174366412d80521c74096886710a621341728927077220b442288d0810700a40ce82e50a72087c10b87f304661594096888905aa2bfc04183c7083a0ebc0d383bd0be6116c36645f3833a06b401481c70be60c6c19587110f4e16243c285eb0b5e1e623d3c849148e1ed2388c873121621222f9c1950e210ef63e284330d4e0f6a1d7c029046604b41e382e5085a1f1416b429185ca1e9a0d3c2e51521020e1728aff0aca08cc0ce8217043e0dec42e83bd071a069c0e383af01060cdc3534083846600a40ce81ad0106065442687c5052216a417e8677109220d43da84e78c0e17ca041c2e51486033c04186370d1510165a1877a875f00a4172819910ea0ee420280cf09e213d4041840f09ce18dc1f487c501320ebc14842d585ca00a40ce87f3046615944448217104e20ac16a88789133139c27a42d5833a06b401482e510e62cb42c4882f0ef212f40e387af0dd62434078883116aa0b5243cc2e5005206743f982330aca22240cc843501e21bac0e38878911304b401b8033039a21e446f88750c760f1c1fc843290f320ac5a187788fe7067410b80290fe6222443c819d00522264375488980520b9407882d5151e0c6c1958831148e1eba3f9c88910ce00a4047895f0fe6067422e86cd1133072404848898052067443cc1d1012121d60cc811e8fe706743fe886710ea1a740e887f290eb06740e487f290cf03c406487168fe7024401447a791561e9a38bc2e51156213408a4215833a0b9410a80630f8a0b52292c5430b5e044c2eb8524886b01a408e419d886a00241f0819c886b10d40f987f30e2d216e16983608e2f10d40f9884d05ca047403187c50e2d1fce42682e501ea0b4c42d46f9909a0b9431d88eb02311b66031868b8f8a0d8221ac2e5122a10d4112466b88ba201c22d82588b67018c34544cb89961b7c41a44cb899620ea068c82f01a21dc221ac0630f8a06741b0402985ca07dc37c8029086a0892014c029086b018c33a40298db214e423481ad03ee0b9447a894506360cdc33581c7005216a421a85e30b651b9e42382c30f6916ce01586d90a7211a412b86e70f321eec161884e886b095c4b1802b0b6610d43ccc6211292181c580466b83ee0b944a288f5066e0b6c0788675032a02343cc8033023d16ce424866b0f6910d64048831136a1e1220ac415109e16cc41787b90c0e10d415885de8f33206c2e180fc8e230b941b046e7908e1ed4187877e87ef110c1fb85e5073d1a660cb81850131194649587f28c7f10b404c45db832e10b400d44e9885a13c225cc1f1063111e618c86d103b6119606f894c846b0c2c391413f827e117c381413f88b6119439384790e8a1cbc11a819910ca0c5439482a312320c6c09f845688f31194393845b08b213a4397819904b213dc39084c70b561cb2232c46513da1d02232c5e508b21cea20cc0e908272d0404344038e161c0c5dd8710807300e439743e1854221321d2c5e10e3d0e162f1875a86bf118c237846d08b61cec381873511321cf217cc2e104b200244448187108a0d8a16cc65112fd095e17081f716a106ee304830b062e10643dd80270e8d05360dd88ae82870e142ed81be827f0b9c031869914c9002e19589eb002a002c09f884f0bc2076447f87db0262030c04c8b5d0ff60b6403c859f05c22c6c135413f804e1d1c195831713d60054005813f05b20b843b382c5035a06f442482ff0fb604c45ae8baf0ff6098c135823700f2026209fc32b01860bfa039c45706cd009e037802707be0fa411f89fd0d6601ec43a87990b2e16640d681cd1092213c3b3807309020502039c06f004e0f7c1f489fd0d6608fc03d879910ea00cc0394027828624440a6813f004e2d7409783a504a301dc127402780de01f40a9812b024e1acc01983e1004e09ac11b83fb016e02620a6c14300de27bc0c5886703261c9409586b30c7e119441841438286219c128840316ba11e40a686e70826053a0a6c14310ce053425c42518286219c128887908ae0d7c18082530971094617c81430602095c1284143825e050c5ae425184a2222c25c414380de04ac0a186b286bf01bc135807b06be1aca4a6c02b130901460288bc290e3178c427432f8b0a0c5c57342f980de1f4c22b8077065a207419787fb09720be4095812f0d660f845ae44b98fa60e944388b5d096a12e44a6487190e2128c4a6c84f029220c213fc27f040524ee42282a9024e093a27ec9bb01f213f4372492b87fa24ea48dc0cd018e1aca469c3cb07ee0f223a1c1db0941013614c804d042111a623480f10e8513ce263841d09e5230e2c685c89163064404c489b88ae0bf2448c49d095a1efa0f2c09b03c9223627b83f9003522263e2819b001121a61d683b090c70eac4ab4859830e066c04c484383260d9a41ec4c50c6120ce0338228905322d41b1819b08ad208e1fe8af6903f25dc3d7481788be209a40ac49d095a2712409c0f905c6066408e80650f8a2562407c47d09c9202e34687aa8ff308f42cc826283571664582402183560082246c1ab0919198e0d586628fe706ac5a447e7835629c23f2c1ab10c514060d5850083cb06ac0f242fb83560bea32ec1ab0cb9))))) (q (q (q (ReplayFast.packedGroup 6 0x1da401287790bde02b4088808104b2103c3c187850ab217ec51e84590b0a1dec3bf8a17129a037c20a8454810304440568205004a1de40c5812d0ed217bc27884f7083a10a421684c70ab20fec3c188bf0a961164421877b052613140ab85cf0b9a1e1404085850b5e0034342877e822300942318778815b00943bc842b0efe02b424581a4815b00943bc842b0efe0ecc0968769015a096420787830f0a124424285fb08b213ac3bd8325142e119411140ad88561dfc0968769031617bc27885e109ee10742168783098e25dc2ac854b10ca210c3058b58804b1b2c21e80cf015a0b9c3a4802509020c14221877306f60e443bf8a070aaa084c28c860b043d009605682e70e92033c012830508861dcc1c8877f140e178c0a08782804b02b41738749019e062c0968769096e12ac25184b50246009408b80df08b61dec07b83050ee6043c1d58773025a016437185bf03fe14dc2d185c080b3139422640258956009422d877a804b12d42518123096e1e0c067818b0222016445f876b16ea053c01286a4822312dc3c1890510bd01660568111096a128c09184b70f0612ac42f824300b21144352824507e5090e0938243013102b6056818b019e0c14221877307260e342958aa4815b14742f1818b019e046407b80df023e04b43b484ab094612d409187dd129a229c18d81db06c22114056874912a60aac0f1856313821b8a28ec18b019e046406f811f025a252c09687690fba0c6c0a8814f06c212d4053851c8a4b241c08a451d804a0202275c12d0ed21164233877b0ee62fd43a484838856120c3bf44cd8e92033c215877f025a1da43bc845908ce1dec3b98483942e2992215c12d13da1da220ac5af080b20ec26389de87f708141f843f382de203a1f8c12d0ed21d244f68a7887db0b9c21a4245848a28c21efc2af0bbd0c1610f830508da120425484ab0f061ca41ef8a0d0f090c16238870708da0ecc1ef87850bf60fb422185e50efe26243b68199126a0c5c18243ed825a1da40678a3687bf119c3bc845d0ef611c4383846d07661314226808f07be103c3b643df898a0e1c2b185610d3213dc253849b02450f762fe85ff0f550b562e482d50b8d088e3bd83dd025a1da42f7876f0ee61154535822309a10f7609687690bde155c2a1854d0ee611543bf422b8aca01a421a8a2b04550f6e09688650ed10f36072894c877b131c27a40458bde01121dcc61f0c420c94268430582ae1ca213ec5d1137506760cc881306ca0dac19b83350f8a02d42ed8a2f09e104b6096876d08d6118c0ce422f86c60d9413e881c816307dc29d80b0825b04b43c2876d005608bc3c1889f0efe15342c28a690ed60c1412b874904be0ebe52b816086fb15a443443058bf60b1c3658b370b5e29ac0b184cd05bb17242e3827105ab028432e422f8bc61de2096c779025a1db4170822f0ed60b544288782845f1db419b82e10d4e00a40b588dd0bc61ca43c18a1f081e20f45918304825b08bc3b687790ede1b2c3a482dd0ed6178c3c1812d024623243948291862e0214148412d8ef21db42f2825f0efe1d242ac89210b0a2bd40a086ed07e204b420742dd85ba1d2216acba905a90b762f18783167e13ac16a422f8ef21db411782dd0ed6178c3c1837d02d6287c394437d8ef2178c3c1822f07da1794096c7490d961dfc12f858502590b763bc85e30f062cfc300893505a908be11782d58bca1dfa148c317091208ce32b8acf0f5508be3b6840f116e16a419b876f0d9615342f187830b0a172414988430e520c5c4ae88230f21087e2f18782843b076c36e81f683d3148c293827903d108560e886a484270af457c8ad705660ad45f583f2840f0d040d441a78a7612e20d2c5e10f05067622c84670e0e1dec4098772832f0eac0b4c56702d211320c2c547114105a60b984e4825b2c3c2a8812d02c214640d886470bba2ad2096c5850ab62c3c0d88af514c6120c1be410f83c62532079c0cb01a60f6a078c2070b9102ce1b0836312a6216201bc037168902c617083350f8a21144c940ab80c6065c08e4035805203c417280f9117603cc399803512aa043c2154035815600d4019805d01f200a417289bb01661f3459d856514b61eb405883cd0c8a0fec219818481670b9402e89bb015600d411c8033005603e427f895900ba0b9421587ad02d2076c0f9822f013214e405988d7078d03ce0788029005603e417289651472076c0fb812d00d226ec37287ad01e602cc1d188e90aca08bc28e83cc825b03c41728965021f14c40fb40ab85ca02aa078c0290f91020e1a082fd05fe223c4cb402f853a1a02014c19d005208741728215021e1b62014c2e5010625140178463025a00a40cc8008805300bc04182e5042e2114116819d0332047c14880f1087a27545cd81c90a7200a42f581ad020e096420786e709fe1052096c19d05ca066408f8033052203c43668459005d020e0ce82e503e6084c426885b03de076c014871701060c6c19b81a5025a246a0d2c31b03b600a4096832b066e06740d6874711ce1eea096c5eb0a49020e172819d03e621345a6402f85ca020c429884d034a00bc09686eb01e20472096c08310a6067401986f8805f214c426819d00520b9438e812d034e0744019802f039a1c5c43a80f5108a026411687ef05a624dc10f842f07ba0f7c271852f0c69) (q (ReplayFast.packedGroup 6 0x4b434986910cfe1f9c2e385c9084a0a6a215c4010bc6164a20ac297157d100620a8400883f1f141b1441584b21c32200c5e30bc21c6420f87090e1a100420a8a4888030abc38f84b108021c0c50c88650582009418481ad148a1c2c151899e882b105438985e108661c9438684550e06064c27b84f10c32131c2698b29085a16ac21585a510d61c2a22ac5e10e3e1c341578a1910ca009418486190e16167c2cc88e512022164227c4d309ed10ce157802b089e18c418d82cd01be10cc228871a889f131438d84338bc6116438c442b89622d6c30c859f1201107e38685e10e3e15342f182f9148a107c38188e7155a0b0438580250bba0cac4f585150802289a20fc609032612c4544861906562a1c2bb85cf083a13c220ac5e308ce1c62202c0b10f01100624e84ad1201073e2b281cf17d10bce0a482f3122215dc445802287e701bc255865f0d72032c20043e1893e0f82128c193093e04bc12881528397072c01243f18bee27ea1f6c1cf00490fae468820287c30f842568b7287c32a2c258893287b71ce40fb88da876f155c4d6406581f20b8c5258a8f09fa01943e2421f881e087a1c5c6870acd0d7e40880248643131c20e84f8863f17ec30685c70c3e120427942f78d22021a0d1c5e30f2902ee3a080bb0e8a161430084fb0c1d02ee3a080bb0e8e068c38185e308d61cea165c5e30e75068e31c82e717720094151898b13060daa05dc0bb06be1cac09f873d063a186c15b85ef05e216ac5238441098e16a40d187030596076c29a84710e69068e12c82e7033213dc1b2801b095a27d421887590da102ee1af872b063a04fc30382b70bde08142378b3310c229942d58321063e11045dc84c90b5a02ec17b81a30cde2bca1afc35f05f10e165b3846085bf0b8442880290e4a11bc17c416596ce1eea052c5e105c20cac16b81db10a2095c16f82f9014a132c1c240a585c20cac0ec82d703e605940b583eb104a243c1548a3906c204d44c080a50fb6073430a826a870b00a42378724860b0dbc405838a84ef1324560425f870a1d92122c27b04ed0706246860f036617640e082bc8487060445841d38bc6074a117c865049a22ba111c5af09cd074e01285e1105605a62a6859a825b16bc1d386930d2204b448585c90142107c33283250fc504b62be858f0fee2b043d5410d88b6209a040c1b907660a5c2c48b430ad2261c04086270b520edc2e540ad83ea0892040c1c30a31016e30381d280b3108c2e74025804a1dcc23383050ef1009602d877901021e0c02c877b07b61db422f8707004a05a2040c5e30ef2016e47e805987b61db402d80ad0ef201643c1846b0e0e04b43c2810d0756159c07b831702921ca411182e7179a0202096c76d015a1de4231805b043d04362fd876d08c611ac3838199029229b427b405980b20434383405980b21ca402d83db0eda04b43b485e106121dac457825f024722741f0872080b3016c2f08059094a2eb430c410d815a11ac3bc4059815a1de44d7876d031601641f683f080b31db4096876900b6037c07b822305ce04343a488a3024608bc18d82430c3212c408783ab0de20162121c31b025a1da42b7862f0f0a0c745b5876a845f04b43ee876884471db40c5836b114e0d94422811f06361332056c5e307b602b4096876d004a2cfc3b5805b04462db417e82ff045e049c07782ed08a224ec1b38843103a1394144808884470f6c3b68b3f0ed61e0c18d83310f0a17ec09688a90ed102b639483db0bc60c5c3c1405b87b61db402d87850c721e0c0568169862e1ca2056c0ad0eda118c3bc802508de1c1a02dc05b044503fe2ac85af0485016e02d876b048a016c3b58607080a04b40e9876880b7101430d80ad07e6016c1d5864b02d1016e056805b075604b407f405b89720eac3b68239108201a417386a510ba234c1e5805b08650fce096876907e60e362a1838c87e7186c0568953040a11141d9812d0ed21dbc3658325064629e42a185af07e625b2202c0ad088a0ecc09687690ede1b2c29c8223040a159429d877f0b5e13fc42a838d12da0c941f9c3a705aa1a442bc85870fce1fdc3028a6a871b16bc2f781130bb20cf416686670c4909160968b330ed1088e09687690e92120c3a4861b015a04b43b4831b063a1dac11182ff07e6091422783a303090916096876901be2e92111c0ad07560bfc1f9844c815b11143b6812d0ed217bc3658259081e1e0c3c285fb015a14e411183ab0a7614dc3a4877f0b0a28f412285a9071a16ac4c7876b063614b409683fb83fe0bf21c6c3ab1105091630f86210b92058c23a86630d5a0ee2111c539025a1da42d782230487078c20242238b5e14e409687690d961d242b2877f0b0a2cdc192832305a902b6111876d04b21e0c207878504860e8c0968769030a1d242a185af0bf61db42f7896d0a46187c3bf85dd098e17943bc846b0e0e06644f28245015a08aa0c2c5ef030909163b6812d0ed217bc17381850e91090e111844d0eda103c3c282590f0617ec53642238eda096420787850f0617ec09687690bde1a844438478810302043a4421f898a20f40eb8776832f218c0cb4187830e1a541b1416f88fa05bc271421590b213dc27884d90c7d06962fd86290afe164415e89a51046143423b87aa822316142a68ad90c1d015e02b8b08815b072410a4081825a) (ReplayFast.packedGroup 6 0x41c43283d70e56103c41e82068b3f1d1c39687030b3a2194395459d97e20b8c2ea8b8089f7165427d886c8b3706ec39545958bc216522ccc31b0656282439545958e6e165439380bb0e5a048c2cbc46b0e0516563a085950e5606f4009893d10e516563a0846b0e06256c2c7c2e306be2134199829f06c5160e1478698879325ec22441c1862a150450d41b38382160c0d983c90f9515fe1628977036e15f601387ba87e7064c0ab438187022da41ee43eb806a1e5a103c2ff1646081a116c3eb045908f60d6826a805b08f42ba4025805a00920e7c1cf00490bce179802484a30fcc012424b84a200920e9c24b03a500be0178024804f009c01241ab835600922adc8290049152e3fc80248017002c0124547922200922a0c8c5004914c645c802484eb09d4012452b8b720092294c6c9004912f625e80248093012401245278cbe009228ec8b50049130626080248a33092c308450d91ca009227ec6d50049133e267802489e7190c01244eb953a0092273c8570049138e5b08024899b267c01244cb93fa0092037c06f004913265c5802487330e6401244b991ee009225bc9b700490db61b68024894b262c012448d8fae0092242c78d0049120e406802488ef246401244618ff6009222ac929004911263ec80248047008c012443384961932213c9eb0049109647f80248833245c0124413849623e203fc07f004901de03b802480eb01d4012425b84b6009212ec25d0049094e129802484ab0954012429f853e009214ec29d004908fe11f8024847b08f4012440b8b3200921fcc59700490fc612585a480f701ec012423b84760092151c2a300490aae12582aa84d309a4012426784ce009203ec07d004901e603c802487df167401243d98b3e0092131c263004909ae1358024839b073401241c7838e0092152c2a500490a9e153802487970cac2f643c98b2a06cc1ee41e58636079422b43c1851e14ba13cc3d9004a098618a8650846f24c4109c3d90049060e00d84f707f210c2049c2e70126060c4254209846e009208dc241113500b613082e714ca253418d80df099e24640ca807f00ba00b408d41f9844a089c0348090834709e413d8a64828311b43c784630f2a11bc38481410e96068c3cf8a1f0e5608243c441a388c6068a0a0c4630f2a271c0a084630f2a24842f2879a832f06f433b414188c61e5422d879708da1e3c23787090756159c42080f705ee1d2c0a087530426042c2e881f9063214b41e08563032e110a0a0c8df0bca178c240879b0f3e06f40a0421388de1c2422d879708c61e54236878f05ee1d2c42086cf0ea60f2429c85370f3606f410985e30f3e0c54185831710090f26237870908b61e5c231879508da1e3c17b874b0ace03dc1d583c907960ec41dd87010722076c0ff828d0f36026405480b516ee0e96130802485ef21041d580690a76069c493882c859f00d43ae80650ea909963c480350e9d08260678bf4837716bc009411d8c062a6a04ac1bb0fa5015e02b811d0412152415b89410636004c2d4846308b6025413282cf12ee20ba167c1e3056e17941f884ff053725dc423426592ee20e2104c047134e00e20c2c1bd14ed04760f1897d12ee213c02b84630f2503fe237870c817f11bc39140958c7218ba02bc2b712820c6c2f781e3059e25f417880130b5208144bb809501fe015c31984c5017e2e7439140ff909e02fe2f18a88812b25dc0f182b712820c6c4be80130b5202540cc80bf109e09641b385e105262b4442440418082009204ac31b012a23c206ec793109d02fe0f1897d056e25dc4a0831b002616a404ac62f00af225420787d080831fec1b3401380260a6c02081e30a921a5c012854101fe277c26288650fa606ec02b8259109d015e0cc8057109e211c26289e509ee006c06e83f91516165c41f883d0c5a1ddc0ea80b504c9015e2f08849107a2064262877706720d44316801b015207543db826680a3047405f811e808308242a0854903c6015c10782e9052a0a6410680510bde0dc4294887b0082057c20c40578536004c08381e30a9217bc0c28529012a17341da80570cb20fba0c2c5410412102c009829b033208242a082e90526014418d81e30a920d9c12c840f109e0614087844910750ba641c85e11069082617481e30a9217bc2948013020e0a6c10480950b9217342c583b5084e196402b409585320252104c209115d0ba6009829b05d206642a481e30a82083c1498297004a0bdc41a802313ed0bde2f7854903c614a4020820f052a014443d815f0532021c106837101d22d02174c5410f921f3422c88a4853717bc2a481e30a520e8c43d80df08a6116c2a0846313ee20d2028c54915c901162f2882e80270a6c02281e30a9217bc43d8371007a004a022c1e30a92039443d40138a920a6c0f180510bde011415d887b15ba004c0718295082501162a481e300a217bc15d8371008a14a443d850700820ba41d380e3052a0bda174cadd003e1a3a14dc29b05d20e944328723058e081417681e30a921c3411a8315062e1c2c01287031002064c2078a09021e1c9418d80df10760d8426388fb0ff50ba61d282af008a175c17485e50e310ba63918a3309160ba438188bf0e1a0094179870a874b15041d2429b8a821c7a13bc3ab07761a840ed85a913b504b627f85af0bea25b442a8277074e))) (q (q (ReplayFast.packedGroup 6 0x1b842f28803001e110c1cf801d0482007c18b84890429006600c87c084830b4400784430bca262423783f30f81003e08382d10bca200c440821f100e1f5400789e10d3a034c00f83170041085618b895d132206d41fe8b0d092e1f92007c10705a200ac2f288031102087c40380f308de131c26284d30016003c2fd862312ee2c2c18d84270f5103ce3e082d108de0064005821f100e17942538215062e0c2c18a801f0f52064c03e806f01e6055a10ac5fb0429087e2f182d083fb07f42504215926a200a044c31d05590066238846f081e0064262808905a210340478215043e126c253800e843f103c39f84f70eee21642b18632842b15841c3408988de087c00cc45f05ae00642f188388033117c00c87b105ae18041858950803311bc2078107066220f416b8881146202245d88241042a126c00c4089811228c2056c20910b20122044c40f01120a2421980ac8033129c00c419f8a0e067a080c01502021a22177c31305bf272c16242d788d6205a165c4d71109077e0ef82ee857b1a6442542a997062c4c15e42a188b21e5a140c4db125d09e60cc89f084e712a444842719122116424e84ad137d09be0a485470045091617382a106c108f609d83e08467270c3ad422583f61d6a10cc2810fa1083e13a81cd074907b601c874e83cf2d0c3e641d5839a13aa0d7c5a90f39041646c801e80c7018c028810482d70a8c1b540dd848a058c16a40cf86f60296240848f08860256067801e80170294392846b00160abc15f809501b905960d788ae814b05944278a77014a1d9c4f6800a82cb02943b380950fea1bfc0b280fb106105960528767001602544f485d2814b0594052884e82cb178442481650fa622540b541cf80c614920b2c16508c620c20b5c00b02461eec5dc82a315de011c00f416590e2029600582af012a0afa005c7d302ca213c052800b0f421d9c4a98a1f1042007a0b2c7a100161d9c16f87d2814b05ac44a87d30f42002c3b3816b104202940b2801e82d7073c476800b109e02543b381d5109215940b5801f14aa0afc41885d90722183c1cb82c482d71f4c427800b03aa21243b387a10326079c187816b0f75079e170856507da0a8c592868a83ab02541978bb30fa6007c4bb81c30af9073e00587670f4200a43e941858956007a09fc699023e046403188ea804f0c4427c400b8016007c3e981cf109e009c00587d3039e213c09f8a76804f009c3dd82b1030a0b020e7c01f012a15fa005c7a1039e213c0ea830906261f4c3dd84bd0656002c3928427096e1acc00e8a770ab21fd437f81bd0582177445985150aee1f9c2398b5d08de1c520eac1d5160621220eac99b039f1fd437f82908373064c00f413f852e16240dc855510e61724077c58903722ddc1398581036216dc0f640bb8e4620e45a987b880bb140c0de88e6803f017400f874480bb073c02e87e10e4e1d042c283ae81670a540f6405d839e1d0439780bb0e5a0174381802905ce1cac00f874512e615040418477033221344a982091461020e18d845706b21f7406f81d4803f007c165405d8e5e073c05d872d003e1cec02e831b06620cac3a3872b027e1cf445485fb03cd017602e872f039e02ec17f872c80bb1cbc0e780bb0e5a1d0402e825705c202945a182d7054607cc05988dd0186020a060c32505a9017608380ef0e56073c3a0801f0e7611bc02e8b0b03cd017639781cf01761cb43a0801f0e760a8c02e8747027e1cf4228845308fa223c1d18483018225b425385e30ace110c3a2837b13120ffc11e8b7e80bb1cbc20787ed00b9081e0d185c904de09c453241e78bc61d120f1c5e906160ac40d241d585ce231a02ec40f00ba1af405641cf803e179439d41b387fa079c0d941338a96086427941318cca1ac203cc2fd05fe082409981310132120c13a807904d5070615181ce83530a9c1b040ad8662103c42c8631035227e202ec331081e146200fc05d0e8a1cc4361872f08c6007c2358703033209e200fc59700ba1d1439389770e5a07ec23180ad0e8e0524397801f00fe06643958023027e1184153873d09b603dc27b86d100db0d7403640ad8b2e01743a287310d861cbc0ea872705ce02b40cc840f0426070432840ad8e5e075439380290e560abc02e8745003e122c11b88bf12620654426872d05461ddc2b180ac83ab1cbc02e874503f625dc396833108c6066420780230c6206a626c846081f729cc09c8232815b08242de407f8332112202ec0fb00ba1cac00f872f04ae1c9c2ac8597097a0b8c1f3869680bb01744f68b1080bb1c9c39782af0352165c160801f0e4e03ec0d6805d03862c4202ec2e7054611dc0ca884d041202b402e807e83530abc07d831b08ae299415481db058206b40d482e70b2d06a600f8b19044a14ec031873508e21c0a07dc72f0e5a17843a08a8501761c9a00fc72f0b2a1d1439886c304c2007c2ca87450426165c00f82a309f61cb42ca8199109a2274104809d14621d1a04ec61b12a5007e27d872d003e11ac381844908c6066200fc01f0b361c9a00fc4fb0e5a1c9c2cc85490b2a1d1436187470b3e03ec395801303c6043c50481a302be1ad419486830d1a19a42cb8107149a1df4490863d041e007c04e860b0b160e2421f40fb97e207642ce81a9040e03ec0ea869e8b3f13ec39687470e4e16642ca87450b3e) (ReplayFast.packedGroup 6 0x151c5c885610a9620ac22c88350502151c259858f08c21e6c43283090f6a12c458d84cc8483048c12081e68ac320ac2acc46b0e3d151e2478618896715644158547117a12cc30c45598a8e22f423187148a8f151c2a8c5e30a97118c4154547893a18622a0c03f098914e620a807d02ad14ce03d86b88a4f150c2d788c28a4b093c0938098883f0d7c0bf818f08c2107a28dc18f013114661b18365053e2162283c19b15750d161a2850683e30d0c0f84507824e0bfa27ec0770131119619b83fa879b0f9c4ff432984a20ffa0d4c33705c619d40ca81a881df0cdc33a819505c606a406880290eca0b1c077832884ff0cdc1f1836884171bd417186fd0415085603d80cd02ad082e08c8b1d09f90826014876505c6034414b81b70416076c4a38b510f7107c610482fc82370034566827f167104563b28807108e04542b281f0822b211c3b28807023607dc3cf81db042903462a185590aae1d9440380d10e4604540ed81f70f3e0f3441c821588ca159a068c557100e153442385590eca150c06885390fa201a4234879f05ce066443a843500a2037c10a87cf159a07243b841158a8614e42ab8807063220e422f872281a3155c40385430a72045406841f18632046e41c85e508b220ba08ac557100e15643b2854d108e150c0ed81f503e207dc3cf811b00d21f44173884d0382253406f8115048e033427ec0c70ee1046e391854d108e11ac02240d1863203ca064c46d100d02fe41780290f3e025405f8247054502fe417836109fa02fc06480d1032a046c42644fd86c221640dc8b4f0f3e091c28644fb805213ce457879e8387211c16287d103860a8c15f82b1055e1ee43cf82e116a22cbc19581f306c2027442c44eb80ee01ec22b84b70ee204ac12744e585620abc3dc82570f3d024e31d809309c7143404c44e19662055a26cc4d9094d137e22d87b089b326240ab4417882e1d3a26bc25108091356128844c85a30b442338712899f1d94009879e89970cec19c8098898b0cdc1ff42db939622ba0b9c56702e61d5a0f7c12f03b1079e173818b06d5042e172892503de079c08582da83cf13143e08aed0bca079c47944c5858e081422e8264821703d408584fc8987094422844bf80ee054a25ac4c701be1b42129c15304a60c0220bc2c50f7a1b5c0de87cd082e1f4407d88a4896308fc1f484e305fa05b409a44af8196034c39944ab86820fea253c095030a110a207c3410ae6103a181c23b0a6204bc18144a3824e0c02207c341001505ce0b9840e869b04ac39942cb8b520fca02fc05f019a047a143c3e1080a14b412883ac80cf019c2168077016d04ee0ea82ff06060a1c165848500fa11cc09d81528597114c23f82cb069a00fa0eac127025604bc13a85310e66018403d81d50132064421680b6878310141e083fe893f03340638732893713dc39f8181013104ee0c8864881b704ec06d414f827612fa09ac13b026904de09d813681af04ec06b401f829e007a0a9c153003d06060c0801e8323064400f448f8962007a239c4af003d114e24f801e82fb05f400f417f82fe007a03bc077003d01ee03d801e828f051c00f40cd819a007a069c0d3003d063e0c7801e8313062400f418b8316007a063c0c7003d032e065801e80fb01f400f4415896a007a097c12f003d05160a2801e825304a400f4127824e007a095c12b003d0d3e30d834e8823186c320440f8c361392206c61b0b85002e31a800a880b18b400543ff8c62002a1fdc62f00150fce319800a87cf136400543e3881e002a1f0c56100150ee62dd800a86870d0c0054345868a002a19dc33b00150ce619c800a868f0d1c00543498692002a1d7c4df00150e7e270800a872f158c00543318662002a19bc33700150e26315800a86830d0400543878c72002a040c20501010c9e2fa83b883ff07fc27841c78bea146a099c1c7026506360c68326827f0b9409f43298aa210520cec2e303390bce2fd862082b70c940ad42ad85c21012035c02900d5085e171821683a3074452d400f88e2003a138c4a904e100d601a8763088a0eb2144c23f0601090e121801e807f1354005403d807a00fc4a686ce80eb022c13a8075039a09aa13bc46d0ff909be11f8574824b00ac30082b1024900ee01d803f04190946262800a8497224c11e826f108e0c54185831704261ed400f882b04960942137c89305ce0964390836b04831ed418382a2847b00a410fc8650f3508560ed894c804b076c2998024834b17ec5c781a483ff104444c41a585e6007a0abc157003d05460a8801e832707fc2ba40f388b620e206ac27706320c6c1fd406f847a007a00ec4a3003d0066007871300321e3c00e875505ce1b144bb87a901aa0c5c00f818b099e01bc137831b08ae0f8c0e740d5803221943c7401d80321e3c4e180190f1e0abc06a87fd115e06f400e40d5801e1c4c5198463003e066413780d48033006406ac9770f510066007871300521d544ce87ff08b607ec03f400f843e201c23782d1001e12ac261801e801f087c40380190016041c00788ef0bde03cc168846f055e1f0406a85e50faa1b840d2880281ab0c5c1858315003e1ea40c9824b00de149c265869c801f0b44007801d8bca200a007c21f100e003c0068015020e03cc168850b073e110c06a8977161601bc3d4400f843e201c07982d10faa)) (q (ReplayFast.packedGroup 6 0x7ec040c02100360f8c1a5808109760d243cf434b87c61d2c382834985c606641a440818042006c1f1812101021c2419b834b065e0f760dc8366869715541f1829308c20f9c1f985851451020609081550036066409083e3010214641b382e308c20a7c08b83e70f2a052424d408186620cdc3c38ab7174d00861a580210976020458381208103048400d876507c60f742aa8aab078201bc1fe8081100d0ff60cc83e30dde13dc214803f15150f7619889470f710086010834b82420d2c4f6876487830f841fd434b84ce0d2a1dfc42d0ddd0d2e00d82c7022e04840dc83e306961d6c382814904b606e41f1833109960ce41aac07702ae12fc063896909350d2e2aa81b907c616141a5836705970a4c23085c907ce0b2a1a5c1b906620cec2308023151a27a2106c3e3033202ce171833706c9015602a89dd016608321a4c27f08c20f9c262434590b20d9a1a1c3e3066207c442c825a822f006c0dc83e3022e0bb4024835506d5045e0c2801b03720f8c04a8343094e13c40a883bf022d0d06171841e851f0f8c198825a843b15342c283fd15d22b5c309860f15ee12441ee401b803605a60b4812083ab0d24487416d820a0d0a010cb0b0241006e01087d10bc600843e888950242006c3e3828f02da0e140ea878908b21f2412883ff123e11420b6c8950056153424786190aee1a8c205846714b200fc23f83c10f8206b420283ff025e05b429d83970b5209d404c8833043a0d2a132c45904c90a3e01087d1112a00ac090854d08b21f2412884d707fe0ee42d4828f102a0f8427f83410f82176c04c83cd0746148a1a0c3b3011e1132010c02104cf0cbc0904111862e106a010c0210242006c088870d0b0a29a43d1826708e204ec3e04267860606142128341068a0bfc04c812b00ee064439980d302ad0756255842504ce0d0429781df07fe0bfc1288b22822300840c28609024204140c684a706f60442010c7c703aa0c5c3de812108ce00820eac7c70036048423387c10b0a1f1c304821914d21e8c18181d506b6041424f81508037006c3a7441b883625740da81c509122c341fe87e4892f102c537441b892e1644309401b824212cc27e87d100361004235841a803713f43e8841b003611643e483b9912a094426b84f70b060ffa00dc895037a12a440a87c708b21f2412884d707fe16a41f083b9002614fc34c87890f82006c1a4863e89fb1ef436b8290896712cc3a744bb88021c8a259c1210aaa12cc44a848f0c3215dc53f44b38fa20dfe09083518b0a154a189c1bd0aaa0dfc57c42df83e20d1404c411789ee045c128894a83a7055c0f8834509f904860e988470242287c0e9884702420c5c25985fb06a20b7c3e68313154e12de170832b05362d3c42c44b385be0d443e683e300130024251c33705c2276442c43518f36074c423817102410c1e07a846085bf1d840e9884702421fa437982908243074c423830705be04841a887cd066e0b842da87b5169e14940c78afa86a304840e9884703f61d82183c6c502410b7e3cd82af03a6211c498812085b706e41f1833106c9073e18d81cf0995099e1a084268243099c16d812103a60272133c1d3108e12cc3e682670513063c0bf84e284cf074c42384b305b612ec3e681d3108e1474144830708ae0d44240801d082a22f403b823f168e099a144c7cd06ce0a24230823b09450b6e3e681d3108e0b6c0c7817f013207c425942db83a6211c25984bb0f9a0cc425b82db0f9a12ec29c8331096e0b7c00e8427117913660c7817f03e20262144c4bb0f9a0d9c16f801d082a118445e8127051112ee3e68121105613640e988470bf628740d2830b0f690f161d58863078a12ea26cc82b0f9a04840e98847029213642b587b489b320ac1988559096e062c29984d886ab0cec230429b85460b841b041218626048414d882b030a1f340dc84b705bf136416dc0cb01a61ae2090c29b105606140e9884705b61f341f185fb03720c6c1aa83070f6a0ac4185811f05be1e6c09087c485bf1c7c0e988470bf60b7a08fc185012a129c1a1811f023205441df80c312d213d2183c30708ad0a6e3e681b905b6074c42381490536008c3da835788c20d5c2a8c12704a514ce5df80cd0d7113660a88157025614ca259c9770f690d0e0c2809509b10b6e16d831385361ed216fcae3115220d214dc1d30535048609084be85b71f340dc82db10560614183845705bd0c1e03b84bf02ae04bc09580d30a621ae216dc7cd0a3a074c42382db05bf0d9c153829f0a490b6e1a8802284b70ffc1b383e708c1093e24788950c32041427b84f107ce2ca421683f101320d0c5b541d383a61f32058c31b148e02c2107c12f041e09020e9c1d30aa20962120c12f097e054c22b825b060108f60978563041f063c12741d383a61c7c237820e83a7074c11e81d302461ed418482408497094423c420f83a6092c2f18560801b0034124820e843f0cc41fd41d383a60b7c2f1882b0ab2074c2c7821e83a712cc0e9846b09660c1c3da83130e3e062c35b82db0f3512ce2f1882b0aea11ac259840b07b222f42f1882b0e3e118c227c49d0332113a2bac5e31056116441a42558a1a2fc4195885904aa0d9a2b9c4cb07fd158e286812f097e14922a5c4f7098e16ac01f44b38bc615842a585470966048c01487b5008e1e6a259c54b0ec2) (ReplayFast.packedGroup 6 0x9e2c28ba90316045c03a874d0662009c1b0875505260eda03ac18b00e9045e3ad87af066211da03ac477012a03142658539085e01dc31b402d8012009400d81690042048408b80750e321c3c35f80b3005a1c2c19884d90a720bfc17e812f047e2402016c30b005902ce4bb840280eb00940b4801b02420b9c0c5875b012a14e43f58a690e9a0cc418180b306ba01d4240801d159229bc241823f0d5e01ec25c40b386620d9c15382de804b05a400d8009024204dc2f180b3004a11bc102872300ba27b43cf82e307960f22012c00908de006c0b481370bc61d9415180090e46079c0d6802503e20322012c1370bc6006c014879f05ce05a4151802503f107c629d8be883cf04dc2f1801b0eca02cc090816911ce140c198847703e221320c4c07d081102ce09b85e3031202cc391418982d2006c09b85e30242062c04a81890eca15540f3879f066e13020f3c1370bc6006c0b4809503121d940e7c9ed024106561f084a08313062c01482e708ee073c3cf4137801207540048593024204dc00d8169070e062209bc01b02d2065409b8008832b0b9c1c3816b094a065426541d588c620ba0e9c9ed0f3d066e15181e68313163c010817d93da1e5209bc4630eb5039606f80e50ace20e2099c17f0a3504a63ad80290f29040e265817f06c9035e1b1836b031e132a062c0951485006e0b4801a816b0ebc36840a782fa04a40a8401b814e006a010c4630011006e0048121004211bc00d40b388de0022016c02d0585006e23187c70fa22b4c38680950b0a153453487a300360b7c03a8539054a01dc240801d090a2b2425c40a987b2125a010c021014f20dc00440758036074a016c8230701009e04a801b129e0b7a010c12103da1f443de86d70221006e0c482de802b25640ea834704f9002600d801500120f8c28384cb0041002600a801b001200861f180b307f5002600d83e300120cc4265819b002a0dac05a80a700420cdc00d82a706260482010c48f02ae009c0a9401582d2002400d801505ce0f8c09085e30042094419483310676132c19c835300ea186427c840b0152003401680b7897e299c0ab407587c600841948331005a123a010c3e305ce0b840108221062200b65b3850280430f8c2f182e708020b84198833b09960d4c08180210a06035c016873f05ce0f8c2f1833109960d4c01080d705c20cec081849d026e09c42058075018a04cc40d402d89960cec198831b07c600fc1c48137005a18641ec840b03562d4c4df402d8c2e031403a8271005a206a010c48f030e1cfa00ac01b002a0b8c004801b07c60cdc2a08465065213141f38021016e0bbc01040b7891e06e42a383670ade14841f88101080e10cc0ab815305fa25aa010c01b066e02dc0dc8859084a0e1200ac01b07c60084194801505d901061f183e709ba010200ac02100360f8c1ff803f07ce006c0108009033202dc1f1812107f6178c0ff874b06861e540de80150b12153c127878e83ff006c01083e307f600fc1f3801b004200240cc80b707c604841b38283055602d458381fe802b0bfc17e8135002a10ca0ffc48f03fd02de00d83e304b50086176800900360f8c1a983310242008414580b7089e135c1dc888d091e140c18682a916860adc1f0887714dd02de010801b066202dc1a1c413055102de00d84cb07c60a2c2ed83ad001215a40108353066204845a183b107c202dc247854709f22ca41f8428b8042006c00483e309960cc4090825107120a2c24783138a060c3405b82a8851704841df8b4306f9008600d810700120f8c2f183530672132c19881210042140c14585db008e0d2c3ca878f06120c4a145c5e304a202dc1508794822f153409040b7808e140a010c48f06a9002600d83e300420024090801b016e045c1458aad07c606e41b2428b822e02dc00d802107c60a8c1ee855b0709045e05b801b00420f8c28384ca8157241c05540b7816e1e7c090801b0042045c0408aad0036008405b879f05ce045c040831107090206145884507ce0202145c3e307b9088615183dc822f006c18d80b700420abc17387230bde17e441c8117059902de010801b016e0b84251827f068a0a8a05bc0b70042006c090822106860a2a1a2c1210a9a02dc010801b03af0f8c0eb836886870f8c1a18b0b0689075e14981d6868b0a8c2ad434385ce2c2c188c3e3015a0bf2110c54d07c60f7414982a303af21141f383f30b52230a05bc0b700360cc41458120816f0484585801b07c6008419d84cb03ae141c0cd8845024215342c280b7083a171c2d48404816f01dc27c80b708e6088413583a50ae21682031c19b00c50b2e274800e83af006c198812103ae0a2e489850283af048400d84cb03360cc45858187030a179a0c3c077097e0c440ab40ef95c61e52059c18706c902061f183fe80c70b9c03140218042020400d83e301de0ffc1f180b30995045e06f84c281df094422f8838810304845858081003604840eb85850a9a0f8c077811683af048400d8585066229a43a6411787ba0a2c1a1874c810304842aa801b07c61614040833701de0f7402e8425068903be1f182ca8103020401040b383ae003a040c121020e006c0aa8ba905da11ac08b82db0f5d008600d81210042020405984bb0f3e2d0c07740b3810202cc0fd87048167008400d83e303320d24059874a8693)))) (q (q (ReplayFast.packedGroup 6 0x1e7c3c5878f0a2a195412c85770d26113c38a83a7149e25b442084b080c300dc249848702421554025819902d206f402e89ed0582112436785dd05660ad43c581bf0a2a15e43f2403781060184090854d02d2012c05e80ab055e066400485e9024221944578459061206b40e28503007a038406587510eca1d7412c844f006e12b41c18a6f014202e425840cb85ce0a8c23b831b08ae16cc5324061809605a424a80bd00c202aa05ec19900520b8c3b2825906bd0186025845900c102ae0cc874b0f3e0b9c0b54061892a12040b48121008e140c055875d00c220e2055c199006e0b9c23b831b0156115a01bc76504b2113c01b40af854607c2030c2a304b22272025c061001200bc36b87bd0f8e17a409080af0e9e153406082af115e011c55a80bd08b20e0c3e480e1014210e4069843f019614440ad804a81c300242f481210c0a10dc28785de81a710e421f846706f608e43e040bd801200bc09087c700c202bc2a680c1008e0abc55a8865115e1b5c3de85e9090e124c09e80cb014210e405e80df01d21f242338aae814304840da800915ee13b43f287e70b5a047453085c701421f0a065c2af02421534004802f0dae1ef43e385e909fe16bc36f8855019610e455180bd0c06039c16480e90cc229d431240cb824213fc0da816900122bdc3f286790fce180c118856c818300bc13287c6817705c413240af80c2002401786d70f7a1f1c0908555037a119c3e088af0f120b042ee82b3056a06fc32a869308b21f241d380f912da159a041c00915620482030c02f009b0d6c3e3404b82d2002409084ff0b5e215416a402f81062e34041802f024205a402680af0332061404a8061023e0b8c02540af809a00bc0908169037a055402e807f0bc613ca056c423075102260908555001216bc43980f10dbd016614c8058809b0134041c37f005d013625d8121005e06f40b4824f01060b1c02685e303fe013e48487b8809b0ecc090802f00122c3c0de85550bd210f447385e305821bec2ec85dd0566058428b85870c8e013402782950b8a188430f816305f5020e0178121009727b44e3402f805e1d3c017804b033205a42f1876502422ea4197874d030a0254030c3030159012e01781690bc61d940908ba9065e1d340c281b900960c0c0ec80ad0256034c357404b805e1c142f1876502421b1c5d4874d01ba012c21e874b00c20c6c1c5845f0eb9012e017800f0e0900de0548618805f00dc0258121011216143048009010600bc52e8628805f020c0348169015e0b94085845515fe04fc39981cd005d02be0418121011205a4197813a81132e34041c0bb04ce020a025c12101121614004804b006e05a43de86d71752031431480dd0f46061407e813a81132e34025c04b01120304090858502d200243148ba9147a0c5c369848101ba02ba060c0890242012c0048037087a2e0c5d4870b0da61e1c06e80c10a7616a43508743038d02260b484b705e204840258585001200dc21e8629147a0c5c24081b9007a037429d8529015a100c04485a903ce030609080090b0a15340b4820701820182056c1570886054403d812b06ed022606580d306f20ec2030c2af024216142a680090bd22ba43148317147a0b344c7811d15c60384071847509a21a6c3558af707e9012e0048169054600dc2f1804b00c20e143dc82e1016206e41b0404b82d212dc025406181120022025c4bb02421534004803702d2178c37d87f10f3e0abc55a804b09fe16bc4b6885503ca0e8c072832505aa15dc4ca85e30546098c11d80ad021201e43b8806107260f1c2778442821313245df877081cb2b8c1c688388097002409080370bc61fc437d81690bd20a8c29d80e50a521f741928323009606140dc819103d5012e4a681db055e2ad445781ad036a08a409b804b02f2042201bc03702da04445c6416d806e04840b680830b0a21bc004416b84b205aa041c121005206640b482a302e60c2423b82790a060964041879e806f00dc127c00f097507fe0c281b90bc607ac181819083d713ac0ab41918196034c3b840898bc602243cf41738012178c0e14037824200242c285fb0c1205a449a8a3d09020c5c0b986d714ba037429484af03be090c0c8829d03ea03f41758443006e0ddc095864883bf055c0a8807b069903f60fb860914ba00242088317024215342f4858502d20c7c2d4842501fa14b424d844b098e2de40ef4173801217ec0908935062e161451e848102d206e40b981eb02ae054403b812709c507ae0908ba9001217ec49a831702d2003c20141e78196034c3a940dd824200242f4854d0b0a17ec0b484ff0b5e2cdc06e8a6a82e704845d4800f0e1502be0dc82e1053607dc3e2807706da061c0ab84f5019602bc20c88968223048436b87bd022205b20b3c10503190316088812081770b9c06240898f720c7404480ba826f1ecc04384ed0ce207ac15d41358a760c6208bc9d10a59040e2f18764818b062c06240d78b5218745e38534818716ac25a886080eb2d3c099402782e6009c3ab402d83b6085a013c01d08fa054200dc3370546233c12b81d906c2059c207847d018604d2004c00908de006a012c0d7054e040c230401b824200941a8802500120484569801a80432b4c090401b804a05a400d80090242008401680270e0a0a8c03a8ba90e1501d619884d906c1) (q (ReplayFast.packedGroup 6 0xe8200ec021005a009c0038009024200040b48029003a00e425e805d0a06088c3ae4075897a017201cc0090bd20004090844512be2674047805d07660b3a00ec027005a00a4090800102d20f2402e801d020500b60108121000200b40de895d138e073c016c0270bc600040038009005a2e3c3cf402d80020484016832f0ec900b6004800708b600040168b8f107100b617381690546001c004800101522e3c0e1830909f61ee40d6889d0196024c1ac80be804f001c2c985e3000e00240008027171e1c8a010cb8d003b001c0108001815200043e385e3003a0484016853d09fe00043e88007001202a43e38027147a1c340678512805b000401c8001000e02a43e380270e1a1d3c22d87c905ee233200ec39d000302a400e87df0bc600741b781210fe2000401681970ea100b600e816900ea00b4002c1250f49000600e87f100ea04841e983cf06ea0dbc00280010db60dcc0048bcb0f4a095c3a88555037a140203ac0090bf600743c580090bd20dd41b983de803b009c00e402d85c20cac03a829a804f11bc003401d804e024400e842b058e00240b480a903160b8c25e85e302521ebc3038113063600b41b0401d812202a4041801d0e31020e0b48083012302a405580910bc61c62048c027024202ac29e8007001205a4054818b0bc61ba43ca845b13da1d6c36f82e708ee2ccc09681db0f5e0ecc22b809100ee09b431b40ab804e02ac35f872301660372055c027015600242f881690316025405980c501820abc3b282e708ee0c6c51040c582d2001c0628008818300f406e40b38242074c0138921024102ae05480090e321e540dd80c8804f05a405480070012009c055842b03160b8c25e80290bc61ebc3ad802d06c20c6c199833511c2209c13e82768157009c05580b3003b1c8c0b4801d080608d4436401d80121afc0b4812103c61c2c195842705120072059c1690107001c04180088157009c0b480a9000e002438c8083813a0d02013c0270bc6001c0b480a90e321e540c5845b104e020c3ad8477063629940ed81350ffa11b40034083824202a40be402782d202a405580830e321c8c38280b3000e116c38d80a90e32009c471401d803a14e40608150804f001c00480270a7605fc0c788d50631020e0558082818b03143a5408382d202a400380090106031412f40838012001c22d80c902d2020c062875c8107062c04a80070012009c270848101050326054800702d200243ad80c5813a066a055c0ab039e1c22060c12f1201007620a801d120102ae0558007001202a40c580c1105e20e404a8027019103060c580ab024202a40038009039e1e543cb80950b0a009c51e848109c102ae22d800680ab19a402a864e8153118c003408984d601dc025405583ba0ae4076402d82d204841498461005a2b42027c1b9006e0f72025c50d0a4900de2a88460805f0c6c22b898f085a0ef2003c121009e00bc02587c702d2001c01b87af00fe05f201bc121005e012c3ef86e9001200dc0f1882e806f001c01b802f00961f1c0dc816904b2123c354834107b2102c3ca854b0f7d001e090804f0aaa081401b802f00961f1c3ef86e9001217a40b48719015202ac4178b99147a02240d881bd161e2bd4531816107ea1a6c2ee8475156a263c00384ed0c8e19cc02c87c300a902ae0dc8259091e1aa428e825505d902a6027802f13c5013e017804b0eb600dc3e381b902d20484004804f02520b9c0b5882f0b0a18a4546807b932a032a027c04b005e1d6c38c804f015605a43e384b701520024417803703721ba451e848101ba14a403d800f13460b5a03dc15702a201ec058c12b0dd502ae017804b0eb61c64027882f02422ea43d740a9809600bc0278b99105d013e01b802f00961f1c0dc81690012096424782f90d5208843ca83d908160c6c3df823d01de05d43d78827069e2ccc22085ab09a6023406b843109f1012e02780370156041402580a90fa2123c0b480b10f462a1409040ab86b6012e025804f82420d44054404b806e06e4054816908d612ec0278449039e012a027c037015204840de846b097605a4027825906822e0c160404f815204840de804e8153048405486d7018208740a48609015611ac0c6870c818302a4062846b018212ea062c009015200dc3e8848f0e9e05a4055846b097602c43d18b330b56110423384590f82035c3e440b18606127c0ef40ab815200dc082835a815300240548037037205a40908585147a1204055802317520a9c230874d024e115c12940ab815200dc0dc8169042502a601b81b902d200bc00480b10eca096424786a901520904544874d017a02ac2d584c709ed02c60048037037205a4062802905f20a6c25b84bb0f7202c42388806818b002401b81b902d217a405082e708ee02ac157816b06360b3406f843500e7119c403404b8f3e123c0dc879f0d5209040d54037824201cc01b802f02aa20bc02e8169009606f42aa88af05821e542ee832b0a2a109c2bb82730d5101ce01b802f00e620bc3ef86e9018901ce0258169005e00dc3ad82a304b20be413c879510ca1c644578309035a1ebc26682730a1a21641658072810700245958120806f020c01b80a188d612ea030ca4b060e0d8201bc083024200dc2aa800900c2050c025819902d206f402e89ed08b2119c16084490d9e0a842ee82b3056a) (ReplayFast.packedGroup 6 0x136c07b806d0305000e00b81b9003e0034004802b0dd21e54417875b0ffa17ec2ae881f004e000c01783d507a215ec08e8a3d00b2126432987c2805f0024374814d020e15740ae82af00620c940388165005d00c600486e9029a041c2ae815d055e29943ee81dd01d600bc0384003820e15740ae85fb055e002437487df104e00c40a688a9064a01c4017800300a900be348855d0bf6002437487df0156193c2ef80b9087600bc07282f500a602b2038c65b0cda021c0bd805308460a6402c80a30b1601c2018c5fb07aa15ec2d6811d00b20c9c1928130805f162c51e83030902085437540278eb61e543ef81b900560bb438c814d02ca033c013401f801a002401787c70fa2105c18a8a5d003e0cfa017c02f001a1b14021402f801a00ac00b8031005e1e7c05b87b9018621842d5844701e102de004882f003e02d622c80f0805f06e4004802f103e008c23082810012207c4bb8a2c805f06e401780898292008c01bc2a708ae00da017c0090f2a01e4017845308e61efc246826f0b52279c179402f801201e40dc802f006e26540444079810602a403c87be8137026c0254031802e003400482ed0062029e050882e806300240188b8313c628fc3a640318372002428e801f0062008c0a48356806306e43ca8719104e2b8c18d802786c2118401b812708a611cc2468300801b005c05a8027001a03343e880dd0122090c00480310f8d003600b802700120f8c00e800d03362e0c05385050f71029e18a858d009201de18787a50da60982024c67d0f5d003600b8027003a02d40068b83126216d43dc400d802e00741f180910486002415181030092031419d84cb010602a403b83a5001a0f0c22980b6804f02d400b8027014e041406380cd8f12250c3e840c7818e19ec3e840c780121f1c3e88031843200c2053c009004e1f1c05a80df002e1e243e882eb0f7a1b5c10c82af04c20afc0818a5d0062060412181f509cd00c6004802304ea049c0a9803104ba03ba013c0a7016a037c00b8027170606e42fd89310012084c0628a8d10fd029e00b81b9016a00ac053811105ce1b143cf84e5023e031c15e83ad0372037c10d83ba818f034406f80c7019a0afc4578771035e093208fc32d0489044600b80b5014e002436280f385a220ba067c31b08ae1f74310809b03461dd2053c1b900120a8c0628083015201e40538110816b005c05a80ce81bb29745c182be819309443ab40b5802e03240488243076602d400e8067170624c2033c3e30546088403384ca8193005c06480cf8fa219ec3c487d1055e24c409d40c98012005c0dc80dd01922e0c0678795046e1e7a06ec1b901be0b9c034805100be20b40498998819f037c06783b3040a001c06ac6c50425033e00487af0e320c74571882707561aea064c0170766032410286c5000d03260dc8205001204b415180830152001c03c80a780461efa03cc453041d007e18180ce802f007c03a8009002e118c3ca4017802e01e204cc459107101e600481d4802f118c004827700f200243ad801703f61ba43ef829101a6116c2c988270316033c3508479078a0c0c1cb839f030e0262005c18b0012085400580c712ee1bac18187ae8017062c004815102ae05bc03e80770996002c1f083970f7e029c04c40798282118c03c40b5840a001a048c39701b901e6004882f001200ac00b810d055e24c4157800900f215dc04180a90f7e0ebc04887fd0aae108453485c70f5e16a4198800a8123032451580b480f3040c15180df001203bc0628263034e1a840648091050a0f843758249066201e200bc075002e007e00488ca802f047c00b401981a6035200bc01f001204840798137003e002400b801903a904862bb80830152044451e848b0f7d031600481030546049407740178a62033c08182a301de0314131805d06ee08fc00b401f803e047e00481d5062a169c4328794803f002400f80f3821a03cc2d3830b034a137a00fc13507d2002408f81370242275c0a7847b06060064275801f018e03341f24137801207544bb8009144904861f48009023e048411e41358012164a013c0270f3d04be2408149117e1eba096c10305460222021c79f00861d92092c03104d5047e06986a101920a3408f4121971e25c4417411f81a6103435040dd83ea037208dc28701a6065208ac31503f616340104111810602a4545410b962e105a012c3e30049042618a8adf0365006623680188003046c0004007800e045201ac0350001040e1f6800081fb070400040f1800e0ba2077c52b000103b60e58000808b011400040e987b60002073c22b00010396003830481c711a400040e18ebe000206fc55f0001037637b800081af1d8c00040d38a6e0002067c6850001025e04b8000819316c400040c583a20002060c39b000102fe456800081670e6400040af8d820002055c0070a1102a61fc8000812707240004091872a0002041c3ef0001020628f800080eb1784000405d871e000202dc391000100e62b28000805b0f8c2a0402780b61ee2010c60f0c021d3200ec331010100262f28000800f142c000c001015205a40908027003a1f1c003879500ea04a2003c0a9003a1f1c0138009024205a400389ed0eb61b7c15182e703b626540fc4007824227b400e80a9000e116c41380270eb609dc05487c702d201a405783ab0a76))) (q (q (ReplayFast.packedGroup 6 0xc60018011001600b441780fd00620f8c1a084cf0b52135c05a40318006002c07e8765002200b4417801d83761e7c40980b4802f0044005801703f60072017c2970a4d00b604a8185012d007600180110016005c2a4801d06820f8c2fd800306820f8c17181b90b5e044c18d8a6b06c2131c14984610b9a03d420e811902ee051c27a401d801200440dc801d004300c43ca401d8022002c00b81b9003a00840a4808900d900860018009003a0f8c00985a900ae28243d7831b009e01041f9401d8376000a00bc02d0b1a005c01482e3062a18a416d8020802f005c016802f00ee0074363875104c100be362802c802f005c016c003037203f4004875b004602240a4829f054e11843a6806d0616180459986290e9615dc17187c5042e03d42ea8201023209a453581451245002e0058025806e1c8a005c011001607ec0dc8009004a00ae04489e2804b002401f8003040a0bb43ca81bb0049002e0088bdd00150056004875a8017002c0dc801500121d6c044808280172f740054017862a005c432874a802f0c542c686290c1e007430080090f5d002e0dc8009001602241098086801700243ad8003007a06e42a185eb00ce17ec2d78b370c3e058c005857705b9002e08180390102016c005881e802304d42318045002e004410280090449004600882c7001204a2008c18b0b1a004400483150091004600185430b1a00ac004803905ce01a408f87df0dd208b4149884502b20042015c58d0eb6016c18a80a50c25005e0c580090056112400b402b800603f4004875b0dd21e54504810f0026015c0dd827b02be1ebc04d86b4802b00e4151810305c2089c59281f30f8a04cc14d40118022000a005c00300720a8c081850d00960c0c1018832800701d4001802b002a002c08580030056005400581ec802b00d403480e2801700ac004800300160054016882f08c60832016c029001200bc016820c805f0c5c17180290012007c1eb819900aa09fa00ac00b0056000c01480150eca2e441e48072802b17ec18b8029001221f400f400b800600ac1718029001600541f182db0682045410440158056000c014800b00120054104802d862a2f8c112401580060cdc023400b801600ac0c5800305c617a400a867504120f2410582a70f7203e41b08607075a0c6c1698116802b1b1400483c900b2207a005c02b00060b8c014802d066e002c3b281a901a224b2005c0d3005e0cdc0c582e30052002400583e304fe0d041e082ab00de0efa005c2e30316005400589b100b3062c02c400b8052002411283c9025e002a023c18b05c601541b0402d8056062c00182e3001200b44178675011a022c13e8098805b00ac0c58003005a011c3628059804601561538674808f0024035881e805b00ac001802d091602741a08315134900b62f4800300ca0024086402b805a00ac00482d10f8d00ae016802b008e00243e380c91491011e01680fe806f0024549402d801200b454a402f872e07f2016c003005a0154023802e805b000c0158337001200b4023813507c60f04037807103720f8c001828f00b21312016c00300560cdc00482ad006e04d401683e30782052402e8071801224c4158891d07c60cdc25583ff17e20ca41f38101086501760dc83e3051e016427c842913c629ba01bc2ad00121d6c1128037007f01744f140378012207c0f7803e8057002401b802b0f8e06843e8402b806e0024001807101e60684023802a80e300dc09a800300aa01c2039cb670f7101c600480a680ab0ab40174037806e0136004804c806f04d40048003037201c401b80f30012015406a808680ab17ec2f4800913c601543ad40378012095c1688033905e08940f7832b037201e421387bf00de01f401b815702a609ac019812b01b101c609a8003055a01c403980090142021e4f1808392ee1d32039c00913c61d6a038c06b014206e4362808880d70ab4004882f044a01760f7832b00f2109c3df806f00ba10a40c4404783ee037c06b806b05c20eb441280e1008d015617080e8808f02bc58c403f81a600243ef86e9105e042421387bf00ba020c059808101da02c417f4019943e20ba00bc7af151a21b2006c3e3007e176c2b9400380ea000a003c05101b5000e00b8003000e0064023879f0eca240c023879f10ca2c5c18483e30f7200341cb821e808f0c5c01581710d9e1e2c07d874a8057002400f4019800e000c00b80190f3e091c04880470fa200343dc401982e2002452a8794800f000c004802b000e00bc4178073005e1e7c004882f10ca0c243dc8019016900be0048a55003f1f7c37482910eb5001e00f8009105e01cc10283b3000d007e00181a1001205c43ca400d90b20a3a001c017001a000c00f802f00120152017c78901a60024125802f020a105c10c818c805f29243e3401f80060034004802f003d014e0298224803f005c0dc83e300120a3c00f806d00df114c239806f02921efa00fc3e10152007a036c1b907c613dc02cc1b907c60f9c0c3846109960f7200fc1930235000e004801f0006015650987c6800700340048003005f00bc021805392861b3c3c58260805f1e54119882e8007005c0dc8003005e1e7c018c14912ee008c01b8786805f003400b802b003e000c03982af037200240a48023054e118454c893f12ee00dc3a689e301f6009c22c8aa0804f) (ReplayFast.packedGroup 5 0xc842e6400f8002001458b8166801b118c005c00900021f1a003c00314e61eac33882c5033e21940a581e8800b0134000c00b000e006c10680030016001c000808f000a13540008075100e117441c40058016006c0cc800707c60004007800503f6163418a80530e96184c0b88481012a13c406083f6800b000c01e800f0332003418d8331067600142308023002a0a4450480090041003601e800f001a1e2c3a58291002100360b880030a8606641f183dd00120a4c23083e707e616a400985cd001a107409784f8801f000c000808f0032003c00182e70a86005a00cc00305ce06641f18001011e0a8c1b4800f801e132a00bc19903ad003e26a8062800f000c00580070a92003c00b85af0376006414b81b7128e1a5c01d82110b9a078404f801d076a0cf42a282fb0bae058c535401d800202fa00cc0030b5e08142f58001011e01d440384cf00fe1ee4303845d0c3e03c42638938802f000c0078007001600bc00181bb0b5e18242a482050bd62cdc18d837100220c5c00b845d003100460cc800900220082007c00b001e0004127400f8002007c0018001000e003c00581bb0d8a0074012831700310096362800903721824102802b0066278a00ec03d052206e4004802b0f29003e007870e800f001c00e800108ba116440385e30ff900760058007004e1b14001819900ea0094000801d08ba1d52013c001000e007e2228880800f000c005801b0332001c3ae83eb16661ec403d86c5107209640914007803e1b1400185af00ea1d9401480070f3d009605e87650f3e040c59980cb0f71006600185fb0b5e17ac1798a6b09122b3c0428018803f000c03a8199003e02f43b2879f08ee0c6c1c6401f80120664000801d0eb6008c153802708c10076001847706362cda00dc0010012003c16887188033058c16c40178002201c3ea86e105221d52008c18b05c60182006c18b01120052005c4630002002413b400180ea0002003c0030a8608ba000c001001a005c004882f000e0262000c003001a005c008800b001216bc0008765099e2d9c5c8807f0f7100060148000801b005c0124001800600440cc800b00720b9c000400780220f8c0cc800b04a213dc446800d13e500060348a430002001a00bc0170012002c52a831710ca007c15f87950bb20ac4170860f0f5e163400d4017802e28340054017801200440058495062e007c31482bf10ca16341588795096e1eba008c0090016118c00c400b8022002c00b8031003a0f8c01a819d008500760018011001600b400b882f006a00743b240358006005c2f58011001606e4014803905ce01a43cf805f00a20abc416809301cd)) (q (ReplayFast.packedGroup 2 0x34001874f0dae1ef410c87d1001e03ea001c07500021b5c3de87d1000609840054003801200043e88219001a003c00880030016000400282050f7a150c2f58a55159e04e4082800700460e8c13a83cd067d00460048001001a1f4410c820508220004002800b000617ec2d7854301760414011829314d6) (ReplayFast.packedGroup 0 0x1d400480010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477452 : (runProg 6 (evenMask 217) (s2477452,get4 s2477452 0) p2477452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h10 h26 h28 h32 h44 h56 h58 h60 h64 h94 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477452 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4107,(R u1 Z7 1),(R u1 Z7 1)⟩,Z966,(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨(R Z296 u69 69),(R u71 Z1163 71),Z2329,Z3602⟩,⟨Z541,(R (R Z1497 u94 94) u125 125),(R u57 Z2493 57),Z3938⟩,⟨Z788,Z1728,Z2760,Z4012⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4129,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1010,(R u56 Z2028 56),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z344 7),Z1213,Z2361,Z3689⟩,⟨Z599,Z1569,Z2594,Z3955⟩,⟨(R u1 Z817 1),Z1763,(R Z2800 u120 120),Z4049⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4151,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1060,Z2161,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u65 Z418 65),(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2379,Z3896⟩,⟨Z680,Z1592,Z2651,Z3974⟩,⟨(R u26 Z881 26),Z1860,(R Z2855 u120 120),(R Z4067 u32 32)⟩⟩,⟨⟨Z183,(R Z1123 u94 94),(R u44 Z2234 44),Z3385⟩,⟨Z496,Z1425,Z2427,Z3915⟩,⟨(R u7 Z723 7),(R Z1653 u94 94),Z2677,Z3993⟩,⟨Z924,(R u101 Z1895 101),(R u122 (R u121 Z2977 121) 122),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4113,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,Z1957,Z3158⟩,⟨(R u71 Z319 71),(R u71 Z1171 71),Z2339,Z3613⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R u26 Z1506 26),Z2511,Z3943⟩,⟨Z795,Z1735,(R u56 Z2766 56),(R Z4035 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4133,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1019,Z2048,Z3246⟩,⟨(R u71 Z364 71),Z1225,Z2367,Z3752⟩,⟨Z629,(R Z1577 u32 32),(R Z2619 u179 179),Z3961⟩,⟨(R u65 Z849 65),Z1791,Z2806,Z4053⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4157,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1075 u69 69),Z2188,Z3318⟩,⟨Z470,Z1358,Z2385,Z3900⟩,⟨Z687,Z1598,(R u60 Z2656 60),Z3980⟩,⟨Z894,(R Z1868 u108 108),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4071 u32 32)⟩⟩,⟨⟨Z187,(R Z1127 u94 94),(R u44 Z2238 44),Z3425⟩,⟨Z509,(R (R Z1442 u90 90) u124 124),Z2435,Z3921⟩,⟨(R u71 Z739 71),Z1657,(R (R Z2699 u120 120) u124 124),Z4000⟩,⟨Z938,(R u101 Z1901 101),(R u60 (R u57 Z3000 57) 60),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z328 71),Z1177,Z2346,Z3645⟩,⟨Z580,Z1510,Z2560,Z3947⟩,⟨Z799,Z1752,Z2770,Z4039⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1044 u5 5),(R Z2060 u120 120),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z368 71),(R u57 (R u26 Z1242 26) 57),Z2371,Z3757⟩,⟨Z637,Z1583,(R Z2643 u113 113),Z3966⟩,⟨Z868,Z1817,(R u56 Z2813 56),Z4057⟩⟩,⟨⟨Z158,Z1103,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3324⟩,⟨Z481,Z1373,Z2404,Z3906⟩,⟨(R Z701 u94 94),Z1637,(R u56 Z2660 56),Z3985⟩,⟨Z906,(R u37 Z1876 37),(R u57 Z2919 57),(R Z4077 u32 32)⟩⟩,⟨⟨(R Z272 u5 5),(R u7 Z1137 7),(R u60 (R u44 Z2243 44) 60),Z3501⟩,⟨Z522,Z1447,Z2475,Z3926⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z4004⟩,⟨Z947,(R u37 Z1910 37),(R u57 Z3010 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4121,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1001,(R u101 (R u71 Z1999 71) 101),(R (R Z3208 u94 94) u125 125)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u56 Z1201 56),Z2351,Z3665⟩,⟨(R Z595 u108 108),(R Z1524 u32 32),(R (R Z2567 u58 58) u178 178),Z3951⟩,⟨Z803,Z1757,Z2788,Z4043⟩⟩,⟨⟨⟨Z87,Z4145,Z87,Z87⟩,Z1053,(R u57 Z2074 57),Z3294⟩,⟨Z387,(R u57 Z1250 57),Z2375,Z3854⟩,⟨(R Z651 u69 69),Z1588,Z2647,Z3970⟩,⟨Z877,(R Z1841 u164 164),Z2843,Z4063⟩⟩,⟨⟨Z178,Z1109,(R u60 (R u44 Z2226 44) 60),Z3359⟩,⟨(R Z490 u90 90),(R (R Z1390 u89 89) u123 123),Z2414,(R Z3910 u32 32)⟩,⟨Z705,Z1642,(R u60 (R u56 Z2665 56) 60),Z3989⟩,⟨(R Z916 u90 90),(R u101 Z1889 101),(R u57 Z2925 57),Z4082⟩⟩,⟨⟨Z289,(R u7 Z1148 7),(R u101 Z2304 101),Z3521⟩,⟨Z529,Z1487,Z2485,Z3930⟩,⟨Z769,(R u101 (R u65 Z1698 65) 101),(R u56 Z2754 56),Z4008⟩,⟨Z956,(R u101 Z1933 101),(R u57 Z3015 57),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4108,(R u1 Z15 1),(R u1 Z15 1)⟩,Z969,(R u101 Z1939 101),(R u57 Z3116 57)⟩,⟨(R Z298 u69 69),(R u71 Z1165 71),Z2332,Z3609⟩,⟨Z544,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z2497 57),Z3939⟩,⟨Z790,Z1729,Z2762,Z4015⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4130,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z1016,(R u56 Z2030 56),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z360 u136 136),Z1219,Z2362,Z3696⟩,⟨(R Z621 u5 5),Z1571,(R Z2615 u179 179),Z3958⟩,⟨(R u1 Z823 1),Z1765,(R Z2801 u120 120),(R Z4050 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4152,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1064,(R (R Z2165 u105 105) u108 108),(R Z3313 u124 124)⟩,⟨(R u65 Z424 65),(R (R (R u26 (R Z1313 u10 10) 26) u58 58) u154 154),Z2380,Z3897⟩,⟨Z682,Z1594,(R u60 (R u56 Z2652 56) 60),Z3975⟩,⟨(R u26 Z882 26),Z1863,(R Z2856 u120 120),(R Z4068 u32 32)⟩⟩,⟨⟨Z184,(R Z1124 u94 94),(R u60 (R u44 Z2235 44) 60),Z3386⟩,⟨Z499,Z1426,Z2430,Z3916⟩,⟨(R u7 Z725 7),(R Z1654 u94 94),Z2683,Z3994⟩,⟨Z926,(R u101 Z1896 101),(R u122 (R u121 Z2978 121) 122),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z992 u28 28) u148 148),Z1958,Z3178⟩,⟨(R u71 Z320 71),(R u71 Z1172 71),Z2341,Z3632⟩,⟨Z574,(R u26 Z1507 26),Z2541,Z3944⟩,⟨Z796,Z1737,(R u56 Z2767 56),Z4036⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4134,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1020,Z2052,Z3257⟩,⟨(R u71 Z365 71),(R Z1231 u120 120),Z2368,Z3753⟩,⟨Z631,Z1580,Z2626,Z3963⟩,⟨(R (R Z859 u89 89) u113 113),Z1799,(R u56 Z2807 56),Z4054⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,Z1076,Z2214,Z3319⟩,⟨Z473,(R (R Z1363 u28 28) u155 155),Z2388,Z3901⟩,⟨Z693,Z1600,Z2657,Z3982⟩,⟨Z897,(R Z1869 u108 108),(R (R u56 Z2882 56) u184 184),(R Z4072 u32 32)⟩⟩,⟨⟨Z189,(R Z1128 u94 94),(R u60 (R u44 Z2239 44) 60),Z3443⟩,⟨Z512,(R (R Z1443 u90 90) u124 124),Z2463,Z3922⟩,⟨(R u71 Z742 71),(R Z1658 u94 94),(R u37 Z2710 37),Z4001⟩,⟨Z940,(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3001 57) 60),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,Z997,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z330 71),Z1182,Z2347,Z3651⟩,⟨Z586,(R u26 Z1517 26),(R (R Z2562 u58 58) u178 178),Z3948⟩,⟨Z800,Z1753,Z2771,Z4040⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4140,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1046 u5 5),(R Z2061 u120 120),(R Z3262 u123 123)⟩,⟨(R u71 Z369 71),(R u57 (R u26 Z1244 26) 57),Z2372,Z3769⟩,⟨Z644,Z1584,(R (R Z2644 u113 113) u123 123),Z3967⟩,⟨(R u26 Z869 26),Z1818,(R u56 Z2815 56),Z4058⟩⟩,⟨⟨Z160,Z1105,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3325⟩,⟨Z484,Z1384,Z2409,Z3907⟩,⟨(R Z702 u94 94),Z1638,(R u60 Z2661 60),Z3986⟩,⟨Z909,(R u37 Z1882 37),(R u57 Z2920 57),(R Z4078 u32 32)⟩⟩,⟨⟨Z284,(R u7 Z1139 7),Z2276,Z3505⟩,⟨Z523,(R Z1469 u157 157),(R Z2482 u108 108),Z3927⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z4005⟩,⟨Z948,(R u37 Z1911 37),(R u57 Z3011 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4122,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1004,(R u101 (R u71 Z2000 71) 101),Z3211⟩,⟨Z334,(R Z1203 u32 32),Z2356,Z3666⟩,⟨(R Z596 u108 108),Z1553,(R u122 Z2578 122),Z3952⟩,⟨Z804,Z1758,Z2797,Z4044⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4146,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1054,(R u57 Z2083 57),Z3300⟩,⟨(R u1 Z398 1),(R u57 Z1251 57),Z2376,Z3866⟩,⟨Z652,Z1589,(R u56 Z2648 56),Z3971⟩,⟨(R u26 Z878 26),Z1851,Z2847,Z4064⟩⟩,⟨⟨Z179,Z1112,(R u60 (R u44 Z2229 44) 60),Z3375⟩,⟨(R Z491 u90 90),(R (R Z1391 u89 89) u123 123),Z2415,Z3911⟩,⟨(R u7 Z716 7),Z1649,(R u56 Z2666 56),Z3990⟩,⟨Z917,(R u101 Z1890 101),(R u57 Z2926 57),Z4083⟩⟩,⟨⟨Z290,(R u7 Z1149 7),(R u101 Z2311 101),Z3525⟩,⟨Z535,(R (R Z1494 u89 89) u94 94),(R Z2486 u108 108),Z3935⟩,⟨(R Z781 u32 32),Z1712,(R u56 Z2755 56),Z4009⟩,⟨Z958,(R u101 Z1934 101),(R u57 Z3106 57),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4109,(R u1 Z16 1),(R u1 Z16 1)⟩,Z970,(R u101 Z1940 101),(R u57 Z3117 57)⟩,⟨(R u7 Z305 7),(R u71 Z1167 71),Z2335,Z3610⟩,⟨Z545,(R (R Z1499 u89 89) u125 125),(R u57 Z2499 57),Z3940⟩,⟨Z791,Z1732,(R u56 Z2764 56),Z4016⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4131,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1017,(R u56 Z2031 56),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z362 71),Z1220,Z2365,Z3743⟩,⟨Z626,Z1572,(R Z2616 u179 179),Z3959⟩,⟨(R u65 Z840 65),Z1773,(R Z2802 u120 120),Z4051⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4153,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1067,Z2170,(R (R Z3316 u120 120) u124 124)⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2381,Z3898⟩,⟨Z683,Z1595,(R u56 Z2653 56),Z3978⟩,⟨(R u26 Z884 26),(R Z1865 u108 108),(R u56 Z2863 56),(R Z4069 u32 32)⟩⟩,⟨⟨Z185,Z1125,(R u44 Z2236 44),Z3390⟩,⟨Z503,Z1428,Z2432,Z3918⟩,⟨(R u71 Z733 71),(R Z1655 u94 94),Z2689,Z3997⟩,⟨Z932,(R u101 Z1898 101),(R u122 (R u121 Z2980 121) 122),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z321 71),(R u71 Z1174 71),Z2343,Z3635⟩,⟨Z575,Z1508,Z2548,(R Z3945 u32 32)⟩,⟨Z797,Z1749,(R u56 Z2768 56),Z4037⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4135,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1021,Z2055,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z366 71),(R Z1233 u120 120),Z2369,Z3754⟩,⟨Z632,Z1581,(R (R Z2641 u113 113) u123 123),Z3964⟩,⟨Z864,Z1813,(R u56 Z2808 56),Z4055⟩⟩,⟨⟨⟨Z153,Z4161,Z153,Z153⟩,Z1087,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3321⟩,⟨Z477,(R (R Z1364 u28 28) u155 155),Z2392,Z3902⟩,⟨Z696,Z1604,(R u60 (R u56 Z2658 56) 60),Z3983⟩,⟨Z902,(R Z1870 u108 108),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4073 u32 32)⟩⟩,⟨⟨Z190,Z1129,(R u60 (R u44 Z2240 44) 60),Z3471⟩,⟨Z515,(R (R Z1444 u90 90) u124 124),Z2464,Z3924⟩,⟨(R u71 Z745 71),Z1659,(R Z2722 u181 181),(R Z4002 u32 32)⟩,⟨Z943,Z1905,(R u60 (R u57 Z3002 57) 60),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,(R u101 (R u71 Z1988 71) 101),(R u122 Z3195 122)⟩,⟨(R u71 Z331 71),(R u56 Z1189 56),Z2348,Z3661⟩,⟨Z593,(R u26 Z1518 26),(R (R Z2563 u58 58) u178 178),Z3949⟩,⟨Z801,Z1754,Z2773,Z4041⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4141,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1050,(R u57 Z2067 57),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z370 71),(R u57 (R u26 Z1245 26) 57),Z2373,Z3823⟩,⟨(R Z647 u69 69),Z1585,(R Z2645 u123 123),Z3968⟩,⟨(R u26 Z873 26),Z1825,Z2817,Z4059⟩⟩,⟨⟨Z161,Z1106,(R (R Z2221 u108 108) u123 123),Z3327⟩,⟨(R Z487 u90 90),(R Z1388 u89 89),Z2411,Z3908⟩,⟨(R Z703 u94 94),Z1639,(R u60 Z2662 60),Z3987⟩,⟨(R Z912 u90 90),(R u37 Z1885 37),(R u57 Z2922 57),Z4079⟩⟩,⟨⟨Z285,(R u7 Z1141 7),(R u37 Z2278 37),Z3506⟩,⟨Z525,(R Z1470 u157 157),(R Z2483 u108 108),Z3928⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1678 1) 37),(R (R Z2748 u113 113) u125 125),Z4006⟩,⟨Z950,(R u37 Z1913 37),(R u57 Z3012 57),Z4101⟩⟩⟩,⟨⟨⟨⟨Z35,Z4123,Z35,Z35⟩,Z1008,Z2011,Z3231⟩,⟨(R u7 Z340 7),Z1209,Z2358,Z3668⟩,⟨(R Z597 u108 108),Z1566,(R u122 Z2587 122),Z3953⟩,⟨Z806,Z1760,Z2798,Z4045⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4147,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1056,Z2117,Z3306⟩,⟨(R (R Z410 u10 10) u137 137),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2377,Z3868⟩,⟨Z662,Z1590,(R u60 Z2649 60),Z3972⟩,⟨(R u26 Z879 26),Z1856,Z2850,(R Z4065 u32 32)⟩⟩,⟨⟨Z181,Z1118,(R u60 (R u44 Z2231 44) 60),Z3382⟩,⟨(R Z492 u90 90),(R Z1392 u123 123),Z2418,Z3912⟩,⟨(R u7 Z720 7),Z1650,(R u60 Z2667 60),Z3991⟩,⟨Z919,(R u101 Z1891 101),(R u57 Z2927 57),Z4084⟩⟩,⟨⟨Z293,(R u71 Z1158 71),(R u101 Z2317 101),Z3545⟩,⟨Z538,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2487 u108 108),Z3936⟩,⟨Z785,Z1724,(R u56 Z2757 56),Z4010⟩,⟨Z961,(R u101 Z1936 101),(R u57 Z3110 57),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4112,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,(R u101 Z1941 101),(R u57 Z3118 57)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1169 71),Z2336,Z3611⟩,⟨Z546,(R u26 Z1505 26),(R u57 Z2503 57),Z3941⟩,⟨Z794,Z1734,(R u56 Z2765 56),Z4034⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4132,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1018,Z2033,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z363 71),Z1222,Z2366,Z3746⟩,⟨Z628,(R Z1574 u32 32),(R Z2618 u179 179),Z3960⟩,⟨(R u65 Z843 65),Z1787,(R Z2805 u120 120),Z4052⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4156,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),(R u44 Z2177 44),Z3317⟩,⟨Z467,Z1341,Z2382,Z3899⟩,⟨Z685,Z1597,(R u56 Z2654 56),Z3979⟩,⟨Z891,(R Z1866 u108 108),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z4070 u32 32)⟩⟩,⟨⟨Z186,(R Z1126 u94 94),(R u60 (R u44 Z2237 44) 60),Z3424⟩,⟨Z505,Z1437,Z2434,Z3920⟩,⟨(R u71 Z736 71),(R Z1656 u94 94),(R (R Z2694 u120 120) u124 124),Z3998⟩,⟨Z935,(R u101 Z1899 101),(R (R u122 (R Z2998 u90 90) 122) u124 124),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z327 71),(R u71 Z1175 71),Z2345,Z3644⟩,⟨Z577,Z1509,Z2551,Z3946⟩,⟨Z798,Z1750,(R u56 Z2769 56),Z4038⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4138,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R Z2058 u120 120),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z367 71),(R u57 (R u26 Z1239 26) 57),Z2370,Z3756⟩,⟨Z635,Z1582,(R (R Z2642 u113 113) u123 123),(R Z3965 u32 32)⟩,⟨(R u26 Z866 26),Z1814,(R u56 Z2811 56),Z4056⟩⟩,⟨⟨⟨Z155,Z4167,Z155,Z155⟩,Z1094,(R (R Z2218 u105 105) u108 108),Z3322⟩,⟨Z479,(R (R Z1365 u28 28) u155 155),Z2394,Z3905⟩,⟨(R Z699 u94 94),Z1605,(R u56 Z2659 56),(R Z3984 u32 32)⟩,⟨Z903,(R u37 Z1874 37),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z4074 u32 32)⟩⟩,⟨⟨Z247,(R u7 Z1135 7),(R u60 (R u44 Z2242 44) 60),Z3500⟩,⟨Z520,(R (R Z1446 u90 90) u124 124),Z2465,Z3925⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z4003⟩,⟨Z945,(R u37 Z1908 37),(R u60 (R u57 Z3003 57) 60),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,(R u101 (R u71 Z1997 71) 101),(R u122 Z3201 122)⟩,⟨(R u71 Z332 71),(R u56 Z1195 56),Z2349,Z3663⟩,⟨(R Z594 u108 108),(R u26 Z1519 26),(R (R Z2565 u58 58) u178 178),Z3950⟩,⟨Z802,Z1756,Z2786,Z4042⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4142,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1051,(R u57 Z2070 57),Z3293⟩,⟨Z386,(R u57 Z1248 57),Z2374,Z3825⟩,⟨(R Z649 u69 69),Z1586,(R (R Z2646 u113 113) u123 123),Z3969⟩,⟨(R u26 Z875 26),Z1831,Z2832,Z4060⟩⟩,⟨⟨Z163,Z1108,(R (R Z2222 u105 105) u123 123),Z3328⟩,⟨(R Z489 u90 90),(R (R Z1389 u89 89) u123 123),Z2412,(R Z3909 u32 32)⟩,⟨(R Z704 u94 94),Z1641,(R u60 (R u56 Z2664 56) 60),Z3988⟩,⟨(R Z914 u90 90),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z4080⟩⟩,⟨⟨Z287,(R u7 Z1146 7),(R u37 Z2281 37),Z3519⟩,⟨Z526,(R Z1473 u157 157),(R Z2484 u108 108),Z3929⟩,⟨Z754,(R u101 (R u65 Z1692 65) 101),Z2753,Z4007⟩,⟨Z952,(R u101 Z1932 101),(R u57 Z3014 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1009,(R u56 Z2025 56),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z341 7),Z1210,Z2359,Z3670⟩,⟨(R Z598 u108 108),Z1568,(R Z2590 u113 113),Z3954⟩,⟨(R u1 Z814 1),Z1761,Z2799,Z4048⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4148,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1058,(R (R (R Z2142 u10 10) u58 58) u170 170),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u65 Z415 65),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2378,Z3895⟩,⟨Z679,Z1591,Z2650,Z3973⟩,⟨Z880,Z1857,(R Z2853 u120 120),(R Z4066 u32 32)⟩⟩,⟨⟨Z182,Z1121,(R u60 (R u44 Z2233 44) 60),Z3384⟩,⟨Z493,(R (R Z1393 u89 89) u123 123),Z2420,Z3914⟩,⟨(R u7 Z722 7),Z1652,Z2676,Z3992⟩,⟨Z922,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4085⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1161 71),(R (R Z2325 u105 105) u125 125),Z3551⟩,⟨Z540,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u57 Z2490 57),Z3937⟩,⟨Z787,Z1726,Z2758,Z4011⟩,⟨Z964,(R u101 Z1937 101),(R u57 Z3111 57),Z4106⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477452 ok2477452)
