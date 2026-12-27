import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2292756 : Store4 := (node (node (node (node (node (lf 1204357) (lf 106114751783081) (lf 62129453998121) (lf 1204357)) (node (lf 86321931657349) (lf 35738356211743) (lf 7248511036) (lf 86321931657349)) (node (lf 1302559) (lf 13758931085) (lf 126454307012636) (lf 1302559)) (node (lf 56628540153895) (lf 123709890863261) (lf 131956831289446) (lf 56628540153895))) (node (node (lf 84122371432581) (lf 1482805) (lf 69826572574823) (lf 84122371432581)) (node (lf 118208171548823) (lf 12819292319) (lf 141304291655872) (lf 118208171548823)) (node (lf 14966841503) (lf 1080978823225868432) (lf 1474612) (lf 14966841503)) (node (lf 57727649128457) (lf 140202699612375) (lf 57727649128457) (lf 57727649128457))) (node (node (lf 1302673) (lf 105015642742935) (lf 141303419363565) (lf 1302673)) (node (lf 119307817394327) (lf 1153027620231119024) (lf 3195187) (lf 119307817394327)) (node (lf 106113677910173) (lf 122609976533143) (lf 139650191573046) (lf 106113677910173)) (node (lf 1433771) (lf 9445746396616225063072) (lf 1433771) (lf 1433771))) (node (node (lf 14027071633) (lf 864792845495992488) (lf 974951) (lf 14027071633)) (node (lf 14698127515) (lf 6979919880) (lf 105563317338136) (lf 14698127515)) (node (lf 8265006124671624741008) (lf 123709622395033) (lf 123158724870216) (lf 8265006124671624741008)) (node (lf 12819243183) (lf 1908841) (lf 12819243183) (lf 12819243183)))) (node (node (node (lf 10000343173) (lf 11879653521) (lf 128108608430249) (lf 10000343173)) (node (lf 117108257235077) (lf 11732417495893667069982) (lf 572024230804963390) (lf 117108257235077)) (node (lf 4228112407) (lf 1712209) (lf 100066832859176) (lf 4228112407)) (node (lf 100617059377319) (lf 995415378645057692) (lf 100617059377319) (lf 100617059377319))) (node (node (lf 110511187370117) (lf 32988906012692) (lf 140203907735783) (lf 110511187370117)) (node (lf 963857191877664914) (lf 140200551833775) (lf 3162383) (lf 963857191877664914)) (node (lf 35736342749209) (lf 696340) (lf 123157382692916) (lf 35736342749209)) (node (lf 468400752277356552) (lf 53332690051153) (lf 468400752277356552) (lf 468400752277356552))) (node (node (lf 1187857) (lf 101167352037526) (lf 9445818464107210014896) (lf 1187857)) (node (lf 101715094446217) (lf 117111747322053) (lf 3277151) (lf 101715094446217)) (node (lf 123708011454623) (lf 118761685827734) (lf 117660629778496) (lf 123708011454623)) (node (lf 15906152589) (lf 7248609316) (lf 15906152589) (lf 15906152589))) (node (node (lf 10403111059) (lf 12819194011) (lf 8523800663) (lf 10403111059)) (node (lf 981871590655615122) (lf 8560262138234951729288) (lf 126454038577176) (lf 981871590655615122)) (node (lf 93469629776035) (lf 14967070875) (lf 117661971955796) (lf 93469629776035)) (node (lf 12819226791) (lf 7047274537) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 13221666949) (lf 16174686353) (lf 15906726059) (lf 13221666949)) (node (lf 7822230218758660702340) (lf 12953575583) (lf 140754603065534) (lf 7822230218758660702340)) (node (lf 10805829783) (lf 132505178579145) (lf 116559507521576) (lf 10805829783)) (node (lf 127005875298467) (lf 53332690001951) (lf 127005875298467) (lf 127005875298467))) (node (node (lf 86321394720901) (lf 101167217803412) (lf 1144046262788374758) (lf 86321394720901)) (node (lf 17593863946260) (lf 35738356260913) (lf 3326223) (lf 17593863946260)) (node (lf 53328528777233) (lf 14564368533) (lf 105565330604086) (lf 53328528777233)) (node (lf 97318121824393) (lf 53332622835744) (lf 97318121824393) (lf 97318121824393))) (node (node (lf 5436088337) (lf 101717107974297) (lf 9445818463007429755056) (lf 5436088337)) (node (lf 6789122479188201341064) (lf 116561655931012) (lf 3309935) (lf 6789122479188201341064)) (node (lf 106113677893777) (lf 119311441764553) (lf 139650862661696) (lf 106113677893777)) (node (lf 129753781928076) (lf 64878166204454) (lf 129753781928076) (lf 129753781928076))) (node (node (lf 46731190542357) (lf 12752076954) (lf 7986667575) (lf 46731190542357)) (node (lf 88521223397525) (lf 1925325) (lf 98966515908636) (lf 88521223397525)) (node (lf 11342749859) (lf 53332555767837) (lf 139652204838996) (lf 11342749859)) (node (lf 35737416622121) (lf 925801) (lf 35737416622121) (lf 35737416622121)))) (node (node (node (lf 40133852274697) (lf 132504104607889) (lf 16175177963) (lf 40133852274697)) (node (lf 87421443301523) (lf 140200686117047) (lf 141304358904001) (lf 87421443301523)) (node (lf 12819095707) (lf 132505178546321) (lf 131952670539816) (lf 12819095707)) (node (lf 1384489) (lf 140202833862875) (lf 1384489) (lf 1384489))) (node (node (lf 10537246853) (lf 531458844581576742) (lf 62129722499121) (lf 10537246853)) (node (lf 101715094462613) (lf 35738289045536) (lf 3309863) (lf 101715094462613)) (node (lf 53330676293649) (lf 7919616087) (lf 117659958689846) (lf 53330676293649)) (node (lf 8560081976655523119240) (lf 8302034753247350751392) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 10805715081) (lf 106115288703145) (lf 8188248114) (lf 10805715081)) (node (lf 7969822190145161576584) (lf 15436677319) (lf 85772107743256) (lf 7969822190145161576584)) (node (lf 123705863905425) (lf 119311441666201) (lf 1835104) (lf 123705863905425)) (node (lf 7449485359) (lf 130857454854310) (lf 7449485359) (lf 7449485359))) (node (node (lf 99516071190675) (lf 4362575901) (lf 7315628093) (lf 99516071190675)) (node (lf 990879889489084564) (lf 14832771277) (lf 109961632350236) (lf 990879889489084564)) (node (lf 11342749829) (lf 123709890977949) (lf 139652339056726) (lf 11342749829)) (node (lf 11216124826914795094032) (lf 860201) (lf 11216124826914795094032) (lf 11216124826914795094032))))) (node (node (node (node (lf 1335429) (lf 132503030849705) (lf 7047028777) (lf 1335429)) (node (lf 99516339658901) (lf 69823350956087) (lf 2089087) (lf 99516339658901)) (node (lf 2214846487) (lf 15906611405) (lf 131951865233436) (lf 2214846487)) (node (lf 1324087980348211239) (lf 121510330736797) (lf 139653412798566) (lf 1324087980348211239))) (node (node (lf 92918464454789) (lf 29140480991253) (lf 1648386740367253550) (lf 92918464454789)) (node (lf 118209782161559) (lf 17114325175) (lf 141303352131776) (lf 118209782161559)) (node (lf 1318945) (lf 1744981) (lf 109963242962996) (lf 1318945)) (node (lf 468400752277372964) (lf 1144037465621479582) (lf 468400752277372964) (lf 468400752277372964))) (node (node (lf 1433745) (lf 855785096552431766) (lf 132507192107217) (lf 1433745)) (node (lf 101715094462601) (lf 1153027620231119008) (lf 3277119) (lf 101715094462601)) (node (lf 123705863954589) (lf 122060287959238) (lf 1572928) (lf 123705863954589)) (node (lf 1400995) (lf 884840) (lf 1400995) (lf 1400995))) (node (node (lf 14027202705) (lf 833265998702641304) (lf 974935) (lf 14027202705)) (node (lf 10671579283) (lf 57179973951496) (lf 1245208) (lf 10671579283)) (node (lf 11208532131) (lf 1008925627905638600) (lf 126457259802696) (lf 11208532131)) (node (lf 11745452199) (lf 7584161895) (lf 11745452199) (lf 11745452199)))) (node (node (node (lf 13221568645) (lf 16174686377) (lf 132506789159081) (lf 13221568645)) (node (lf 117110136316053) (lf 11732696719070564040734) (lf 572024230268092478) (lf 117110136316053)) (node (lf 6375596055) (lf 62128917192777) (lf 105564391079976) (lf 6375596055)) (node (lf 127005875314855) (lf 1008927826794610844) (lf 127005875314855) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 29140413874196) (lf 140203907735727) (lf 92919001391241)) (node (lf 1253401) (lf 140200551833759) (lf 3211535) (lf 1253401)) (node (lf 53330676293663) (lf 6174711828) (lf 126455917625396) (lf 53330676293663)) (node (lf 97318121824421) (lf 53332690051105) (lf 97318121824421) (lf 97318121824421))) (node (node (lf 3288473609) (lf 104465886920854) (lf 8892402629997261095088) (lf 3288473609)) (node (lf 119309428007061) (lf 112713432342661) (lf 3318163) (lf 119309428007061)) (node (lf 88521223381137) (lf 999917878962077846) (lf 123158187999296) (lf 88521223381137)) (node (lf 96768433094796) (lf 1892455) (lf 96768433094796) (lf 96768433094796))) (node (node (lf 84672462880915) (lf 12752076954) (lf 8523800631) (lf 84672462880915)) (node (lf 1286173) (lf 8560262142083443769480) (lf 131951596797976) (lf 1286173)) (node (lf 1351717) (lf 122060556427418) (lf 123159530176596) (lf 1351717)) (node (lf 16040583343) (lf 62129454243881) (lf 16040583343) (lf 16040583343)))) (node (node (node (lf 13221798021) (lf 106114751733905) (lf 130857723322538) (lf 13221798021)) (node (lf 1237015) (lf 17114341567) (lf 140754602934462) (lf 1237015)) (node (lf 12819112095) (lf 132506252353741) (lf 117659019165736) (lf 12819112095)) (node (lf 127005875364007) (lf 69825364418591) (lf 127005875364007) (lf 127005875364007))) (node (node (lf 9731940485) (lf 1499191) (lf 1144046262788341934) (lf 9731940485)) (node (lf 17593863946248) (lf 35738356260897) (lf 3178785) (lf 17593863946248)) (node (lf 53330676293661) (lf 121510330671253) (lf 1490998) (lf 53330676293661)) (node (lf 97318121808009) (lf 53332488618016) (lf 97318121808009) (lf 97318121808009))) (node (node (lf 5436219409) (lf 106115288719529) (lf 1007735) (lf 5436219409)) (node (lf 7969714099905612644488) (lf 116561924366468) (lf 3342703) (lf 7969714099905612644488)) (node (lf 123705863938193) (lf 119311441764505) (lf 1638472) (lf 123705863938193)) (node (lf 129754184581260) (lf 531485236149411878) (lf 129754184581260) (lf 129754184581260))) (node (node (lf 46732801155093) (lf 1392794) (lf 1040507) (lf 46732801155093)) (node (lf 88521223397517) (lf 1925339) (lf 100066027552796) (lf 88521223397517)) (node (lf 99517145063587) (lf 6510321693) (lf 123159664394326) (lf 99517145063587)) (node (lf 35737416572945) (lf 7584161865) (lf 35737416572945) (lf 35737416572945)))) (node (node (node (lf 40134926016521) (lf 8855301943827497287824) (lf 16175177933) (lf 40134926016521)) (node (lf 100615582834835) (lf 140200686117039) (lf 141304358772929) (lf 100615582834835)) (node (lf 14966579355) (lf 132506252353681) (lf 139649252048936) (lf 14966579355)) (node (lf 26940786663461) (lf 140202833862871) (lf 26940786663461) (lf 26940786663461))) (node (node (lf 13758472325) (lf 531458844581576726) (lf 508967238281003088) (lf 13758472325)) (node (lf 119307280507029) (lf 35738154827808) (lf 3326247) (lf 119307280507029)) (node (lf 87045020344130017658339344) (lf 64877494984726) (lf 123157516910646) (lf 87045020344130017658339344)) (node (lf 8560118005452542083208) (lf 9445746397716005191840) (lf 8560118005452542083208) (lf 8560118005452542083208))) (node (node (lf 11879456905) (lf 106115288703129) (lf 1745077) (lf 11879456905)) (node (lf 7969822190145161560200) (lf 15436792007) (lf 92369177608216) (lf 7969822190145161560200)) (node (lf 123708011454617) (lf 123709622493385) (lf 1884262) (lf 123708011454617)) (node (lf 7449468967) (lf 1071984270166769830) (lf 7449468967) (lf 7449468967))) (node (node (lf 117108257235091) (lf 4094074909) (lf 8188166236) (lf 117108257235091)) (node (lf 990879889489084556) (lf 15906513101) (lf 116558702215196) (lf 990879889489084556)) (node (lf 99517145063557) (lf 121510733455517) (lf 126458870415456) (lf 99517145063557)) (node (lf 11879702697) (lf 7047028777) (lf 11879702697) (lf 11879702697))))) (node (node (node (node (lf 1335443) (lf 132504104607919) (lf 132506789404873) (lf 1335443)) (node (lf 117108525703317) (lf 69823350956079) (lf 572024230805094494) (lf 117108525703317)) (node (lf 4228128799) (lf 14832738445) (lf 139648446742556) (lf 4228128799)) (node (lf 100616656707747) (lf 1008927827197329612) (lf 139654083887216) (lf 100616656707747))) (node (node (lf 110510650499205) (lf 33538661720085) (lf 132507192090855) (lf 110510650499205)) (node (lf 118209782145171) (lf 17114325167) (lf 3350935) (lf 118209782145171)) (node (lf 35736342749213) (lf 753749) (lf 116560312827956) (lf 35736342749213)) (node (lf 468396903785332744) (lf 1144036915530088606) (lf 468396903785332744) (lf 468396903785332744))) (node (node (lf 1433759) (lf 104465954168998) (lf 132507192107185) (lf 1433759)) (node (lf 119307280507017) (lf 1153027620231053472) (lf 3350935) (lf 119307280507017)) (node (lf 106113677910169) (lf 999917878962077846) (lf 109964048269376) (lf 106113677910169)) (node (lf 1925291) (lf 7248609316) (lf 1925291) (lf 1925291))) (node (node (lf 7674638256168252833928) (lf 864792845495894168) (lf 974903) (lf 7674638256168252833928)) (node (lf 14698143899) (lf 114912455614601) (lf 116558433779736) (lf 14698143899)) (node (lf 11476967587) (lf 14967087323) (lf 131954818023496) (lf 11476967587)) (node (lf 12819226795) (lf 860263) (lf 12819226795) (lf 12819226795)))) (node (node (node (lf 13221601413) (lf 12953460881) (lf 128108541313192) (lf 13221601413)) (node (lf 99516339626117) (lf 12953575607) (lf 572022031244836926) (lf 99516339626117)) (node (lf 6375858207) (lf 53331750363153) (lf 1376296) (lf 6375858207)) (node (lf 100617059360931) (lf 1826911) (lf 100617059360931) (lf 100617059360931))) (node (node (lf 110511187435657) (lf 32988905898004) (lf 140203773485287) (lf 110511187435657)) (node (lf 18143619768341) (lf 9371810785588483047582) (lf 3260687) (lf 18143619768341)) (node (lf 35736342732825) (lf 121510599237829) (lf 131953475846196) (lf 35736342732825)) (node (lf 92919941079177) (lf 53332622934096) (lf 92919941079177) (lf 92919941079177))) (node (node (lf 5435957257) (lf 106115288719541) (lf 9445818464107209818288) (lf 5435957257)) (node (lf 119309428072601) (lf 117111747289221) (lf 3342687) (lf 119309428072601)) (node (lf 106113677893785) (lf 122060220711062) (lf 126456722931776) (lf 106113677893785)) (node (lf 129754184630436) (lf 64878568865895) (lf 129754184630436) (lf 129754184630436))) (node (node (lf 1220629) (lf 1556650) (lf 7986798679) (lf 1220629)) (node (lf 33537319477269) (lf 8560262142083443753096) (lf 139648178307096) (lf 33537319477269)) (node (lf 3557105701) (lf 1810525) (lf 126458065109076) (lf 3557105701)) (node (lf 8781505959783715651750) (lf 7047274569) (lf 8781505959783715651750) (lf 8781505959783715651750)))) (node (node (node (lf 7231862348606289805445) (lf 132504104607913) (lf 1941613) (lf 7231862348606289805445)) (node (lf 47832447000599) (lf 106115691372719) (lf 140203706269886) (lf 47832447000599)) (node (lf 14966595743) (lf 132505178579089) (lf 123156577386536) (lf 14966595743)) (node (lf 1035923583082487970) (lf 1576312652513853470) (lf 1035923583082487970) (lf 1035923583082487970))) (node (node (lf 10537279629) (lf 34638307581975) (lf 1974385) (lf 10537279629)) (node (lf 17593863929864) (lf 35738289143856) (lf 3277089) (lf 17593863929864)) (node (lf 35736342700049) (lf 990910679573102740) (lf 109963377180726) (lf 35736342700049)) (node (lf 6789194545579406164104) (lf 123710025212113) (lf 6789194545579406164104) (lf 6789194545579406164104))) (node (node (lf 9731940489) (lf 106115288719513) (lf 974899) (lf 9731940489)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 3187075) (lf 7969822190145161576596)) (node (lf 123708011454621) (lf 123709622509769) (lf 1736788) (lf 123708011454621)) (node (lf 3288719399) (lf 131407277777095) (lf 3288719399) (lf 3288719399))) (node (node (lf 46732801187861) (lf 35738221977629) (lf 8255283293) (lf 46732801187861)) (node (lf 121506572230805) (lf 15705260236) (lf 105563585773596) (lf 121506572230805)) (node (lf 12148056227) (lf 6241820701) (lf 126458199326806) (lf 12148056227)) (node (lf 62126769446953) (lf 7584161833) (lf 62126769446953) (lf 62126769446953)))) (node (node (node (lf 40134926082057) (lf 3691421747) (lf 131957302051020) (lf 40134926082057)) (node (lf 118207768879251) (lf 140200686117023) (lf 141303419248833) (lf 118207768879251)) (node (lf 12819095703) (lf 1080987069898653896) (lf 100067638165556) (lf 12819095703)) (node (lf 26940786663433) (lf 123710025162911) (lf 26940786663433) (lf 26940786663433))) (node (node (lf 13758603405) (lf 531458844581478422) (lf 508966138500743216) (lf 13758603405)) (node (lf 88520954929289) (lf 141300197744817) (lf 3178801) (lf 88520954929289)) (node (lf 87046200935750735069642768) (lf 7919558678) (lf 126456051843126) (lf 87046200935750735069642768)) (node (lf 8560118009301034123400) (lf 9445746397716005126304) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 14026940553) (lf 101716973658265) (lf 1736884) (lf 14026940553)) (node (lf 10671595675) (lf 1646665) (lf 98966247473176) (lf 10671595675)) (node (lf 123708011454609) (lf 123709622493337) (lf 1966192) (lf 123708011454609)) (node (lf 7449600047) (lf 127558852591782) (lf 7449600047) (lf 7449600047))) (node (node (lf 99516339626131) (lf 1564735) (lf 8188166204) (lf 99516339626131)) (node (lf 990878240020267148) (lf 14832738501) (lf 117658213859356) (lf 990878240020267148)) (node (lf 12148056197) (lf 123709890928845) (lf 131956428636256) (lf 12148056197)) (node (lf 12953460911) (lf 7584161865) (lf 12953460911) (lf 12953460911))))) (node (node (node (node (lf 10872832132) (lf 12953460905) (lf 132506789404841) (lf 10872832132)) (node (lf 99516071190661) (lf 69823350956063) (lf 572024230805094462) (lf 99516071190661)) (node (lf 6375612447) (lf 8707854109071898083468) (lf 98967321215016) (lf 6375612447)) (node (lf 127004935774371) (lf 1008927827197329564) (lf 127004935774371) (lf 127004935774371))) (node (node (lf 92919001325701) (lf 32988906012708) (lf 140203907735787) (lf 92919001325701)) (node (lf 118209782210711) (lf 17114325151) (lf 3293449) (lf 118209782210711)) (node (lf 53328528793629) (lf 6174711828) (lf 117659824472116) (lf 53328528793629)) (node (lf 468400752277372936) (lf 1843297) (lf 468400752277372936) (lf 468400752277372936))) (node (node (lf 11678236816) (lf 104465954168982) (lf 141303419363505) (lf 11678236816)) (node (lf 119309428007063) (lf 1153027619828400288) (lf 3342673) (lf 119309428007063)) (node (lf 123705863954585) (lf 122060287959190) (lf 116561118134336) (lf 123705863954585)) (node (lf 15906250917) (lf 852004) (lf 15906250917) (lf 15906250917))) (node (node (lf 10403094675) (lf 864792845361676440) (lf 8523800679) (lf 10403094675)) (node (lf 14698111123) (lf 128106595147913) (lf 117657945423896) (lf 14698111123)) (node (lf 11476983971) (lf 14832853147) (lf 139651399532616) (lf 11476983971)) (node (lf 16040452267) (lf 7047274569) (lf 16040452267) (lf 16040452267)))) (node (node (node (lf 11074183301) (lf 16174817457) (lf 16040960235) (lf 11074183301)) (node (lf 117108525670533) (lf 12953575599) (lf 140754603065566) (lf 117108525670533)) (node (lf 10805829787) (lf 1513271052884049936) (lf 109962437656616) (lf 10805829787)) (node (lf 127005338427555) (lf 69825498701911) (lf 127005338427555) (lf 127005338427555))) (node (node (lf 110512261243017) (lf 12416622757) (lf 140203773452463) (lf 110512261243017)) (node (lf 18143619768329) (lf 1581121) (lf 3293455) (lf 18143619768329)) (node (lf 35736342732817) (lf 14832836821) (lf 139650057355316) (lf 35736342732817)) (node (lf 128104447402149) (lf 53332622934048) (lf 128104447402149) (lf 128104447402149))) (node (node (lf 3288604689) (lf 101717107974313) (lf 9445818464106941382832) (lf 3288604689)) (node (lf 119309428007049) (lf 112163609419908) (lf 3285391) (lf 119309428007049)) (node (lf 123705863938201) (lf 123709622509781) (lf 131954281152576) (lf 123705863938201)) (node (lf 129754184630412) (lf 531485236149411878) (lf 129754184630412) (lf 129754184630412))) (node (node (lf 29139004497941) (lf 1556634) (lf 7986798647) (lf 29139004497941)) (node (lf 51131384602653) (lf 1794253) (lf 92369446043676) (lf 51131384602653)) (node (lf 160532187643941) (lf 6510321749) (lf 131955623329876) (lf 160532187643941)) (node (lf 1450033) (lf 7047274537) (lf 1450033) (lf 1450033)))) (node (node (node (lf 1122313) (lf 132503030800529) (lf 925805) (lf 1122313)) (node (lf 47832447049751) (lf 106115691372703) (lf 141304358904033) (lf 47832447049751)) (node (lf 10671579287) (lf 132506252353737) (lf 126455112319016) (lf 10671579287)) (node (lf 1035927981531660455) (lf 1576329145188270110) (lf 1035927981531660455) (lf 1035927981531660455))) (node (node (lf 13758505101) (lf 279253416822489110) (lf 62129856946257) (lf 13758505101)) (node (lf 84122774184073) (lf 35738289143840) (lf 3178789) (lf 84122774184073)) (node (lf 53330676293657) (lf 1761367) (lf 116560447045686) (lf 53330676293657)) (node (lf 8560118009301034123428) (lf 9445746397716005191888) (lf 8560118009301034123428) (lf 8560118009301034123428))) (node (node (lf 10805715085) (lf 101717107875993) (lf 1007667) (lf 10805715085)) (node (lf 7969822186296669536392) (lf 14362935495) (lf 3219847) (lf 7969822186296669536392)) (node (lf 106113677861009) (lf 123709622509721) (lf 1753174) (lf 106113677861009)) (node (lf 4228259887) (lf 130857454854342) (lf 4228259887) (lf 4228259887))) (node (node (lf 86321931657363) (lf 4362575925) (lf 8255283261) (lf 86321931657363)) (node (lf 720662262378037388) (lf 14027432133) (lf 1277980) (lf 720662262378037388)) (node (lf 12148088997) (lf 123709890978005) (lf 131955757547606) (lf 12148088997)) (node (lf 62126769446929) (lf 860233) (lf 62126769446929) (lf 62126769446929)))) (node (node (node (lf 1188972293469110281) (lf 168228903354419) (lf 1957999) (lf 1188972293469110281)) (node (lf 100615985504407) (lf 12819292335) (lf 141304291786944) (lf 100615985504407)) (node (lf 14966579351) (lf 1008921229187940496) (lf 105565196386356) (lf 14966579351)) (node (lf 26940786647049) (lf 140202833862815) (lf 26940786647049) (lf 26940786647049))) (node (node (lf 148437157003280) (lf 105015777091735) (lf 132507192107241) (lf 148437157003280)) (node (lf 101715631349911) (lf 869299194036617376) (lf 3260721) (lf 101715631349911)) (node (lf 88521357631641) (lf 64877494984726) (lf 131953610063926) (lf 88521357631641)) (node (lf 8560118009301034107016) (lf 9445746397715736690848) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 11879587985) (lf 106115288604825) (lf 1040503) (lf 11879587985)) (node (lf 10537361555) (lf 6979977289) (lf 100065759117336) (lf 10537361555)) (node (lf 7084274890716363292816) (lf 119311307448473) (lf 2080894) (lf 7084274890716363292816)) (node (lf 11879702695) (lf 130857387475110) (lf 11879702695) (lf 11879702695))) (node (node (lf 117108525670547) (lf 35738356211759) (lf 8188035132) (lf 117108525670547)) (node (lf 990879889489035404) (lf 15906480325) (lf 123155772080156) (lf 990879889489035404)) (node (lf 1368103) (lf 123709890928797) (lf 139653010145376) (lf 1368103)) (node (lf 16174686383) (lf 7584161833) (lf 16174686383) (lf 16174686383))))))
set_option maxRecDepth 524288 in
private def p2292756 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x874113471384161122388c0730be11c3e1b783ae88d70a0c23586828337087415a82390336089a33dc4170cf51c360888246834705b40d1470b88420f321c8c38f07220a2a384c19104951c1e13a82b68e0b084c163412b850204ac15b431186220c1a101c21704051c0e0bf862c8e0305b41e346ff86ee0e641dd467f84a2092218ac211062a19fa37ec4730df70a0c23584888df311a41c784848def083c16346d98db213ca37ac36f06491bce13282308de30dcc27d46ef86de199a376c1f1050a0ad2375c1f3026a0aea374c6db09fd1b9e14c85f48dcb09f415b46d38da602ca371c03d060d1b4e36981a68dc3118c19d46df826e0aea36ec4650a3902c608480b08db701f436cc08d000d03be07783268daf041408384888dab05fc1e74045808a010410d46d382fe024c12546d18692029c1d183428d9f07a40ca46ad88ce1ab2366c46f080306041f483d08353007420081a88d97023407f46c9885a0f5a363c3f90a29133601a81ca872b196415b82b5020e0e5402784a509991b1621684128d87070c0b8818502d1026603d809b013203442f2802b008d1b061468255057e190404f82468d7f081c12f82be8d7b19c417a46bb81c2185a35cc0dd054209c235bc2a304d9135e011806483fb07f4106826a89ab105c28c40998132038c035426b852209ac02344cb82da13ba262c21d0475130620c82f48977071417a44af898a12ea01fc4cb007d129e26584a6843f135c10f44a989aa12a210fc4c1043d00fe257803e895312a401f466f84ae19ba35ac3e50789170e12985c281eb0a8c24a40e981ea03a2359c49b07360eea358c27b09870dd433342e985aa0ba2256c4ad007d0a2626182888d5f008c0da46ad8842121a355c36f08f5172602f85c88d53029412346a78412011a352c0df04dd07fe10881ff008d16860e0826c899f070c13644bf805a168225ac4bf099e12d2351c38d06851a8612a8246860b0c0c18281ce8d3f09ec23f469d851a0afa1a2c0a306891a6e239847a8d3305b426d469780e608a234ac29304d91a4e24c8429089112ce259803e8d23121c20f83de8d1f11cc22c413b807e04ec259c4a909aa12ca346c687039d0d2e16a834a8d1711cc20b847a8987130c01f44ad899e12b211ac23506791a260b5841503a51a1e20a847a8c6b117c31a468588c6119429c45a186321682341c21d04711a0601a80f68cff106c226467d84fa0b1233dc16d07890e2607583888cf309ec03a85948cef08742cd4675802e0baa339c2d5068519c60e2826c8cdf091c122809f0bbd19b622784510606103c17a462988be18a2335c09306750a5614b8295008d16962d584ee87db169420183ed0a2d16962d2850e8b83084c2e042ab85520aac02346698146036221ec02b00c90e2e185843c870f180411342ef87160bbc1c3466788e611fa332c0930cc70e341a3466182e2070c0e5465f838605a232ec0df01f1196e30082288cb311cc2444655806a195232bc5ff0c0619560a580fe844b120411283c48b8b094c2e2465386e611fa328c2590461193e13b85508c9b116c2b8464b881e113a324c277044d191e18682e28b8f092412381e90b8d0ba601782e88c8b05b42c94643871a0d32135c0dd04d5190610681fd008d12ae255803e8c7f062c122463d82660aea31dc06d064d18e618583b28c6f0294124463588ca1502319c0a3069118c603a832b86e20caa317c0a3048d18b613e82448c57007405a462988c2160a313c0a304ae091a312c03d01fd188e03983288c4302f40da461f830a091230ec17f07a1186e01e81d28b4f051c2d34619814609222f5c46908e617aa30bc28d04dd03a6033836701d10a2e01f828b098712b426784c28c2b105c23e461380be011a050c0a1068d184609182b68407080c023460f83160f62102c219040a011a306c2210c170c8c22e460981461752245c421071e122a303c2db08120b5a246c47308f9046e08d836907450136170804d05bd122e24684530915181622a84570911180e01a85fe8c03115c23f45ff8bee17f602385fb81ba0a8413745f7838217da2fcc0df00d517de14f826c8b1f0a942c745f58736124a2f9c171036917c61b7832a8bdf070c13945ed8542091a148c28f052117ae1c784888bb709bc13981130bb507ee0fd80468bd30a8c12345e783820a9413645e583120a7c12145e3837a058c0df45e1851a091a2efc189008d17760e181cc8bb7079402345d982ee082c0df45d7831606ea2eac2d50691174e0c282488ba30a6424845cf87ca0f1a2e6c5930a6d0a4614880468b8b06242e245cb830a090a2e4c1e10b8f044c02345c5852a090a2e1c201031206f22e0c201008d0b4e17582e905ee0b4a2dfc279090116f616a83dc8b77081c105854e8b730d7c03d80d68b6f097412f851e8b6b0c5c175425b84b6097428545b3848a092408e80a88b630dc409983ae8b5f06041f781a28b5b062c1ee45ab87020de417a45a986ea11fa2d3c159008d16961f7856289630dd419344a5807e129425845a386e60eba2d0c03500c9167e10782c48b3b05ac113459b82da089a2ccc137056d165e01a81d28b2b08741144593843a08aa2c8c25f058d163e1538046897b00fc0fc84a909aa12f22c6c269039d162e0a98143008d16260b9817b000d025623880950679161e1f883e50b01) (ReplayFast.packedGroup 6 0x5a40ef819683eb070c0e483310d8a06640fa879704d90cc61f581f506621c520e3c7810386072417a84cf04e609f406e868d03a2073c209816b02ea07bc0fe81ff03c21b440e384330d6e1cdc39783ea8e6f16042d7853e8e5f1cbc38ac52b0b5e14720e3c68d038609cc06e8541038d1b460e1827301ba072434681cf03fe07440ba8799099e14642f7859d0a0d1b160b581cb03fa05b428f46a78e6e14f2346c78105ea10642ae868b8392070c13980dd0f320fd42864647810608c22f7c5170bde05ac39b45ef84fa070c0b481e5032e1adc3c44583874a1cbc39e852e874b05b4295423d855e1e34397852a834f0ef41e0838d074a19641aa858307ce159a057c2b9046e02bc0d34237847a115411b43f5882e0fd41e140418b3a0f140c381c9038601042f7821b839605a40ef821a8bdf05d429040418a820f1402180410b9b0ab4267459d8b3a05b42a0859d0f0a17340d4c2770e2a06a429f45cd878a018c30685468b3b0f140c385410392142c284821d04ee070c136827d0b3a072c0f782b48b2709dc3774541838606440b4817500c611721f9c1910e1202e412243c5878a0a3426743c5878a070c0e4806303fa072c0ba816b0a42164c3b943c5838607243c0818703fa1df41f983c500da03fc1b6868c87e71a5423985850a360fd43c743e9878a000c3c081c303fa061c0e481cb02ea018c34a800507d203fc03680910d820fcc239852f0a3619142a043f3878a018c0018005038607240fe81cb02ea1e041f480ff01221b04036816b039e10541f945b387f214421f9c3f30d56183429443f38b9a14921f4c30507090f1638e828f099d0cc6074872e838f070c0e481cf0f020bd426786c507d106a61fa878283470c0c07d418f8cca1222074c27d099d018e353818703921e6c0e1818f02d205ac03181cf082a0fe41e2406383861a9c0c78169099e061c0e4879b08b61e040f781fd038e17240f085ef0232011c0ff806307f209f407480ff06da0e0c0d186c505e9068e0d181a90473163c29641a9882e1a6c2c7852e83471544345854e81d304640b4816b000a01b404280e903461b1417a830705920fcc32341a384ce01b4156849f0b660cc41e086d105aa06a41e2822d082e09dc2a7418f899e09f4353818703921e6c22d81c302fe058c0c78191039607440f781fd082a17bc08c8047034608e23cec27708ca066a0d1c3f9034508e628e851f07f2119415c8239047a069c22b80af08f613741b680850ca91dbe13b8530839307242674187830e1dba3cdc1c308b6141c3cd87810386073c0e5877d082a05ac28c83f107891e6e0f781fd0a1609dc136827d05691a9e35384ce8f3319840fdc20903f51e3e0e781cb082a05ac1e246a7839217bc08c878f0d4e19823c7c45b0392070c3c7816b039607bc0fe879784fa1e5c283858f0a151e5e0b685208f2b14640b6852c8f1f116c0e48785038609f43c78415039e07bc0fe84170a5a163c2a747938a321cd428b47918f161e4435a85808f231e34295872f0a991e3639e878c8f1f0f8c1e2478d8aa21cbc297478b8a321cdc28b43b986fe0ee21f5c54d07d6147a3c4c5190a361cf428b47878b1e147428385af0a551e160e1826d04e604640e4878103fe1df20d4c4dd0a5a148c0d485068b1f09dc15a41c983861e0401e803505ea0a442c78273023217fc15681e503d6072420943e983c21e121f1c3e307d20fd42c043e38a320f8c28b478583fa0ab21f9c7850a1e14641f987828f0b1e141fa83fb0ac91e163c1852d04ee08b23c1c4170791191e2a784e10a8a06a4285401b8036191a3c0c0e10bdd0c9e19383c500da05ac118477f85ee0cd2224c44f05f611223bec1cf083613023bdc27d0cb11de601c81d289a305dc118448589120774242403f807e13423bbc38105e91dd61c1837b05e91dce30685368ee30384137403182a200c407f465d80f2053c32e44b3896604f23b7c1710cbd1db607080fc884b071420c8425082512c6070836a80e301c42584111880e04423b5c4690ea1026612b80988e77094c39d43eb87d619ea38fc41b0e3d1abe10486ae87cf0f9c1e1476981fe03e401c80df000d1d9e0b381948ecb0714139476386120eca3b0c37d05e91d7e14682448d5f05e4357475d882a0f0a3adc18b0b7b10242de4759811e01fc003475783120a7c122430d814a0d3209cc30d02720eca3aac0df01f91d4e1f383d08ea30e3c19c474f84920474122474d82420d323a5c27709c11d2608d834c8e8f11cc2424745854612423a1c2090b2d1d060c58248815301a4054473b851a091c12281890e76084c02381170c2d1cfe1b883ae8e7b11cc35646f986de0e3c239847b075a10dc37c473b8e3a0afa39cc2bf03da1c7239bc4170e6b0f8c1e243cf87c60f3a399c02f037d02a608b80a88d3f11cc1b9869e8377064412441b781aa002406c405b836e016c0dd46a783c21a9a398c4730ca51cbe13b861383ea0ad2087c10f0c2507960f281e902d11cb604d85b88e57028c1a983488e53105c240465b86e609ec037865a8e4f0dd4192438786e609ec1c345d784ae175a392c2830cb106f612b809f01b1044612b818b037a036c06b811104051c8e0ec81d5079d1c860c5825704891c760a8871c8e3f082c30d471d8282011a38dc35106851c661cd8497091d1c5e03883268e2b)) (q (ReplayFast.packedGroup 6 0x1a21dc0dd008d10e61b68656885f115432443ff8bfe0086040802107f7052c069423d8332002c34c800b08aa1d2c113405d80ba08f21efc0a303bd08f622f800b09da118c2bc8635014608f41ef42ab855617fa1efc1df0a350e1612b818b04850bf617e838487b7055c0a28046814f05b405343d98dea14da016c02d01b50f56203871287730e84247431f810a1d0c18f83830efd0aae108814b097d0aa6155866e843700b402341df84ae1d020dbc027036e035c2e4800f036902a603b8006814f0fec1e3400b8436002c2308465014e126c05485750dce14f2054c3050016029c10d8519015106a613d84f2815310e434240a7801601761828635035218a2005c45500ba002c23080a900161184232853d043618a42ba839b060a0d3c1a1834705b2029c0ef849708160c5c10183b706ee19b20efc00b08c2017411c858081531a5c2b6400b801618d402e821b08a611943428615072e14fa005c05d03be002c0548429055102a610d80a90e320aa6229845504521854039856e8153118c054400b83be0c140c5805d0436115415483b9085208e400543b9860a077c02e818b0552086c22a87190772002e114806f0016140a1dcc05d04710aa6231830508a60f6a11fc3df0c0e0f620efc05d08be118c2bc8305031616f42b3818b08a611541fb86150b0a101c105822702d615da054c4550d2e15a202ec05d08c2077a02ec05d08ca1dba02ec21b060a117c055864f01520724005860d0b05002e1cd834f0686062c1a380a5014e002c24a82a9055608fc2c582090d5e0ee4003805d0be5002e1bf842f07aa011c2c582090772002c02e800702e206e210dc30508c2119410d849f043611941ff8305087610e429d443b8436119421d830503521c4429b458384ee151a21dc43b08c20c1410d8465093f14f439d849e8aeb118423185748877086c2328583087614ea2c1c46504360ffc182865b087613cc0c3c187011e081c0bc8039039607140e087750e3a03fa0c3c293030e153e3528006887706a4182443983160c2e14c8253048906a60c581a884370ffc182846108c6119421c854d0a9214c40c5875b0a8a086c2a583f708ca14c42a784a3082e0c2c21d841f0e8910e6230855b08ca14cc1ff843908520c14203860e8aef06e400b82e08873128c13b83ff08a611f421c86150af910e613b81370dbe0adc13e8493071a0ec421c855c87b718542bb821b880e086a1a0c40708520f6c2c1834101e902a62318461015115961f883f70ac9160e151824a81531a142ba818b054609bc054824a8063023c1c18030885b1d84216848e8a33126c28c435586aa0efa28cc2930be9127e2bd865b0a01119e2318685086215da219c1cf05e910c624c84290ba10ffe22f855e87d70ffc33d41cf8706073a1f1c3550ce50f1615185f4872f10a438c433b84ee08a2182c50d059b05b41fc83c684d709dc22a859a847b117c22a864f0b3508e62298614843710a41ec41fd8a7e11bc2c041f5812a0e5a0f6c4530ca5077e13b854c83a3046c1a341cf811e0b3419a41c984f609dc27a400b82f206e400580090669071e21282f48353094c3af41a7811a00e407e41a382b60b0a077c38f067503b607680ee832f00e404080fe81d30db4074416981360922074c123077903260bc8778815f05dc328409184aa017e05185e0808b1d3c020c757008d0016001859d0a820f140c381c30392071c020826d04fa0a9c04880450a1a1a2c29f854f0a5a05d40e581d102d207bc2e4830302fe02bc0024045838607240e3826d054e0244001818707e20322020c0030b3a15041e28187038e070c0e4804100be05d40e581d102d2106c0ef80450b9903261fc851880bf0fe4283404180be10d4020800280bf000c2ce8541078a061c0e181c9038e14840ba81cb03a205a40f78303083605fc29f85190b0a153c10d8283015e017c002c4eb010603fa001c1c30392071c00286b9012203a4001409183fe106c0e740038392070c00286b90f321adc0e382f100c61e042188003012205d40e581d103de105418182fb093e065c064856f0b02161423384730d5615f40d381230571032606485710c520ae409180ff034e01b42f8857e819311cc356856d0c520ae43558123034e15ea048c0910f161e4420a81cf03de03240cbc54d0aa21cf42a740c9847a08e2048c16b0f2a072c0d485830d89000e1468002800b071c17881c30392065c0fe86950cc2073c0e58305082a106c0b581750862000c148815101fe01b400286a70a7d00163c986450a5a1cd42954003838607240fe81cb02ea058c0e381cf05f60c140318003000a1ce40f6826b0e3a019407f80c90121065e0e381c30392065c26783e30b9207d40b8879903a203740d141f5899e07240e181c7032e0f8c0f7827d0a1607d420d81d102ea163c28343e3838619840e7841b03eb17bc28c41a983fe1e220cbc19703ea133a0cbc197038e070c0e481cf0396106c0b581750a9e06a429641f5832e06640e381c3039207bc2e481f507c60744181841b01fe160429f80830f2a16ba1f1c1ef04fa05ac0ba83e30a9a16bc29843e383321e1a0fac5c903de065c0e380630006070c0e4800503ea07440b5817501221cdc198c0f701ba07fa0fac1ef04fa066420d83e30a9e160429f84eb030202ba0cbc199038607240fa81750396) (q (ReplayFast.packedGroup 6 0xe3c2a480a306b20b641a6433f812216f404980a3067e15222f0c6e10a9116f6048851f0b7a0ce42a445bd86a616f42a345df804e02042e680d1027e011a2dec12706b20b6402e85bd0baf18c427a439184ae02142e685e5072217461508046812302442eb85d10146104a2ebc35f0aa91746048805d024e0b642e884128723095c2e685ed072117462de83530a4a13ec0998275056e09f431345cd8056052c06845bd84ae174c0d480a48b5f164c293459d8b2613c22bfc5e5008d146e13c83710ccd0246048835908250ffe0bc80068723177c121418582760342048c091027701b4194409180ba095c19183630146091c1248185024e0b64048813b000e009c06885c70b92015c1ff83910a4618c427c43ff8a5618c428043918b9e1a241f3413b86460d8c0518257027601dc0f4c081034b09240c2800682770c8c1b182d9014b028c12b8247049202940f480d100561d34023405d80ba04ec326805d0a3615442bf813b046606942bc85f100da0ffc282813304f2168c15b82bb03ae07cc1c843ff84a208c40d1805e80bb017409d83ff097f116c2a343ff80ba152c055847306de069423f8549071e03b61d780ed00a1017602e8127027612fc1ff866706ea13fc041843887ff09e427f800307fd166e22d851080bb1d4402e458f88b60e3c274827906da13ec041865680bb04ec02e81a508b615a20d2c13b024e06922bbc6590aeb0eac15b405d827601741c782510dc2024c2f5827d048d0176377813b04a2049c0d2827909fa020c001805c834b094405183590cfe091c16c81e90ece069208dc11b04e514f6377836f09d10eb60ff81d283c709243678246832b09b412281e30ecd04ee0ca854280a312141d783ad0dae014409d4195832a15621a0c2b5056e07cc2594195832a0d040e4855f0dde14641a984128a331a7c27d4195824e065429785190ea2149a28cc0a306a60d6429282d90dde0dbc32184e98cb20acc1d741958abe0654273c555098709dc333830b86da0c2a209c7510aad06562c9855e8263065409843e98a4e13f4318856885f30714209423d81be1a0402341a58e9209ca0cac24b02ce09b2098c24b04da078c0ca412785f2049c0c5867f013616240c5867f018a028c11e4127834a152c2a883e909ea08cc2398373098615241c785eb0b46121409381310511130e1a983250a8d06961f481a509fe15fc17c847304f211fc1ba84bf88b615aa0d2c1a50abd127e13c865288cf119c13c84fd071e1b82233c6670dde1bc20d2c1a5063d10be13c842e834b0fa417c82510146091c13e81a50afe141422ac13308a709e415b41a585f2028c12881bb06a60fa40d2844989fe15ac218c279098510be15b81330dde13ea0d2c2510146091c13e867f02fe10b4118816b034a1bd428841a587f2069400b80d102460adc13c86f509f510b603c8087000d0fa61f482f903220ffe041825100bb08c40d1805c87d30be433f809b04a2020c02f823087bf11cc24343b98a920e3c1d2c18b07710be62ac82f9074a157a1eec13307b318b415b43b98cd609221d2c3df063d0e8634f84f485f3150c2ac852105f20d7c13b855f0dde155218fc76b0aad0be611982f9063e0d06297832f89e20c861b982790ccd0c7e0e4831f0a36159c28281330b460dcc31e82b7021a04e40f8828a863f1a7c27b42f98a421bd417c831f0ae10be613b82f9063f0cbc185c0850cad0be61b180a30cce029c1b680050352068c17bc0ff05d700e400342e18376001a135c2770a0d08f62eb84090473116c1b141ed8316101c1ee40a5818202920d4c0770102001a0d1c09b0bf1064e2fe818783260a7c12540a7819a02960a585c681230294035811b0619017e0ba805d82fa001a018c0a503a201aa005c0310aea1184232853d001613a404880310aea1184232853d001613a4051862900ba095c2f4405d8062118428b8221074a10bc2a6403188ca002c02e8031014e017c34284df0a120e6c1ab81a3072e14fc0c3825f0936056c35983bf05f21c14190418780be11943b78238814f00c402e846500be1a1428480a7030e14fc24c8429042a101c3498449077213020c3c46500be01740188509014e14ec22983d9082e11f40c381a8814f119402f876f0a760174342800b09be00c428481a308a6115437a86150a6e14fc1a98429080e082c11381ed08fa05ac2798415063e112a02fc05d047a062c185823d00be09ac05180a7070909ae11e818b00be017400584530e9618541a084ea847b00c4286401f85c2013400f405f80ba0a8c005846300be139a0d1c35905aa00bc20482e90d920bac17b82f507420d0a053c2a300b9017e23180310a26062c12b805d070a187c04d80070d5e0aa2018c05f014e0174018849b08ca002c34284df07360d5c0ad86b30c1a14dc37f842c80bf029c02e82990016118c018849b00be09540d1405f89360a642fa84e6806300c42328532806300c4053805d0532017c05186a080bf114c02f80a700ba1854233405f8062118c053825500be09ec27e814d0d8100c6005805d014e119426f803108a610c430a84ea80630a6413d84d90d760fa433886a505ea001c2ff860d00621392053c26b07fe08f400584e106b2029c2a243ff88c609ac2a4423d847a0174232846308aa09ac2a48531014605b4113853103920a8c2ce86a507fe) (ReplayFast.packedGroup 6 0xeac1d482b9033a0b8a077c0cb0a22164c28340cb87f21c0429040a5846e08ec0bf84570d2100c60018537034a000c29b84f300ba14e401884730b260dbc355851d09d210541c68077000a001c20b817d007214fc050c1d3014207fa03bc077013901762ac80cb00ba0294076c4f50d3e034a052c00300ba032c1a984f701da029408d40ed8266063429c40cb8196152c02e84488197150c02e800309ee10bc141827900610176001805d019614ec28a854b0506022c067c45b0a51032e02e835f06a6000c06585310a16152406780d388b6147a067c545080602ac1c780eb08e60144066c67702da11e41e440cb80ba0d4c00180cb0a12029428940cb88b614cc052828306a6022c29340c781ba03e205bc00d059d017602e8558814f11e4192408b84ee066a02ec08b00ba1172052c38f0df9017602e8359063d0176041805d06c5027604e85f880bb08c40be8175000e020c118817d013a0172045c00304c2031c06780cd019608bc02a805d8bf2074202ac03901fe03dc00a836705f900c637785368053095c0518055024d00860b883fe8007000c2af401b82da173a001c01b0a96000c12b803100ba00a401083b88053006c2a5800300ba00a401783488053017400182570062029400d854b014e0b9a00dc003003600ac018825700ba00a403c809b0b8e0352014c003003600c40138257000e174c05b85bc803700c4001805d08b6006c12b818b048a029422d80290ad616240da85c90276036a014c2570316008433f8093048a029422d80ef0ad216240da85c901b601b4041832b09f9006e014805d0006095c01880a5014e0b6c045801b0afa15ec2c48421079e05fc0da82090089006e2ab80d304ae069400d856e8117095c205808b05a605ec0df40a784ae028c053812681a715b437c858080530b6402e800304ae00c40528633005215cc19e8093014e035a014c05d00060b6431980310ea200a2052c0790136035a045c2570406085c04f85c7037900a6014811b09f900a612b8083005216f2018c0310ab101562dc8089014900c602a851f0742000c02e803105cd0156001805d01a6015404580ed04ae040404980ef0316149c13b866707b20eac3a3841f047d03b607681df012603ba069c0d308250406042825701aa17342e340ed8b5e15a2069c00304ae017405181270c6600c42e982d9005e034c2dc80ba81a70cbc0e486ef0a3102ee04480068117022c0c5825701760f7427e408b871e000c12b83a480ab062c12b80a30c6e0e142e981b7000d00c612b812700ee095c05181e9024d00a604d807701ad006e21083cf0e06122a001c55900060174018854d003600842a484bf071e02ac239836f01da1bba010c251014606ec093401b8062000c285851f00520e842a6805d015603ac239801b0a920e3c1858050803702140d18233014618240c383470a8a0e342018489090a006c13e82890e1204040038021008d00a601885470062147c2eb80310006153402e80290a920e3c370809303260084045814b0dc2024c069805501fe02e61b68324805300a4040808b80ee150400340318062000c05c825100f2020c043808b03c607842338093037706ec21641e38a02146c2b641e181460b8205cc03100060c8405c8085011201ec2ad84f1000e09dc33383f304fa15da05cc3210172167427d41d1800a001a05cc005035100c602e803104a2049c05c8133023606361c785a2823703ac13c81e08173094409380b9034a163c22d811b09f502e622d86f50ad100c6190875109ee017401880290a4d00c601885af098615a2018c05d014600c405c818704ee199c1b685410caa001c0238039027e03fa014c5fb014600a40c380470296034c02a81d101ed000e0018558823710e4333400380060f2c02e8413014609240f18347031a1d9c08d41e18e6213f2093c0a301ae035402c85c68007000c2a140b9814600a2001c25100061482048c41105e9000e00181c90e6213da001c00309cd00a611c824b0261000e014809100da000c093409184a200a405c832300ba0244001875109e207841f44091805202e41e5805d0c621d4404884fd026218c4036827d068e0e3430284cb0455024601480038796000c0d440298052024401483cb0262094428f85d707960174125834984720b9e3a8854884970a8414f804704360fea014c75104a216bc128805d0146164c01484f103c3198c2d8402984a2028c2c9850707de00a415081e0805301741e5823904a2028c28383ef00620d24385852d0052052c023829f03c31874125402981a60b9c10d82e50052001c0c6824b03c207ac250844e867f0f941e8423985b218ca02ec05d0abd06961c7853c8177149c13a84fc814f021c0d2405d80ba1562052c6c3000d017605d805d0123024c0518549071e178202ec0bb01220174052854904720d7c2a380a700da020c093c32b09e9029e1af8547005e0e3c12b80d10246029c39f84f4814f095c01780a6814b049c02e835306b2151c16c80a509ea0dc419240bb8122017419f809b0176095c2dec58904610cfe04885bd00ba0cfc2f5838f06be15a40178257014e146c27e45eb805e0d7c12b80a70bd614f427d858f0e6117ae2b485b109f9029e04180a701a116f60488239067f017412b812706b2091c16c86430ef5029604180a48123049c048833f071a)))) (q (q (ReplayFast.packedGroup 6 0x2a41d3804503be016a022c43100a202a412880c3014e08dc128804480a3021c05483a70862014413b805b88e6117c11581a502e1014626e843109b211cc11b80a9000a1b6c02d829f054207fc2c5804700a200d41b680f70d0e163202dc4d9000a1b6c02d803d070204443aa81870596001a043c0a9055e021c1b680d308e6059c292858308fd059e14180d302ce14da069c0a9010e034c141827d086205ec27940d3830202a4043816706da034a0b3c1670301034e11b866704ee077a022c04501a50606054808704fa139421884d902f70e0402d40a988be120c157800302021392053c22104a2030c053408782f606340cb8555050609f404384310325021e11b827d010e060421880a907f20aac27740a9886209f404386710e0213bc0a780050ee20bd401e811101fe0b2c054418188e606040c7416784fa059a0cbc4e5046e09f421884d900b6001401e81110596001c06f81d0832b09e40c7418d82f60a0c13e818d09be14dc28e86b1032713cc0a78196831b15540bd84e308be09f40c684730302063c194845904460f1a0c8c6270aad063e278814f000a08fa0c6c3e507f20fdc2b187210a1d061e26c800500b61b6c01e81110836079407f417b850605ec26f85370862085c279417b84fa059c2714175806a0784266417383c61162097c08f01fd0446189841b0dc5033e0f9812e8027004c003408786c2095c01786270c7e063202dc671019d011602d82ad0326062c088802b0089016e0418079010e13bc0038407031605cc02d804481a7034c28b40a7830e10c408081ed032204040ca845f08e604041d3823102d605f40ba85f7000e063c0bd84f904fa09ac05381a4832301e40438007032205d432f41ed83da14020c3c1010862136400286db046205f42fd85ff0bee001c0a9823c8187030c2398181030e13da156c4ef03db020c0cac14f0462070c02f40c3846e065426d81ed04f2030a0f6c4db08e6117c080822b02e209f40c081ec832b11cc1e5810103320fbc0c084d90bf617dc0ca8603000a07fc2c5878f0db60782144c4af09a509ce1f883c684e3093c3a0410382061b5c22b823a820f0adc15a804f020d0146002805084d70fdc1e440a588de0292134c40904d10176005805c82cf09440b3419386c2064a010c469004109a61ac82e882f709440bd426188da0ce20d1c07f0345092e2368752848f002c34140b7860202da11fc1a90391065e35284cf032e001a097c12f057508e60968706846f08ac2ae417188e6121c08083a702e20ad40ec839482e311cc32c8487056a0adc1c98170845f093c268422b87e207a2063c1c906da0de41c0847b05ea105417c4051818e01420f6c0c304ae059c278814f0ee21b0c33881a903d9059e0b3817b00bd030e06184dc843f0e0431241a5834a122210bc0050106053c32e82f683db1ddc0e441e9882e0f0a0f2c2d10286004c0ff861a83c71bac376821f0955078613480f683bf09e42788005029e06a40e48379070206ec17a8007038a00e4198877c820f041c25941d184e207042c580fa839300143b441c381be06ec07c41bd806a176a0ddc379070202fa0d2c6ed056e041c1a0419d85ea066e1c080fe83270d5c16b81ec831b0b6c0c6418f86c2169c06a80db013e086a069c4730302034c280418d881616d20c3c5cf02d6191a0c0c2790b51059e0bd8231010e09141368167000d05ee04d824682e3013c0ec84bc82370bfc00a41018dea1562067c77105e903360e0877c818705dc12784d900ee08c204ec4ef00ef001436d40758bfe08442cb4051847a0bda018c5550c46138a001c0030abd003616580148007003401880cf001a000c010853a806300342a580030a7600c42b580ab086213fc02880ed0a510146141821d04ee131423582b5056e08a40ea804f020601d4259400d80a2116c18f852100a2000c03b8031001a008610e868e801b1dbc239869f0cce13cc1b68085066a123404e84150c2a14fc3c2820b0042001c00681d280ef0d4c18f40518062000c02885370a8e0c8427d80c304ee03b429240518062000c03b80cd00a219e42db851f02ee08c403c8087000e070c267827303ca046415640cd8b26148412e8177046201b42f840778a6211cc066849f09e501461b7847309ea02ac3558415000a01441c7854900ee001c01c817903a6105c2dd40ed84ba034a066c0cd0b261474069c08309a1033612e85930a3902ee01380d680a7014c1d9408b82e2001a018c0310ab1018e03d80ba80bb063c2624031811600c407680030116142c298803100ba018c2a480d3015611cc1c780eb00a20fe406640638a62034c080827d04da09bc03181c501c210ca080c21d0201018e03b8063000d022e018808b01dd040611d86650cb103be22d85208117000c110808b0a1209ac061c4730506199c2ba86fa811714cc141808a817f037c3b282f4814b06041f783d2806300c42a140a182ea1772018c03101420a0c075842e8143000c2188536806313dc18f80ef00620a0c02e80a50a2211cc3558659082a0e3403b800509aa001c0be803901410296077808300620a0c02e80a50b6619641c683c700ee00140b5800704620d1c06180bf00a90296018805d08020a0c392838d020202942ad410187f2154c1c68283020208dc04983468203040419240a585aa0d2c04980a48203) (q (ReplayFast.packedGroup 6 0xaf42e080fd813e090a028c06900a2051432040f7842610f207ac3730901034e05780d281e709c42ad40f187aa156a074c2690ab5039e212855a81cb0f2c1f640d38b5a156a066c5d50ab5030e16a855a8163062c2ad40af880e156a056c3cb081902a6202855a814f0f5c2ad40a18852156a04ec3cb05b10236196833301b5021e1b78417044a17c203ec3db0182171203bc3590cd101a61638069058501ce1b684150d3501c603680ae80d30834148405f858e0b0c14b85c080b7116c02740458002011202bc039025d0156037827b0b2900a601783530051014616382c102ae0a42024c2c905e900fe00584630a4d00ee18c844e806f00143ac4033851e1682012c137075e0434256828b099207d2001c15907b6000a011c03f084500761bd876c800300ec2af801d000209e427b401d86461174080801d000a009401985f7004500ce0128005055e02ac36d805e80470a8c2fd867100e2011a00ec17700ee007415282a7008e162c1048174803b01dc137826d0ee203740e081c5008e162c01a819c802f03f402b80f8800300ec2af800108c6007419480ad067900062ab860b002e00041cd80330ab60f8c2b2802280670f94011c1e90ab900060008017802e1562000c001092e0f12000c0170ab20e6c019802307c615940f48001056e048c01b8503064a00141b686db0391008e01980010046184c2ae40238b0e07a400082b50b0207f40114033802e156400083970065008e39180228067125c38c85f500921844019404988560e6c24b82d9069a0474023831b056e03a41924037825a0072019c497062e0e6c1aa402581be06ec03e402380020adc15a8129026a12f200ec001056d005e2cc80018c460002006c10501610006290801706de014413c82b304fa00ec137826d0002141426781c503821dc435280dd000e0bd4023808d007205f401185850c7200342b3400184fa0144136826f002e0e9c13c82b3055e007426781c503820004279870f071a03d424984a3085211042238025000e019c03480a7026100960be803303a50006140827f04fa0144136801d0382005c1d3832305de09bc1b782b3055e009400080e301ce1af4023803700921294263870f07660e3418484950926128c21a8441061e0c1c16e82d0804b09f413681c1038a133c13783a705660abc003817d00661c3c1c684950926128c220844703a50036012800c8047106c02d401d80a209f400b83a705660abc387838d099e09bc06e86a5092a124c2518441010d005e13e805104f20acc158802309ee09b413782790ee21a9406e80550a76133c0e281c1008e1ba400382f5006a05f4118824f0a2a1b1c3698017003a0054165856080ab1a943b8826d04f2133c0e281c100aa17fc038c0350b161dc404e40558b1601ca011c05104f213dc13e8023015609bc07980f101ba1a943b8826d055e133c0e281c10b16001c17a8161021e05f402c811b0b2d008e13e805104de03743528771015608cc136827906460abc26781c5038201c43748007008e05f402a82310046099204ec00705ea02340cd40738a760bd436c821e80a3014413e8123025a04dc27b877104da07142ac82f5070200f409d80fe80e30bd40038381007a1b2a028c07100a2075c15d4051865209f402882810212043405582bb01661c3c04e832500da0abc1b680a909de01cc28a81530185027603681770462093c299405180a201b413e803b055e02ac15d828b046602740cc8265046209b40b2817d0a9e13da04ec4a9096e12f4110816f04e501ce27786a50bfe017e02f86f280a300ec15d81f7064a012413e836f0ab2157427b855f04de125c06e849104da079c023403b80e600ec02882b7025a048c333836d019901ce01d8051056e04b409182b503de199c246836d082a0ca427b806d01fe03e406f80a105d50146218809d0076199c1b6827d046e0404194806d00e613c43b88051007a1af2066c32900da01cc063c1c909e10276218809d050609f411b803b091a105409d80a782ee082c05382310b2e093c27940a782ee08c40e6824f04de070421d84f2813b10c413e80a7024600ec333836d08e60884194806d013a030e27787710ce203fc01e82f4814f00ec2188283014e012437584ef0bfe1422053c03b057611cc14282870456029c25e40a9833e06841e340a784420276143828308be05ca01dc279013900ce019803b008e039417a409d89ee08dc053809c8097012c25e40a78836106405380e105e9029e20a869b06da0014053860a813b02e400282370c16027400280a78202069c003807d80fa1d540de81c2813b037c06e8087800e016e01c817d075901460e480fd0286162c07081ff0199013e2aa8045810e011402884e3015210c4027823704ee029c1f283f70186016c283851709de109404e814f000a16940e182f680b709dc02d84f1032a14ac1bc8381038d029e053804e80b700bc205825d0bb1013e1d3847308be1964243804f0569014627180a9086201441fc83a7014e016a061c4f90a46158c0a78083000a070c2128007007216ac07f40a7864a11e41e1405b88be1bb415b810306810146218845f09e611cc166814f090e147420f8083018d013e0ec8106808b10c404380a9074e0114166845f045611cc13b8487056a0adc0ec804f0dae07e425a813c808b10c40288237010e) (ReplayFast.packedGroup 6 0xf427b40bd86f613da05dc0e109ed02c60ba8219089901c60988070813f056c2c8409b8522167a04cc00b0db9025e28580010b350246082855e811b04f427b4085810a13da002c00509ed022e0a284f6811304a427b4081855e097c12d850680ef04d40d3859e803b04d403b801c80fb082c0ab407b83d6075202bc55f09321b3402b401983ae18ac05a800d003212f203cc21d0a6501de148815d0ded013e04b804e804f04d41c6816f004e1222038c1d502a901ae18a82f480c7060417a405982e6016202fc3fd0715016e2328235049501660ea8194803f05f41a14015802a007c25384b880af0a4c084404f850208ea020c0a1092900a613e8659071a07240c94027840a19f200ec13505860b040a48204802b0f341e881db0305004608b836a801f082c088400384ae00540088359000602740588618800700540088353001e064412b8637008201e403680b101460d341c6827d00060074045802701c6181411440278a4a0114297400f802a028c12b85d3000e0054051801106a6003c00182570052177c013813309f601142f485048053005412b81890c31009e0018015004e0642008c191002200540918003004f0074372401183220054051825701b200bc0158619031202c40088046801f064400a80a304ae05ec30c81890162003c2e3804700fa0046090809d0689003e015815901b1000e02f80150006095c05185d3009e001c04084f50112151c007817b06e218ea007c01504ae028c2e9804f000e003c31381b701620274319400f84ae009c03b8003002203a41ac805f0052147c007800b014618bc0138257036e17240bf81bf07c20f42027c01500be00a428f800b04ae18dc0bf833f0161000e12b80a30ba6000c00386370d52049c0588359013a0102001c05f0146095c01380290a3e034400585c70bd2000a014c2570146174c02f80f3085a00a409385470dea05ea020c257024e05ec051806b061a04642f48196803b095c05185d3003a0104051805f04ae147c00586270bd21d5c12482a10162011c014802b000606142a340418146095c055804108b6013c2f480708083095c05185d30156189c2f4875704920a8402380b10052015c13b804080af09d4027852e808313c40d485cc807305d403240158116005200ec42d045d005600a804109fa017c2a485790156013c04280590346001404f800703f600e40e781790192072c00e8090802b010427e805f0a9215e4055804f010a095c02c81a3018203140028007007205e402b808d0029010602f85490af202ac020805b0a4d010602f85490af203f4020869f0261010602f80410a91016612b85e90bca15e422f807b00c6172c15080470056000c06c8059026101ee12b85e500b204c406b80d50056051a02cc39109fa016422d852680b3095c2f4869f0af101062bc80fd04ae010404d807b0132035c02c80bc808315e4005827501fa095c05d809f0d86001c031802701b6000c02040bb84ae02ec2e5827d056e048c06c802b01f102ee0038063017503f602285688117095c045855681f317942e840e384ae026c07c82a901c602f605e806a81f31184015809b04ae046c00180d101c701b403d83290ae102f6071857e8117028c2f4405f80be022c0d9825701f202f4080408b84ae022c2e183db01fa06b4003809b051a090c02f81ab03b103f602f825702c6178c2e0829701f9022e02f81af04ae05a404581ad82f2017a07cc05f04ae06b40158295048501f6017817701b1017e03e805f038603e2080c02b03b901f603e810103120f6c12b81b501b200ac0d881dd852a0afa0dac10103120f6c12b809f0482170415f410184ae04040da802b052a077203ec07d04260af4337407d80fa095c34e41dd81f20afa0ecc257057d07560ac8147828e011a0e8c1d5097907363068522839305d4148411d823a05cc0c54037806e13620e3c45b0aa9070e10083da838300bc1af80da8227094c10a8113026a0b02089c135022503b612980b10ebd01c632680ed09da00042a880710651042e130833d04960f341f3804d05be042c0ed8437004506f6205817305d903b622d8571064a0dd40768504820b05940824113852a057402f4069849a01a416081130c8106ee0ff844c834f05240ae804682af102c0ab41a58406113a00bc0e1002d065e1b481968343057410c82c482ab05540c5419f82aa054c0c6419d81861c6a030c18f00c206320abc17308a103e612f80f88227044c38640f782ae03da02fc25300bd010e1bd84b08007010c001419b874e0c720cbc3a7074506561df855883270ef42ac418f877615620c6c3b70ab1062e1e0855882b305642ac415d82ba15620a1c1430ab1051e0a38558829305242ac418786f215620c0c3770ab1056e0ad855882fb0d3c2ac417b86ae15620bbc3610ab105d618d855882e70c5c2ac4171876a15620b7c39d0ab1059e1cf855882cb0e642ac4161873615620aac3130ab1054e1be8558829f125c2ac414586fe156209ec14f0ab104ee0a98558826b12742ac413186ba1562097c49b0ab104a60aa8558823b0d6c2ac40bf89ee0bcc1788005017e1064064800681f30f6c0c486210b89005e00b85db01f1046e12b809b0bd104462058732821f0774211410981421242083c353024d0416050848e805300a404e872a82070a44137410184be))) (q (ReplayFast.packedGroup 6 0x10401f80ef04f20dcc2ae8601044e05ac0238553008614ca023c27906e604cc15d845503ae06640958053097900fe1e18415007d010e12b800e8083138c0cc804106e604cc13c863d08aa168c09c81d7021a12f2020c3c3082a157401fc03901be02f417a806f05f1004e2f1801280730214016403180b20322016c0e300f50006000800d0aa9008e011850c805702141af80e3005a01f2011c02308b6032a011c0190011007e1f8855c8023081c04482c48013002406680a1004a069c16280930c8100262a180090046003622d800b0a410026271802b003e008c0358023001208ac2ae800d006200341058199002a004401c82fb083202a200ac3e5002a154a015c45b0045007e01585210a86008c098800904561574018803f0162007c020819f013a02a2018c131006100fe2ae82d70aae00fc03680af014d00fe10e83e50086154c02d804d01b100e603680af089d008e00480230a8500ae00682368047008c030855480471554393822b0aba01f4105808d006a00ac01c401180da03c2004c50d0a86012c011800908b60fe41338047045615740068011007e14cc02c810b048a107c36a806c808f09e433b85208047150c0258009045615740068131004614cc085804903aa01bc023815300c5008e13c80cf01ca01940f88067014a008c092828108a5019e04880e700920bd40a9807080cb02dc15a40618002138a025c5550e4e0022008c0b1022e05f40cf804105ea0604008818f00c203aa020c06f02350026004850b0082136c00580970a0d002602085430012155422d804b001201942aa808b018e01fc04780c280cb002c271400980020fd427580b90096001405f807d03fe00d40ba811100ca03140338009000d011e006818b031e05d40688049008d012e07f80fd023101060208555046e022c046800d023a012a035c03f01460262020c50d011a0354006806b02ee05cc0c58195008203440ff81bb00ea086c080804680d7182c04180f502d608c4128811f015a14d41f3806a815b0394006806b00fa02b40ba8211089d03d607a811f882a0034035807d015a05d4108845081eb1ad4035c06d001a039c03e809100d503561fa855c81870014003407d804a02fc023407b818a009405f80d48093030c0244051809e014201dc04f007601ea018c07d005e010401881bc8147028c08b40e381c603d408c40f381d203cc08cc025008d02d616180b50c81012e0458131010a012a084c19300821132072c41f01c9030606f80c10189040e08180dd008d03e60748046817f02fc06e826e81b309dc3ce824703a20ad206ac035008d02de13e80d48127034406b407b816601b402780d480d3024c034407381d20afa025c0b702110106039800d00f601d408c80d906ca010407c8181009615541b6860d0e2e137206cc07b088a10fc08c8173001a19b203dc00d01b201ea08cc00d0eba0f941fb83f900da046428740d986ca036208dc0b101b101ee18184c0803b096400e401f8162007a025c04b088a110420a836d0d3601d40d3869b01420b12025c45b081e0c0c02580f905e9012e08f811b04ba0944181836d07120d941b3844308821054025826f00f6065208fc40f06060db417a818101f2155408f871709c1047e20a836d0b7d046e2078303082a0db417a81810aaa1a6c03683e5064d0396052806c8097107c0bd81770d3601b4072804b014a0f9c29a404b8a26012c28740b3816a02cc0234119815e036406a817102420692054c09105e9004608f8010807702a401d411782fa02c41a34111806a03ea05bc0b70189043e02c86708217016406a4109810a022c19a410581b6001a080c03500c9012603a80d4806305cc08e840b031a045401882030c960122075c0eb02bd03ee07d84f681ff050c27b40fd827613da07cc18709ed03d609f84f681e7050427b4035806a13da047c08f09ed03a60a884f681c7052c27b40e1829a13da03fc07f09ed020e04184f681bf0e0c27b40dd81ba13da06dc0df09ed0366247855e81af124c2af40d58922157a068c1670abd0336097855e81870a942af40bf854e157a05ac29d0abd02ce14d855e81430a4c2af40938532157a03ac42b0abd01be213855e80db02842af40598546157a027c4990abd012e236810a808b09e407a404388e2013a020c17700b100f60228554806305942af40258bce157a00cc6f50aa900360a7855e801709dc00580010aaa08ac2ae800d0b3204dc15d81ef03ae00f4018855307ee006402683c70786088c347845908ea009201ec27d0aba002c2ab8413067202542af838d0082002c1f283cd07a21c040878289030500c6005835100620f942e783cd07a20f0c380816b083e05fc20a850d0816112c0dc830905ca1a8c1d8403186a202a40ce80c3019a0e3404983b101660c2433a401780161a3a006c277015600c4115855d0086115c10e860108fa14cc1b68415002e08b40b5816d007a04b411c82bb016a00340eb804a807b01d427b401780da01bc11184f7078e173c00b83f701ce0bd401e85528087002c13b822b0aba02ac018833b044e1a3c037816b02da157c27b850d041602fc38f82f502ca010a058c1610abd027e10a8135013d009e239845f026a05d40ae81a1004e09f40c9848706da107c34d8415016103263b884f6818b03fc27b403d85920e0c01e83108183) (q (ReplayFast.packedGroup 5 0x148434f8005000600042aa845f000e02140048521059a005c286821d0a66095c0838412801300140e34007800e150c0028555001a138a003c0050aaa116c290800b000e006c2864007800e0022005c0050aaa002422d852101da0c12004c00108e614cc000845f000a155422c821d01dd001e129828d0071001637a8003800a000c000845f011208ac2ae820f026a0b1413e83df0cb2107c1c6810902ea026a001c0030e4e1552002c005000703bc166822b0a1a000c004800708b6002c00085210a6600842ab400b800204c423985210a660a0c02e4007800e150a001c0090262157410582570006102c017800f0e5a004c0de40038012000c19b855d05ae034c11980ab0002117c00a4009800e138c22d85210016150a003c55d013e1574004801d09ba044c00e851d000e025429340078002009c1488006801315742718009022614ca004c00108be04d402a808b002202240144007806601da002c001007a150a000c001000a001c1fc81e90012157402780690a65002602b855c800f00040028237000e013c107802c800f096428640058a420064002865b0011001600080250002008c1f5800101e60024000802307e2021c0028253000e1442002c0190002008c139816b086a02ac1318207000a01f401a81d30396071420e830305f603ec26b8104800f001430b8031021e036c17a801f000d008e011855c803f023c06040198002002400c801f0a4205b41c38025807600aa00fc4e30a4200641fc800104aa026403c83c3003205b4113847708b10066000800900320dcc00f802509ba136c13d82070e521574027802d81420b02012c001001200b40128506805b0dcc13d872900a2157200fc00109c6097c28640198002002400f802d007e013c00c84db040e00ae05080f3057d00662ae841701c2157401b8019014200ac15f850f03de017a00cc0e1003100de28880a10d7d006635f8085003202cc060819b006a03da016c001003e00b42728037014203cc060826f04da02ec25d402d8002097c0708511010a0304050802d017a1af201dc20d00f9007e0008009003e00ec01f804f0aba021c290403b8076137426d8087008100ee3068080803f00041f283f7003e00ec0e6403f808600fc10384da808700fc07080b4804b028435f802507b500ee036820f0075008e10780228083081c011855c807f0b0416380e9016500e63ab861701ba040c2e080728047013c0508049058a035c08a80f8803302140e040018a8600042a18023001208ac00c803f09c60f941f0803902660dcc2ae806d0416011420a8763089500e61f2855d0072037c05e80e705e900fe00c84e30aba) (ReplayFast.packedGroup 0 0xa1554000800308b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292756 : (runProg 5 (evenMask 217) (s2292756,get4 s2292756 0) p2292756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h22 h28 h33 h44 h50 h58 h60 h62 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u67 := (R u33 Z3913 33)
  have u86 := (R u33 (R Z4003 u22 22) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292756 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1213,Z2666,(R u65 Z21 65)⟩,⟨Z477,Z1559,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z477⟩,⟨Z705,(R u101 Z1938 101),Z3975,Z705⟩,⟨Z926,Z2370,Z4158,Z926⟩⟩,⟨⟨Z178,Z1288,Z2811,Z178⟩,⟨Z526,(R u93 Z1591 93),(R (R Z3313 u124 124) u126 126),Z526⟩,⟨(R u71 Z751 71),(R Z2060 u103 103),(R u33 Z4020 33),(R u71 Z751 71)⟩,⟨Z989,Z2420,Z989,Z989⟩⟩,⟨⟨(R u71 Z320 71),Z1384,Z2887,(R u71 Z320 71)⟩,⟨Z579,(R Z1654 u94 94),Z3555,Z579⟩,⟨Z787,Z2214,Z4049,Z787⟩,⟨(R u93 (R u86 Z1051 86) 93),Z2487,(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1442 u124 124),(R u60 (R u57 Z3001 57) 60),(R u71 Z369 71)⟩,⟨(R u93 Z635 93),(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),Z3945,(R u93 Z635 93)⟩,⟨Z809,Z2267,Z4107,Z809⟩,⟨(R u71 Z1163 71),Z2647,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u86 Z1220 86),Z2683,(R u65 Z63 65)⟩,⟨Z481,(R Z1574 u29 29),(R (R Z3234 u64 64) u191 191),Z481⟩,⟨(R u7 Z722 7),Z2011,Z3982,(R u7 Z722 7)⟩,⟨Z948,(R Z2380 u126 126),Z948,Z948⟩⟩,⟨⟨Z182,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2837,Z182⟩,⟨(R Z541 u67 67),Z1597,Z3382,(R Z541 u67 67)⟩,⟨Z764,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z4027,Z764⟩,⟨(R (R Z996 u28 28) u148 148),Z2437,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z334,(R (R Z1391 u89 89) u123 123),Z2907,Z334⟩,⟨Z586,Z1749,Z3754,Z586⟩,⟨Z794,(R (R Z2220 u105 105) u123 123),Z4071,Z794⟩,⟨(R u86 Z1121 86),(R (R (R u50 (R Z2567 u34 34) 50) u58 58) u178 178),(R u86 Z1121 86),(R u86 Z1121 86)⟩⟩,⟨⟨(R u65 Z424 65),(R u93 Z1487 93),(R u57 Z3011 57),(R u65 Z424 65)⟩,⟨(R Z647 u69 69),Z1868,Z3955,(R Z647 u69 69)⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z2317 101),Z4132,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1172 71),(R u50 Z2651 50),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u86 Z1224 86),(R u101 Z2736 101),(R u65 Z70 65)⟩,⟨Z490,(R u93 Z1582 93),(R (R Z3259 u123 123) u125 125),Z490⟩,⟨(R u71 Z736 71),Z2049,Z3990,(R u71 Z736 71)⟩,⟨Z958,Z2389,Z958,Z958⟩⟩,⟨⟨Z284,(R (R Z1335 u89 89) u94 94),(R Z2853 u103 103),Z284⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1608,Z3390,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z773,(R u122 Z2159 122),Z4035,Z773⟩,⟨Z1002,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1002,Z1002⟩⟩,⟨⟨(R u7 Z343 7),Z1423,Z2911,(R u7 Z343 7)⟩,⟨Z593,(R (R Z1762 u97 97) u114 114),Z3824,Z593⟩,⟨Z798,Z2251,Z4078,Z798⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R (R Z2618 u35 35) u49 49) u179 179),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩⟩,⟨⟨Z453,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u57 Z3015 57),Z453⟩,⟨Z679,(R u101 Z1892 101),Z3962,Z679⟩,⟨(R u86 Z891 86),Z2342,Z4139,(R u86 Z891 86)⟩,⟨Z1187,(R u60 (R u50 Z2658 50) 60),Z1187,Z1187⟩⟩⟩,⟨⟨⟨Z159,Z1228,(R u86 Z2783 86),Z159⟩,⟨Z520,Z1586,Z3299,Z520⟩,⟨(R u71 Z745 71),Z2056,Z3995,(R u71 Z745 71)⟩,⟨Z970,Z2411,Z970,Z970⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z1363 u28 28) u155 155),Z2875,(R u86 Z290 86)⟩,⟨Z575,(R (R (R Z1631 u28 28) u64 64) u160 160),Z3505,Z575⟩,⟨Z778,(R (R (R (R Z2191 u35 35) u41 41) u44 44) u171 171),Z4042,Z778⟩,⟨Z1019,Z2483,Z1019,Z1019⟩⟩,⟨⟨(R u71 Z365 71),Z1431,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185),(R u71 Z365 71)⟩,⟨Z597,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3939,Z597⟩,⟨Z802,Z2258,(R u33 Z4089 33),Z802⟩,⟨(R u7 Z1139 7),(R (R Z2642 u113 113) u123 123),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨Z469,(R u62 Z1516 62),(R u62 Z3178 62),Z469⟩,⟨(R Z701 u94 94),(R u101 Z1933 101),Z3968,(R Z701 u94 94)⟩,⟨(R u86 Z902 86),Z2359,Z4146,(R u86 Z902 86)⟩,⟨(R Z1205 u22 22),(R u60 (R u50 Z2662 50) 60),(R Z1205 u22 22),(R Z1205 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1215,(R u60 Z2667 60),(R u65 Z22 65)⟩,⟨Z478,Z1560,Z3211,Z478⟩,⟨(R u7 Z710 7),(R u101 Z1939 101),Z3976,(R u7 Z710 7)⟩,⟨(R (R Z938 u3 3) u17 17),Z2373,Z4161,(R (R Z938 u3 3) u17 17)⟩⟩,⟨⟨Z179,Z1296,(R (R Z2830 u39 39) u53 53),Z179⟩,⟨Z529,(R u93 Z1592 93),(R (R Z3316 u124 124) u126 126),Z529⟩,⟨Z758,Z2117,Z4022,Z758⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2432 u103 103),(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1388 u89 89),Z2888,(R u71 Z321 71)⟩,⟨Z580,(R Z1655 u94 94),Z3610,Z580⟩,⟨Z788,(R (R Z2217 u105 105) u123 123),(R u33 Z4065 33),Z788⟩,⟨(R u93 (R u86 Z1054 86) 93),(R (R (R u50 (R (R Z2562 u34 34) u49 49) 50) u58 58) u178 178),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1444 u124 124),(R u60 (R u57 Z3002 57) 60),(R u71 Z370 71)⟩,⟨(R u93 Z637 93),(R (R (R Z1843 u35 35) u44 44) u164 164),(R u33 Z3946 33),(R u93 Z637 93)⟩,⟨(R u65 Z840 65),(R Z2270 u124 124),Z4109,(R u65 Z840 65)⟩,⟨(R u71 Z1167 71),(R u50 Z2648 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u86 Z1221 86),Z2692,(R u65 Z65 65)⟩,⟨Z482,(R Z1579 u29 29),(R (R Z3235 u64 64) u191 191),Z482⟩,⟨(R u7 Z723 7),Z2028,Z3984,(R u7 Z723 7)⟩,⟨Z952,(R Z2381 u126 126),Z952,Z952⟩⟩,⟨⟨Z184,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2841,Z184⟩,⟨Z546,Z1598,Z3384,Z546⟩,⟨Z768,(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z4029,Z768⟩,⟨Z997,Z2439,Z997,Z997⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1393 u89 89) u123 123),Z2908,(R u7 Z340 7)⟩,⟨Z588,Z1751,Z3756,Z588⟩,⟨Z795,(R Z2221 u123 123),Z4072,Z795⟩,⟨(R (R u86 Z1123 86) u94 94),Z2594,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R u57 Z3012 57),(R (R Z436 u89 89) u105 105)⟩,⟨Z652,Z1869,Z3956,Z652⟩,⟨Z864,(R (R Z2325 u105 105) u125 125),Z4133,Z864⟩,⟨(R u71 Z1175 71),Z2654,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1225,(R (R Z2748 u113 113) u125 125),(R u65 Z71 65)⟩,⟨Z493,(R u93 Z1583 93),(R (R Z3260 u123 123) u125 125),Z493⟩,⟨(R u71 Z739 71),Z2051,Z3991,(R u71 Z739 71)⟩,⟨Z961,Z2401,Z961,Z961⟩⟩,⟨⟨(R u86 Z285 86),Z1341,(R Z2857 u103 103),(R u86 Z285 86)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1609,Z3469,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z774,Z2161,(R u33 Z4036 33),Z774⟩,⟨Z1008,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1008,Z1008⟩⟩,⟨⟨(R u7 Z344 7),Z1425,(R u57 Z2919 57),(R u7 Z344 7)⟩,⟨Z594,(R (R Z1763 u97 97) u114 114),Z3825,Z594⟩,⟨Z799,Z2253,(R u33 Z4079 33),Z799⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z2619 u35 35) u179 179),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩⟩,⟨⟨Z456,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u62 (R u57 Z3106 57) 62),Z456⟩,⟨Z680,(R u101 Z1901 101),Z3963,Z680⟩,⟨Z892,(R u62 Z2345 62),Z4140,Z892⟩,⟨Z1199,(R u50 Z2659 50),Z1199,Z1199⟩⟩⟩,⟨⟨⟨Z160,Z1233,(R u86 Z2795 86),Z160⟩,⟨Z522,Z1588,Z3300,Z522⟩,⟨(R u71 Z746 71),Z2057,Z3998,(R u71 Z746 71)⟩,⟨Z971,Z2414,Z971,Z971⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z1364 u28 28) u155 155),(R (R Z2880 u64 64) u184 184),(R u86 Z292 86)⟩,⟨Z576,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3506,Z576⟩,⟨Z779,(R (R (R Z2193 u41 41) u44 44) u171 171),Z4043,Z779⟩,⟨Z1020,Z2484,Z1020,Z1020⟩⟩,⟨⟨(R u71 Z366 71),Z1432,(R u122 (R u121 Z2982 121) 122),(R u71 Z366 71)⟩,⟨Z598,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3940,Z598⟩,⟨Z803,Z2260,(R u33 Z4093 33),Z803⟩,⟨(R u7 Z1148 7),(R Z2643 u113 113),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨Z470,(R u62 Z1519 62),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z470⟩,⟨(R Z702 u94 94),(R u101 Z1934 101),Z3971,(R Z702 u94 94)⟩,⟨Z904,Z2362,Z4148,Z904⟩,⟨(R u86 Z1209 86),(R u50 Z2663 50),(R u86 Z1209 86),(R u86 Z1209 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1217,Z2679,(R u65 Z31 65)⟩,⟨Z479,Z1562,(R (R Z3232 u64 64) u191 191),Z479⟩,⟨(R u7 Z713 7),(R u101 Z1940 101),Z3979,(R u7 Z713 7)⟩,⟨Z945,(R Z2376 u126 126),Z4164,Z945⟩⟩,⟨⟨Z180,Z1305,Z2833,Z180⟩,⟨Z535,(R u93 Z1594 93),Z3328,Z535⟩,⟨Z761,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z4025,Z761⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2434 u103 103),(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1389 u89 89) u123 123),Z2889,(R u71 Z330 71)⟩,⟨Z581,(R Z1656 u94 94),Z3613,Z581⟩,⟨Z790,(R Z2218 u105 105),Z4067,Z790⟩,⟨(R u93 (R u86 Z1058 86) 93),(R (R (R u50 (R Z2563 u49 49) 50) u58 58) u178 178),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩⟩,⟨⟨Z386,(R Z1445 u124 124),(R u60 (R u57 Z3003 57) 60),Z386⟩,⟨(R u93 Z641 93),Z1851,Z3951,(R u93 Z641 93)⟩,⟨(R u65 Z843 65),(R u101 Z2304 101),Z4110,(R u65 Z843 65)⟩,⟨(R u71 Z1169 71),(R u60 (R u50 Z2649 50) 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u86 Z1222 86),(R (R Z2697 u114 114) u124 124),(R u65 Z68 65)⟩,⟨Z483,(R u93 Z1580 93),(R (R Z3236 u64 64) u191 191),Z483⟩,⟨(R u7 Z725 7),Z2029,(R u33 Z3985 33),(R u7 Z725 7)⟩,⟨Z954,Z2382,Z954,Z954⟩⟩,⟨⟨Z185,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2843,Z185⟩,⟨Z547,Z1604,Z3386,Z547⟩,⟨Z770,Z2154,Z4030,Z770⟩,⟨Z999,(R (R (R Z2456 u44 44) u64 64) u176 176),Z999,Z999⟩⟩,⟨⟨(R u7 Z341 7),Z1421,Z2909,(R u7 Z341 7)⟩,⟨Z591,Z1756,Z3757,Z591⟩,⟨Z796,(R (R Z2222 u105 105) u123 123),Z4074,Z796⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R (R Z2615 u35 35) u49 49) u179 179),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩⟩,⟨⟨Z440,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u57 Z3013 57),Z440⟩,⟨Z664,Z1870,Z3959,Z664⟩,⟨(R u50 Z879 50),Z2329,Z4135,(R u50 Z879 50)⟩,⟨Z1177,(R u60 Z2655 60),Z1177,Z1177⟩⟩⟩,⟨⟨⟨Z87,Z1226,Z2753,Z87⟩,⟨Z503,Z1584,(R (R Z3263 u123 123) u125 125),Z503⟩,⟨(R u71 Z740 71),Z2053,Z3992,(R u71 Z740 71)⟩,⟨(R Z966 u67 67),(R (R Z2404 u39 39) u45 45),(R Z966 u67 67),(R Z966 u67 67)⟩⟩,⟨⟨(R u86 Z287 86),Z1358,Z2859,(R u86 Z287 86)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3472,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z775,(R Z2165 u105 105),Z4038,Z775⟩,⟨Z1017,Z2463,Z1017,Z1017⟩⟩,⟨⟨(R u71 Z361 71),Z1426,(R u57 Z2922 57),(R u71 Z361 71)⟩,⟨Z595,Z1799,Z3866,Z595⟩,⟨Z800,Z2254,(R u33 Z4085 33),Z800⟩,⟨(R u7 Z1135 7),Z2626,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨Z459,Z1512,(R u62 Z3166 62),Z459⟩,⟨Z685,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3965,Z685⟩,⟨(R u86 Z895 86),(R u62 Z2348 62),Z4142,(R u86 Z895 86)⟩,⟨Z1200,(R u50 Z2660 50),Z1200,Z1200⟩⟩⟩,⟨⟨⟨Z161,(R u57 Z1239 57),(R (R Z2800 u114 114) u126 126),Z161⟩,⟨Z523,Z1589,Z3310,Z523⟩,⟨(R u71 Z748 71),(R Z2058 u103 103),Z4017,(R u71 Z748 71)⟩,⟨Z976,Z2415,Z976,Z976⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1366 u28 28) u155 155),(R (R Z2885 u64 64) u184 184),(R u86 Z293 86)⟩,⟨Z577,Z1641,Z3545,Z577⟩,⟨Z780,(R (R (R (R Z2194 u35 35) u41 41) u44 44) u171 171),Z4045,Z780⟩,⟨Z1021,Z2485,Z1021,Z1021⟩⟩,⟨⟨(R u71 Z367 71),Z1434,(R (R (R u122 (R Z2998 u114 114) 122) u124 124) u126 126),(R u71 Z367 71)⟩,⟨(R u93 Z628 93),Z1818,Z3942,(R u93 Z628 93)⟩,⟨Z804,Z2262,(R u33 Z4095 33),Z804⟩,⟨(R u7 Z1149 7),(R (R Z2644 u113 113) u123 123),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨Z472,Z1553,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z472⟩,⟨(R Z703 u94 94),(R u101 Z1936 101),Z3972,(R Z703 u94 94)⟩,⟨(R u86 Z907 86),Z2366,Z4149,(R u86 Z907 86)⟩,⟨(R u86 Z1210 86),(R u60 Z2664 60),(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u86 Z1219 86),Z2680,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z480,Z1563,(R (R Z3233 u64 64) u191 191),Z480⟩,⟨(R u7 Z714 7),Z1957,Z3981,(R u7 Z714 7)⟩,⟨Z947,(R Z2378 u126 126),Z947,Z947⟩⟩,⟨⟨Z181,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2834,Z181⟩,⟨Z538,(R u93 Z1595 93),Z3357,Z538⟩,⟨Z762,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z4026,Z762⟩,⟨(R (R Z995 u28 28) u148 148),Z2435,(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1390 u89 89) u123 123),Z2894,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z582,(R Z1658 u94 94),Z3696,Z582⟩,⟨Z791,(R (R Z2219 u105 105) u123 123),Z4070,Z791⟩,⟨(R u86 Z1115 86),(R (R (R u50 (R (R Z2565 u34 34) u49 49) 50) u58 58) u178 178),(R u86 Z1115 86),(R u86 Z1115 86)⟩⟩,⟨⟨(R u65 Z418 65),(R Z1446 u124 124),(R u57 Z3010 57),(R u65 Z418 65)⟩,⟨(R u93 Z644 93),Z1854,Z3952,(R u93 Z644 93)⟩,⟨(R u65 Z849 65),(R u101 Z2311 101),Z4113,(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),(R u50 Z2650 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u86 Z1223 86),(R u101 Z2729 101),(R u65 Z69 65)⟩,⟨Z484,(R u93 Z1581 93),(R (R Z3258 u123 123) u125 125),Z484⟩,⟨(R u71 Z733 71),(R (R Z2034 u38 38) u39 39),Z3987,(R u71 Z733 71)⟩,⟨Z956,Z2388,Z956,Z956⟩⟩,⟨⟨Z187,(R u122 Z1329 122),Z2850,Z187⟩,⟨Z551,Z1606,Z3388,Z551⟩,⟨Z772,(R u122 Z2155 122),Z4033,Z772⟩,⟨Z1000,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1000,Z1000⟩⟩,⟨⟨(R u7 Z342 7),Z1422,Z2910,(R u7 Z342 7)⟩,⟨Z592,(R (R Z1761 u97 97) u114 114),Z3823,Z592⟩,⟨Z797,Z2250,Z4075,Z797⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z2616 u49 49) u179 179),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩⟩,⟨⟨Z452,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u57 Z3014 57),Z452⟩,⟨Z668,(R u101 Z1891 101),Z3960,Z668⟩,⟨(R (R (R Z885 u2 2) u17 17) u22 22),(R u62 Z2341 62),Z4136,(R (R (R Z885 u2 2) u17 17) u22 22)⟩,⟨Z1182,(R u60 Z2656 60),Z1182,Z1182⟩⟩⟩,⟨⟨⟨Z141,Z1227,(R u62 (R u50 Z2764 50) 62),Z141⟩,⟨Z512,Z1585,Z3298,Z512⟩,⟨(R u71 Z742 71),Z2054,Z3994,(R u71 Z742 71)⟩,⟨(R Z968 u67 67),(R (R Z2408 u39 39) u45 45),(R Z968 u67 67),(R Z968 u67 67)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z1362 u28 28) u155 155),Z2862,(R u86 Z289 86)⟩,⟨Z574,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3488,Z574⟩,⟨Z777,Z2170,Z4041,Z777⟩,⟨Z1018,Z2482,Z1018,Z1018⟩⟩,⟨⟨(R u71 Z362 71),Z1428,(R u57 Z2925 57),(R u71 Z362 71)⟩,⟨Z596,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3868,Z596⟩,⟨Z801,Z2256,(R u33 Z4087 33),Z801⟩,⟨(R u7 Z1137 7),(R (R Z2641 u113 113) u123 123),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨Z467,(R u62 Z1513 62),(R u62 Z3167 62),Z467⟩,⟨(R Z699 u94 94),(R u101 Z1932 101),(R u33 Z3966 33),(R Z699 u94 94)⟩,⟨(R u86 Z901 86),Z2356,Z4143,(R u86 Z901 86)⟩,⟨Z1202,(R u60 (R u50 Z2661 50) 60),Z1202,Z1202⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R (R Z1256 u9 9) u17 17) u29 29),Z2806,(R (R Z162 u2 2) u3 3)⟩,⟨Z525,(R u93 Z1590 93),(R (R Z3312 u124 124) u126 126),Z525⟩,⟨(R u71 Z749 71),(R Z2059 u103 103),Z4019,(R u71 Z749 71)⟩,⟨Z982,Z2418,Z982,Z982⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1373,Z2886,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z578,(R Z1653 u94 94),Z3548,Z578⟩,⟨Z785,(R (R (R Z2195 u35 35) u44 44) u171 171),Z4046,Z785⟩,⟨Z1022,Z2486,Z1022,Z1022⟩⟩,⟨⟨(R u71 Z368 71),Z1437,(R u60 (R u57 Z3000 57) 60),(R u71 Z368 71)⟩,⟨(R u93 Z631 93),(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),Z3943,(R u93 Z631 93)⟩,⟨Z805,Z2264,(R u33 Z4101 33),Z805⟩,⟨(R u71 Z1161 71),(R (R Z2646 u113 113) u123 123),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨Z473,Z1558,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z473⟩,⟨(R Z704 u94 94),(R u101 Z1937 101),Z3973,(R Z704 u94 94)⟩,⟨Z917,Z2368,Z4152,Z917⟩,⟨(R u86 Z1212 86),(R u60 Z2665 60),(R u86 Z1212 86),(R u86 Z1212 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2292756 ok2292756)
