import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2458822 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12214919222) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361732267) (lf 1794255) (lf 13577312605488510992464)) (node (node (lf 3288604689) (lf 102266124582956) (lf 3288604689) (lf 3288604689)) (lf 132503030833297) (lf 794649) (lf 16846250171)) (node (node (lf 102814874558611) (lf 131954281152576) (lf 102814874558611) (lf 102814874558611)) (lf 9224227824150620029082) (lf 1876069) (lf 3293455)) (node (node (lf 15235063971) (lf 139654083887216) (lf 15235063971) (lf 15235063971)) (lf 106115691421873) (lf 15772442795) (lf 3277151))) (node (node (node (lf 78582687194285503361908741) (lf 15033491552) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 97318390292645) (lf 1695823) (lf 974899)) (node (node (lf 5570207763) (lf 105565196386356) (lf 5570207763) (lf 5570207763)) (lf 12550840499) (lf 2072795) (lf 2089087)) (node (node (lf 12684861589) (lf 16107044931) (lf 12684861589) (lf 12684861589)) (lf 106115557073053) (lf 1044961022799544484) (lf 3309861)) (node (lf 11611185315) (lf 1728707) (lf 68726792429613) (lf 3178857))) (node (node (node (lf 1368199) (lf 12885426200) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 132506252353737) (lf 2023543)) (node (node (lf 99516339626131) (lf 109963377180726) (lf 99516339626131) (lf 99516339626131)) (lf 103915996995733) (lf 123710025195735) (lf 141304359002353)) (node (node (lf 12819112095) (lf 14362992726) (lf 12819112095) (lf 12819112095)) (lf 35738356211743) (lf 9076843046387410583718) (lf 3522869)) (node (lf 8412526040113556504708) (lf 56630687899719) (lf 139104127590605) (lf 3252619))) (node (node (node (lf 918820095555379332) (lf 102265050841116) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446957) (lf 1613973) (lf 2056315)) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 17248821471) (lf 3227907)) (node (node (lf 35736342700049) (lf 131955757547606) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117039) (lf 132506789404873) (lf 3547567)) (node (lf 15637733541) (lf 1044945627757707400) (lf 110620845065368920025317422) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 12886007872) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 1925339) (lf 132507192107241)) (node (node (lf 14026940557) (lf 109962706092076) (lf 14026940557) (lf 14026940557)) (lf 132504104607889) (lf 6376087579) (lf 208915598884972)) (node (node (lf 981886983952629915) (lf 647235) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557187765) (lf 59930162520101) (lf 3277079)) (node (lf 15235113123) (lf 869299194305052832) (lf 62129722712165) (lf 3490145))) (node (node (node (lf 11074117765) (lf 15436144742) (lf 11074117765) (lf 11074117765)) (lf 6936768500368374268044) (lf 909391) (lf 13651140118577370775602)) (node (node (lf 12013707411) (lf 12080242740) (lf 12013707411) (lf 12013707411)) (lf 12282388643) (lf 1843357) (lf 14093884496544365527102)) (node (node (lf 2214846487) (lf 17046683715) (lf 2214846487) (lf 2214846487)) (lf 139100905971885) (lf 61029942616103) (lf 3326247)) (node (lf 125905692565667) (lf 55530236715013) (lf 132507057873125) (lf 3244399))) (node (node (node (lf 9740205138888510980100) (lf 647192) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819243183) (lf 8265082710607389065360) (lf 974903)) (node (node (lf 10537312389) (lf 123157516910646) (lf 10537312389) (lf 10537312389)) (lf 99517749035156) (lf 140202833862815) (lf 141304358904001)) (node (node (lf 14966579355) (lf 15302516836) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 62129454243941) (lf 3473719)) (node (lf 56628540203047) (lf 7896134315035445444742) (lf 9298240007368016167084) (lf 3449251))) (node (node (node (lf 647215) (lf 109961632350236) (lf 647215) (lf 647215)) (lf 11216124826914795126800) (lf 122609976631447) (lf 8389615675)) (node (node (lf 18143619768341) (lf 131953878499386) (lf 18143619768341) (lf 18143619768341)) (lf 1107989974220062870) (lf 1153045214564843680) (lf 3350935)) (node (node (lf 106113677910173) (lf 126458870415456) (lf 106113677910173) (lf 106113677910173)) (lf 140200551866543) (lf 16175145189) (lf 3227975)) (node (lf 127555161342116) (lf 745549) (lf 140203907735783) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 13422878792) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 14027432133) (lf 9445818464107210014928)) (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (lf 3959857203) (lf 1794203) (lf 25502392428)) (node (node (lf 1279039888305635348) (lf 14362001475) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 103916399665325) (lf 13134568226422340206660) (lf 3522841)) (node (lf 55528357404707) (lf 1153027620231053472) (lf 68726792478765) (lf 3391845))) (node (node (node (lf 13221798021) (lf 16912539772) (lf 13221798021) (lf 13221798021)) (lf 8707709974640019669132) (lf 1958095) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 125356405981236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 2072733) (lf 140204578824383)) (node (node (lf 4228112411) (lf 117661166649416) (lf 4228112411) (lf 4228112411)) (lf 9298010295745849426076) (lf 108203214782563847118569510) (lf 3522861)) (node (lf 15369347237) (lf 112713432342661) (lf 130307900350637) (lf 3375473))) (node (node (node (lf 900799099506311300) (lf 15301640216) (lf 900799099506311300) (lf 900799099506311300)) (lf 16040452267) (lf 12470404365078690807826) (lf 7986667575)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 8265145767599913156766) (lf 141304224555201)) (node (node (lf 1318945) (lf 16107823216) (lf 1318945) (lf 1318945)) (lf 69823216672799) (lf 7047274569) (lf 3440955)) (node (lf 15503515811) (lf 4899528773) (lf 9298240007367613317292) (lf 3187075))) (node (node (node (lf 1695889) (lf 123155772080156) (lf 1695889) (lf 1695889)) (lf 12953460911) (lf 1108003719927611542) (lf 114248139091603012690067514)) (node (node (lf 10330320810210796666888) (lf 13087801408) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11585104751532957909018) (lf 6913024035) (lf 3547567)) (node (node (lf 123708011454609) (lf 126459138850916) (lf 123708011454609) (lf 123708011454609)) (lf 7084410014100092207262) (lf 7449960491) (lf 3244363)) (node (lf 127555161325704) (lf 745539) (lf 140203773452463) (lf 1105944)))) (node (node (node (node (lf 2483101701) (lf 1695879) (lf 2483101701) (lf 2483101701)) (lf 26941055082509) (lf 15906480325) (lf 9445818464106941382832)) (node (node (lf 1204243) (lf 138550008840236) (lf 1204243) (lf 1204243)) (lf 3691405347) (lf 14698569883) (lf 141304224653501)) (node (node (lf 10805813403) (lf 15301640259) (lf 10805813403) (lf 10805813403)) (lf 139100906021037) (lf 13134568226422339960868) (lf 3522847)) (node (lf 55528357404677) (lf 680003) (lf 68727060930637) (lf 3359079))) (node (node (node (lf 319495) (lf 11543085080) (lf 319495) (lf 319495)) (lf 4228259887) (lf 62128917192777) (lf 1859795)) (node (node (lf 29139004497941) (lf 139650057355316) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 69825498701911) (lf 9445881521099733975230)) (node (node (lf 6375858207) (lf 131954818023496) (lf 6375858207) (lf 6375858207)) (lf 35738356244527) (lf 131407143297191) (lf 3375413)) (node (lf 99517413499013) (lf 15369609413) (lf 132507057823917) (lf 3482023))) (node (node (node (lf 95117487743109) (lf 17046683672) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 14698602707) (lf 16577781975)) (node (node (lf 84023517546408279781031942) (lf 13087752250) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437512780695877238806) (lf 6510338129) (lf 1157564758318907584)) (node (node (lf 53330676293663) (lf 17047347326) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117051) (lf 13282160193960349040712) (lf 3408193)) (node (lf 127005875298467) (lf 110514274869385) (lf 69826572574823) (lf 3391869))) (node (node (node (lf 927837191354318982) (lf 138548935098396) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686289) (lf 712777) (lf 16980598971)) (node (node (lf 50031738724379) (lf 117660629778496) (lf 50031738724379) (lf 50031738724379)) (lf 105015911211163) (lf 15772475619) (lf 3162383)) (node (node (lf 2885984291) (lf 131956831289446) (lf 2885984291) (lf 2885984291)) (lf 175926223028272) (lf 15906726059) (lf 3195219)) (node (lf 58827831877675) (lf 1695949) (lf 1974385) (lf 11543830572))))) (node (node (node (node (node (lf 1106053) (lf 12482723847) (lf 1106053) (lf 1106053)) (lf 102815948431523) (lf 1925327) (lf 13577312605488510992432)) (node (node (lf 5436088337) (lf 105564659515436) (lf 5436088337) (lf 5436088337)) (lf 12953460881) (lf 598041) (lf 16846119099)) (node (node (lf 120409073885339) (lf 138551351017536) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150619963546) (lf 59930430972003) (lf 3326223)) (node (node (lf 11476983971) (lf 139654889193596) (lf 11476983971) (lf 11476983971)) (lf 106115691421857) (lf 16846250155) (lf 3293535))) (node (node (node (lf 10000343173) (lf 15301640199) (lf 10000343173) (lf 10000343173)) (lf 103915728511147) (lf 663631) (lf 1007715)) (node (node (lf 1812127763) (lf 12080144436) (lf 1812127763) (lf 1812127763)) (lf 12148170915) (lf 1794205) (lf 14093884496544902529118)) (node (node (lf 6936696433977169445004) (lf 16107724912) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472877) (lf 1062975421309026468) (lf 3211559)) (node (lf 12148056227) (lf 1859779) (lf 68726792233005) (lf 3244397))) (node (node (node (lf 1630343) (lf 548888) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 123709085524113) (lf 1040503)) (node (node (lf 10537312403) (lf 12214460470) (lf 10537312403) (lf 10537312403)) (lf 103915996881045) (lf 140202833862875) (lf 141304359002337)) (node (node (lf 14966595743) (lf 15033172047) (lf 14966595743) (lf 14966595743)) (lf 69823350956087) (lf 9076870068535266164902) (lf 3359031)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 139104127590573) (lf 3375481))) (node (node (node (lf 918828892453707908) (lf 105563585773596) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695672337) (lf 14094467220) (lf 8523849851)) (node (node (lf 819742003734659206) (lf 123157785346106) (lf 819742003734659206) (lf 819742003734659206)) (lf 1107989974220161190) (lf 15101321377) (lf 3252619)) (node (node (lf 53330676293657) (lf 138552827412566) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117023) (lf 16175145191) (lf 3178821)) (node (lf 11879637129) (lf 1044949476249747592) (lf 110621361578709332567638062) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 548871) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 1053962173398220994) (lf 132507192107185)) (node (node (lf 10805715081) (lf 11543371820) (lf 10805715081) (lf 10805715081)) (lf 8855301943827497320592) (lf 1827035) (lf 208915598884972)) (node (node (lf 1286173) (lf 1695811) (lf 1286173) (lf 1286173)) (lf 106115557187757) (lf 55531981545509) (lf 3408153)) (node (lf 8338730055520019054755) (lf 1153027620231151792) (lf 68727060930667) (lf 3514795))) (node (node (node (lf 13221601413) (lf 16107044871) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488486564) (lf 1712335) (lf 2056439)) (node (node (lf 14161191059) (lf 13893009460) (lf 14161191059) (lf 14161191059)) (lf 12282388627) (lf 16980385997) (lf 14093884494345342271550)) (node (node (lf 4228128799) (lf 17047249022) (lf 4228128799) (lf 4228128799)) (lf 139100905971869) (lf 108203214782563847118798918) (lf 3309867)) (node (lf 125906229436579) (lf 11953832472922519257092) (lf 139104396091627) (lf 3285391))) (node (node (node (lf 9731907717) (lf 1695768) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 8855446076609906966672) (lf 8523800679)) (node (node (lf 12147990677) (lf 125356540198966) (lf 12147990677) (lf 12147990677)) (lf 846776247694688404) (lf 140202699612375) (lf 141304358772929)) (node (node (lf 12819095703) (lf 15435874383) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 7047274597) (lf 3522871)) (node (lf 10846928735012479320070) (lf 8486430125394151096454) (lf 8855504637150434525356) (lf 3473785))) (node (node (node (lf 9961593105864873607174) (lf 10469629980) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702701) (lf 1108007568553951430) (lf 8523833451)) (node (node (lf 1677910037) (lf 138550948364346) (lf 1677910037) (lf 1677910037)) (lf 9076653868811560468630) (lf 1859683) (lf 3416479)) (node (node (lf 123708011454623) (lf 131956428636256) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866527) (lf 15638241481) (lf 3342663)) (node (lf 1044931881714614408) (lf 876621) (lf 140203907735727) (lf 3441023)))) (node (node (node (node (lf 1597603) (lf 647175) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 1712333) (lf 9445818464107210014896)) (node (node (lf 14027071633) (lf 125355869110316) (lf 14027071633) (lf 14027071633)) (lf 3557187619) (lf 14967070931) (lf 16980599021)) (node (node (lf 1279039888305635340) (lf 14362894422) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 103916399665309) (lf 13134568226422340206628) (lf 3326235)) (node (lf 55528894275619) (lf 1153027620096835744) (lf 68727060930661) (lf 3424613))) (node (node (node (lf 1105927) (lf 17046683655) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 1712209) (lf 2056419)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 1135030266031079580) (lf 140203773386943)) (node (node (lf 6375596059) (lf 123158724870216) (lf 6375596059) (lf 6375596059)) (lf 9298023808193998979228) (lf 108203214782563297027211302) (lf 3178801)) (node (lf 12148056197) (lf 15369576645) (lf 139104127639725) (lf 3408241))) (node (node (node (lf 1155085) (lf 15435874328) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 1761491) (lf 17114783975)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579116744491030) (lf 9371954918371161129118) (lf 141303419248833)) (node (node (lf 35736342749213) (lf 16912449615) (lf 35736342749213) (lf 35736342749213)) (lf 106115691405495) (lf 7584161893) (lf 3522875)) (node (lf 12282355879) (lf 5436416069) (lf 1957999) (lf 3195259))) (node (node (node (lf 1302663) (lf 125354795368476) (lf 1302663) (lf 1302663)) (lf 16174686383) (lf 1108007568553853078) (lf 17114833147)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 15504023779) (lf 3383707)) (node (node (lf 1008894837821505680) (lf 131956697071716) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 9371810785588751483038) (lf 16040960235) (lf 3293515)) (node (lf 1400875) (lf 876611) (lf 8855513644349823500462) (lf 10469212167)))) (node (node (node (node (lf 2483200005) (lf 14362001415) (lf 2483200005) (lf 2483200005)) (lf 59926672416805) (lf 13758931085) (lf 9445818463007429755056)) (node (node (lf 1543675923) (lf 139649520484396) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 16846119067) (lf 17249050813)) (node (node (lf 10537361557) (lf 15302418532) (lf 10537361557) (lf 10537361557)) (lf 106115557138605) (lf 130307497435301) (lf 3178785)) (node (lf 55528894275589) (lf 811075) (lf 68727060930605) (lf 3408231))) (node (node (node (lf 581639) (lf 12080021528) (lf 581639) (lf 581639)) (lf 7449485359) (lf 62128917192721) (lf 1859763)) (node (node (lf 29138736029701) (lf 102266795671606) (lf 29138736029701) (lf 29138736029701)) (lf 1387137825643986964) (lf 69825498701855) (lf 9445881521099197104318)) (node (node (lf 86441664369572614550798358) (lf 138551887888456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356244511) (lf 9076870068535266394310) (lf 3391797)) (node (lf 125906229502117) (lf 15369543813) (lf 139104396091597) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 94568469331996) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 14430134419) (lf 16577781943)) (node (node (lf 100615985488019) (lf 109963645616186) (lf 100615985488019) (lf 100615985488019)) (lf 11437512784544503480342) (lf 6510338081) (lf 1157563658807279808)) (node (node (lf 35736342732825) (lf 123159664394326) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372719) (lf 132506789404901) (lf 3440961)) (node (lf 8486322024707295297670) (lf 128106595147913) (lf 62129856897071) (lf 3416479))) (node (node (node (lf 1187857) (lf 139648446742556) (lf 1187857) (lf 1187857)) (lf 16174686381) (lf 5839069209) (lf 17114816747)) (node (node (lf 10404369013426501148690) (lf 123158187999296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 102816351084699) (lf 15504007331) (lf 3211535)) (node (node (lf 3422855203) (lf 138553901154406) (lf 3422855203) (lf 3422855203)) (lf 175926223028256) (lf 16040943843) (lf 3342675)) (node (lf 58827831894059) (lf 1679555) (lf 62129856946225) (lf 12080021511))))) (node (node (node (node (node (lf 1204357) (lf 12483354682) (lf 1204357) (lf 1204357)) (lf 129204227498147) (lf 1794243) (lf 13577312605488242360368)) (node (node (lf 5436219409) (lf 11543273516) (lf 5436219409) (lf 5436219409)) (lf 16174817457) (lf 1794139) (lf 9372081034554964132026)) (node (node (lf 120409073868947) (lf 139650862661696) (lf 120409073868947) (lf 120409073868947)) (lf 9224218816401005428890) (lf 57731139264549) (lf 3178773)) (node (lf 15235080355) (lf 141300197744829) (lf 9224444023324234498218) (lf 3318163))) (node (node (node (lf 11074084997) (lf 15301927012) (lf 11074084997) (lf 11074084997)) (lf 130304812916909) (lf 647239) (lf 1007667)) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 1843405) (lf 14093884496544902529086)) (node (node (lf 1302559) (lf 16912449603) (lf 1302559) (lf 1302559)) (lf 139101174472861) (lf 1062977070777794724) (lf 3227943)) (node (lf 15369281699) (lf 1613893) (lf 110016382146554406048989228) (lf 3309933))) (node (node (node (lf 1122313) (lf 1597464) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 132505178546321) (lf 974951)) (node (node (lf 12147925139) (lf 13893025846) (lf 12147925139) (lf 12147925139)) (lf 103366241173668) (lf 140202833862871) (lf 141304359002305)) (node (node (lf 10671579287) (lf 15034081376) (lf 10671579287) (lf 10671579287)) (lf 69823350956079) (lf 9076870067985174806694) (lf 3408183)) (node (lf 30239724199971) (lf 98531217821735768159698950) (lf 130307497500845) (lf 3408249))) (node (node (node (lf 647185) (lf 10469531676) (lf 647185) (lf 647185)) (lf 62126769446929) (lf 1761367) (lf 8389615723)) (node (node (lf 963857191810515078) (lf 125356808634426) (lf 963857191810515078) (lf 963857191810515078)) (lf 1107989974220161174) (lf 17248821457) (lf 3293443)) (node (node (lf 53330676293649) (lf 139652339056726) (lf 53330676293649) (lf 53330676293649)) (lf 105015911309487) (lf 15638257865) (lf 3227973)) (node (lf 11879620745) (lf 1044949476249731208) (lf 132507192090855) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 1597447) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 7315497029) (lf 141303419347177)) (node (node (lf 11879456905) (lf 13892943916) (lf 11879456905) (lf 11879456905)) (lf 1466419) (lf 1794259) (lf 25502392442)) (node (node (lf 18143888236565) (lf 1597519) (lf 18143888236565) (lf 18143888236565)) (lf 106115557187741) (lf 59930430971941) (lf 3424537)) (node (lf 1351717) (lf 1153027620231151776) (lf 62129722712109) (lf 3539297))) (node (node (node (lf 11074183301) (lf 16107233392) (lf 11074183301) (lf 11074183301)) (lf 8707655931444491223180) (lf 1695943) (lf 2023651)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 2072781) (lf 141304358985919)) (node (node (lf 6375612447) (lf 13422420040) (lf 6375612447) (lf 6375612447)) (lf 7084401006900703232156) (lf 108203214782563847118798886) (lf 3391789)) (node (lf 12148121765) (lf 13758963909) (lf 132507057873069) (lf 3309935))) (node (node (node (lf 13490004101) (lf 14362001432) (lf 13490004101) (lf 13490004101)) (lf 11745452199) (lf 6107619411) (lf 8523800631)) (node (node (lf 12147925125) (lf 126456051843126) (lf 12147925125) (lf 12147925125)) (lf 103366241058964) (lf 140202699612319) (lf 141304224686305)) (node (node (lf 14966579351) (lf 15436734566) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 57731273498697) (lf 3359035)) (node (lf 10847144907794593103878) (lf 8486466157489704943750) (lf 9298240007368015970476) (lf 3506553))) (node (node (node (lf 1302673) (lf 13892812828) (lf 1302673) (lf 1302673)) (lf 106114751783085) (lf 999917328870719638) (lf 8523833435)) (node (node (lf 2214797335) (lf 139650460008506) (lf 2214797335) (lf 2214797335)) (lf 1531963) (lf 6913040483) (lf 3449251)) (node (node (lf 106113677893777) (lf 138553498501216) (lf 106113677893777) (lf 106113677893777)) (lf 140200551833775) (lf 16175145161) (lf 3490121)) (node (lf 127554490237064) (lf 745551) (lf 140203773485287) (lf 3539327)))) (node (node (node (node (lf 873787397950718084) (lf 1695751) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941055131685) (lf 15906513101) (lf 8892402629997261095088)) (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (lf 3557187603) (lf 16846151899) (lf 139105067180221)) (node (node (lf 1279039888305586188) (lf 15033172035) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 139100906021045) (lf 13134550210374361710628) (lf 3391773)) (node (lf 29140078338053) (lf 565315) (lf 62129722662989) (lf 3457381))) (node (node (node (lf 73735) (lf 17046757502) (lf 73735) (lf 73735)) (lf 3288719403) (lf 62128917192781) (lf 2056403)) (node (node (lf 29138736029715) (lf 131953475846196) (lf 29138736029715) (lf 29138736029715)) (lf 169328347856932) (lf 1826911) (lf 9445881521099734106334)) (node (node (lf 4228112407) (lf 125357748158536) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 131407277777095) (lf 3244337)) (node (lf 15369412773) (lf 13490495621) (lf 139104396091621) (lf 3441009))) (node (node (node (lf 24740957921293) (lf 16107044888) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 1794259) (lf 17114783959)) (node (node (lf 30238650343447) (lf 105565599039546) (lf 30238650343447) (lf 30238650343447)) (lf 11437512784544503578662) (lf 9371950412022486253726) (lf 1157564759124345056)) (node (node (lf 35736342749209) (lf 16913129596) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405487) (lf 7047258185) (lf 3350935)) (node (lf 15503581351) (lf 99135754491495030974873608) (lf 62129856929895) (lf 3219847))) (node (node (node (lf 1695903) (lf 126454307012636) (lf 1695903) (lf 1695903)) (lf 132504104607919) (lf 9076798001593970114710) (lf 16980599019)) (node (node (lf 32437673631771) (lf 12885549120) (lf 32437673631771) (lf 32437673631771)) (lf 138001528627387) (lf 15772459235) (lf 3178761)) (node (node (lf 1335331) (lf 138553766936676) (lf 1335331) (lf 1335331)) (lf 1581121) (lf 15906726115) (lf 3342667)) (node (lf 32438747504683) (lf 876635) (lf 9372026984762365821102) (lf 10470088732)))) (node (node (node (node (lf 4630683653) (lf 14362402902) (lf 4630683653) (lf 4630683653)) (lf 11068532859376786292772) (lf 1941709) (lf 1007735)) (node (node (lf 1812111379) (lf 100067638165556) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 1843419) (lf 16980484285)) (node (node (lf 10537361549) (lf 15435874371) (lf 10537361549) (lf 10537361549)) (lf 106115557138589) (lf 1062977070778040516) (lf 3178789)) (node (lf 10773132750418740527108) (lf 1614019) (lf 62129722466349) (lf 3424615))) (node (node (node (lf 1122439) (lf 12214255640) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 132505178579145) (lf 1728691)) (node (node (lf 29139004465157) (lf 105565330604086) (lf 29139004465157) (lf 29139004465157)) (lf 169328347742228) (lf 105784551419033653416149022) (lf 9445881518900173848766)) (node (node (lf 10805829787) (lf 139651399532616) (lf 10805829787) (lf 10805829787)) (lf 69823350956091) (lf 9076870068535266394278) (lf 3424565)) (node (lf 125905692565637) (lf 8412634141899923931268) (lf 139104396091565) (lf 3391859))) (node (node (node (lf 95118293049477) (lf 98966515908636) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446959) (lf 1728709) (lf 16577650871)) (node (node (lf 118208171532435) (lf 12482895930) (lf 118208171532435) (lf 118208171532435)) (lf 105015642841239) (lf 1585320401457250336) (lf 3162371)) (node (node (lf 35736342732817) (lf 125358687682646) (lf 35736342732817) (lf 35736342732817)) (lf 106115691372703) (lf 128108608659657) (lf 3473729)) (node (lf 11879637157) (lf 1044949476249747652) (lf 69826572574767) (lf 3441021))) (node (node (node (lf 3288473613) (lf 98967589650476) (lf 3288473613) (lf 3288473613)) (lf 106114751766673) (lf 712729) (lf 17114816731)) (node (node (lf 87421711769747) (lf 125357211287616) (lf 87421711769747) (lf 87421711769747)) (lf 7010609527555859234970) (lf 15772442787) (lf 3244303)) (node (node (lf 2886000675) (lf 139653412798566) (lf 2886000675) (lf 2886000675)) (lf 1441187619047604256) (lf 16846282987) (lf 3211615)) (node (lf 10994736874783114616866) (lf 1794253) (lf 62129856913457) (lf 12080701492))))) (node (node (node (node (node (lf 1335429) (lf 12885426183) (lf 1335429) (lf 1335429)) (lf 129205167038635) (lf 1925315) (lf 13577312604388730732592)) (node (node (lf 10805715085) (lf 13087637548) (lf 10805715085) (lf 10805715085)) (lf 16174686353) (lf 6376087635) (lf 2072701)) (node (node (lf 981871590655615122) (lf 13423370312) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227823600260169882) (lf 59930162520133) (lf 3211543)) (node (lf 12013887651) (lf 141300197744801) (lf 1941613) (lf 3342687))) (node (node (node (lf 10000375941) (lf 15435874311) (lf 10000375941) (lf 10000375941)) (lf 130303739076749) (lf 778319) (lf 811059)) (node (node (lf 10403094675) (lf 109963242962996) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 2072801) (lf 14093884496544902398014)) (node (node (lf 2214846491) (lf 16913031292) (lf 2214846491) (lf 2214846491)) (lf 103915996946589) (lf 1892455) (lf 3309863)) (node (lf 99517413499043) (lf 55530505183301) (lf 110016824868412175078228012) (lf 3211631))) (node (node (node (lf 9739988966106397196292) (lf 13422362648) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879702695) (lf 132506252353681) (lf 974935)) (node (node (lf 99516339626117) (lf 117659958689846) (lf 99516339626117) (lf 99516339626117)) (lf 103366241173652) (lf 123710025162911) (lf 141304358904033)) (node (node (lf 12819095707) (lf 15301640271) (lf 12819095707) (lf 12819095707)) (lf 69823350956063) (lf 1908841) (lf 3424567)) (node (lf 56628540137507) (lf 127008023060679) (lf 139104127393965) (lf 3424633))) (node (node (node (lf 647199) (lf 13087506460) (lf 647199) (lf 647199)) (lf 11215908654132681342992) (lf 6376054807) (lf 8389615707)) (node (node (lf 963870386419851398) (lf 126456320278586) (lf 963870386419851398) (lf 963870386419851398)) (lf 1107986125593821334) (lf 15101206689) (lf 3326211)) (node (node (lf 87046200935750735069642768) (lf 125359358771296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866551) (lf 132506789388489) (lf 3211591)) (node (lf 96768164659336) (lf 647245) (lf 140203907735787) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 1597575) (lf 1335443) (lf 1335443)) (lf 1053944579064430763) (lf 12249124497688531337228) (lf 141303419347121)) (node (node (lf 14026940553) (lf 117659287601196) (lf 14026940553) (lf 14026940553)) (lf 3691421747) (lf 2056411) (lf 208915598884972)) (node (node (lf 10477894764999764770828) (lf 1695939) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139101174472891) (lf 59930162274341) (lf 3490073)) (node (lf 29140078338083) (lf 9445602264933595480224) (lf 68726792478821) (lf 3375461))) (node (node (node (lf 13221666949) (lf 16912449543) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488486540) (lf 1827023) (lf 2023635)) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 1679517) (lf 140204578824415)) (node (node (lf 2080595991) (lf 13893173320) (lf 2080595991) (lf 2080595991)) (lf 9298023808194401632412) (lf 108203214755541699262988326) (lf 3457325)) (node (lf 11611185285) (lf 125907840344261) (lf 139104127639781) (lf 3342703))) (node (node (node (lf 13490069641) (lf 15033171992) (lf 13490069641) (lf 13490069641)) (lf 12819226795) (lf 5839151123) (lf 7986798647)) (node (node (lf 810733704834072708) (lf 131953610063926) (lf 810733704834072708) (lf 810733704834072708)) (lf 1499191) (lf 140202699579551) (lf 141304224686273)) (node (node (lf 14966841503) (lf 16107044943) (lf 14966841503) (lf 14966841503)) (lf 69823216672815) (lf 7584161895) (lf 3391803)) (node (lf 12282290339) (lf 1646665) (lf 9298226494919463764140) (lf 3539321))) (node (node (node (lf 1433745) (lf 117658213859356) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 1108007568553951382) (lf 8523833403)) (node (node (lf 2214797333) (lf 12885450816) (lf 2214797333) (lf 2214797333)) (lf 11585104751532957909034) (lf 6778806307) (lf 3490053)) (node (node (lf 123708011454621) (lf 139653010145376) (lf 123708011454621) (lf 123708011454621)) (lf 140200551833759) (lf 1925227) (lf 3195211)) (node (lf 127555161342088) (lf 876623) (lf 140203773485231) (lf 196615)))) (node (node (node (node (lf 1089541) (lf 1105999) (lf 1089541) (lf 1089541)) (lf 59926672416811) (lf 1679557) (lf 9445818464107209818288)) (node (node (lf 7674638256168252833928) (lf 131952938975276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 14967070875) (lf 17249050861)) (node (node (lf 88521223397517) (lf 15033983072) (lf 88521223397517) (lf 88521223397517)) (lf 103916399599773) (lf 13134568224772871192612) (lf 3522845)) (node (lf 55528894341157) (lf 581699) (lf 62129722662957) (lf 3539301))) (node (node (node (lf 188423) (lf 10469212184) (lf 188423) (lf 188423)) (lf 3288719399) (lf 62127843418129) (lf 2056371)) (node (node (lf 29139004465171) (lf 138550545711156) (lf 29139004465171) (lf 29139004465171)) (lf 169328347856916) (lf 69825498701915) (lf 9445881521099734106302)) (node (node (lf 6375596055) (lf 126457259802696) (lf 6375596055) (lf 6375596055)) (lf 35738356244535) (lf 131407143526599) (lf 3326257)) (node (lf 15369281669) (lf 125907571875973) (lf 132507057823949) (lf 3457393))) (node (node (node (lf 24740957888517) (lf 16912449560) (lf 24740957888517) (lf 24740957888517)) (lf 16040583343) (lf 1728659) (lf 17114783927)) (node (node (lf 47832447000599) (lf 12482797626) (lf 47832447000599) (lf 47832447000599)) (lf 11437512784544503578646) (lf 1843297) (lf 1157564759124213952)) (node (node (lf 53328528793625) (lf 17046683727) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 7584161865) (lf 3375425)) (node (lf 15503646887) (lf 114912455614661) (lf 69826572574827) (lf 3375485))) (node (node (node (lf 1695919) (lf 131951865233436) (lf 1695919) (lf 1695919)) (lf 12953460909) (lf 794711) (lf 16980599003)) (node (node (lf 32437539397651) (lf 13893107776) (lf 32437539397651) (lf 32437539397651)) (lf 103916399648923) (lf 15369789603) (lf 3211529)) (node (node (lf 2617548835) (lf 139653278580836) (lf 2617548835) (lf 2617548835)) (lf 35738356162593) (lf 16846266603) (lf 3490125)) (node (lf 32438613270563) (lf 12175328519692063703106) (lf 9372022478413690945710) (lf 11543085063)))) (node (node (node (node (lf 4630814725) (lf 15033171975) (lf 4630814725) (lf 4630814725)) (lf 11068532859376786243596) (lf 1679501) (lf 974947)) (node (node (lf 3422724115) (lf 102266661453876) (lf 3422724115) (lf 3422724115)) (lf 12282405043) (lf 16980386011) (lf 1153060609606910140)) (node (node (lf 12684861595) (lf 15436636262) (lf 12684861595) (lf 12684861595)) (lf 139101174472885) (lf 1062977070778040484) (lf 3227941)) (node (lf 10773348923200854310916) (lf 1630403) (lf 68726792429645) (lf 3457383))) (node (node (node (lf 1237127) (lf 12482723864) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 132505178579089) (lf 1126035161941164210)) (node (node (lf 10182728842672787832836) (lf 13087719478) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103915996995749) (lf 105785658223678075989245982) (lf 9408965512754617893054)) (node (node (lf 10805829783) (lf 14362001487) (lf 10805829783) (lf 10805829783)) (lf 35738356211759) (lf 8781695141208057757862) (lf 3473717)) (node (lf 125906229436549) (lf 1630279) (lf 132507057627309) (lf 3424627))) (node (node (node (lf 112711552966797) (lf 100066027552796) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605713) (lf 14161584277) (lf 25233899624)) (node (node (lf 118209782145171) (lf 13893058618) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 15101321425) (lf 3195139)) (node (node (lf 53330676293661) (lf 126458199326806) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117047) (lf 15638257893) (lf 3522881)) (node (lf 11208532105) (lf 936859236700815496) (lf 69826438291503) (lf 3473789))) (node (node (node (lf 3288473609) (lf 100067101294636) (lf 3288473609) (lf 3288473609)) (lf 132504104607917) (lf 794697) (lf 17114816699)) (node (node (lf 102815008792731) (lf 126456722931776) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029098) (lf 8634112179769926238370) (lf 3260687)) (node (node (lf 11476967587) (lf 138554572243056) (lf 11476967587) (lf 11476967587)) (lf 175926222913568) (lf 16040943787) (lf 3244383)) (node (lf 102816082665643) (lf 1925325) (lf 62129856716849) (lf 12214255623))))))
set_option maxRecDepth 524288 in
private def p2458822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1a386c6490cbd1bb638686ed0eb62c6a592c1b505892c8e0dd82ca9643156c28f4b1f81be0b9a58ec64911a51dc63b883f69637056c1bd4b1983e60bba58bc16306f52c560d8851e962719144be49b38ce624ac4ac867513652c460e782e2961f0ee42914b0d838614ba585c05f04650846126818304211c3e3c5870e96130edc2904b078632081c1184ae189e6157c5704b0584c2166c5804a9b8cd20d243268a9b0d152c0e2af81e8960319a419b868b13a60de257fc03700720b6257ec6a715321a3257dc5130c461a2a508c28f14212be64ce82b495ef0a9c1a98300946b029c24881068e0b0c2451a40bf800202fc36e87d10e092bd627983b30aba1482579c8690aae21da578c1b7077614824ebc9d715a721a4241883693af2b4c56689d6841719cc27985ed0b5e14f435b85850a3e07440ea83590362082a575c5ab0bca18424ebc8710a8e21b443389d715d221bc1e3865915d621dc22083dd15da0eb42058aef8bca13e429d4aed898211642354aeb8cb20f1c2a3855310e627d41d984df07b92ba623e883695cf0d0c1bc49ef93de1d32572c9db1585275e4eb887495c70ecc1ee49d790e2153c43b854b10e6151c436886713ad2b860d2851e95bf271c3eb427384e601e24ebc3b313ae2b762d48adb89ea147256cc5e903ae14f2569cad3159a21c253dc67314f52b4e569865e95af15b430d4275851209d403c4ad5888a01e2569cad110f61904322864710ea21bc2628837090621a41e389f495a3190c32f4acf8122092c03c4acd890220da565c29105692b262768512958f1f5436f4ac58602125c35f4ac38cc61a2a560c9db0d152afe3e487dc8d570f1c53b86390a8105260a4849709a51aa6355861d0d512af633782ee9577188431286a6957326ec15a4ab78bd609cc30c4ab58c9a0d2416b4ab38c4a1a32558c3b30a392abe05382c6955b17643004aab878e11d2554c4f70a3d1dbe3b783f6954f01fc1bf4aa58cae0b92551c36906d601e2550c4c50caa1ae2549c2030609296e1aa8a5a828304f4180830502822a4a54fc26b00f12a761b382e495371a9c54cc7e50fad288e1b0836300f11e665118798952f080c1154a9584f606c40f84a93849e01e2548c4f30a392a3e19481a705952a362e1851e8e2b1f6c38a4a8b94720af2544c5870c292a1e2da851e950b09ec2de861a950706b413d81f09503195c1b782e494ff0ca41624a7d8ca629ee2f486b68e770af4375c6eb0e7529e633f830694ef0f1c32c8470941f26fc1bf46eb8dd6283a52fc6630b421a2a396c72d0f8929165228a5e94eb153c539c75f06fd29c6334868c94df18b428f4a6d85ca29ae315830094d30c6c1624a678f721f7a532c3b30a41298e0e782a905cd2986324828f13d60ae252fc4ed0a96145252ec35f0cae1ada526ca4d0029296e1ab807894af074c52b835b05d318c41744a598492050403c4a5786b60b824cfc42b085a0f8a38bc6f10e2d1cbe3dc872e8f23267c3c84a5584e201e2529c7b314a31f6c3c84a4f83460b12526c39d073e0f82525c359060129261d98522948f1104369861a948b1e4437587c51465278632a846e8ebf1d7c4f0865e9487154c32f4a41878e1502396c7db0e5928fe0628a2c947b28f413b827b120128f64418285112d27a64f48790947709dc0d681e69473266c3ac4a37835a224a51ac2a1058928ce2a5865e946311041f14a15942a229a517c54f0cbd28b622b80b091b30ecc2b583e08f271f243c9480591b2201400a4a2b850a184a514c5290d49289e1428618944b05240834a238fce1ec2510c3490d4d287e03583f70df61f543b74a1d881212ca50dc2e305ce052c0724a19874a118a50bc9c905ad28560da89349427274c1bf4a118686272e4e583788f131e2c3c44a0f8eb20dfa506c45308e1282e3ec87b294131f943d84a07854a0314163479d8f921e723a5c6f10e951f963f387e4940b1e743e487ea940719e431f47c78f921f1a500c4f30abe14f24ffc145015a038a4fec4b50d4527ee229846e8e8f1fac3e4874693f316e414082330112186a4fbc2b70e831bc43a049f588a611aa4f9c73b0fb61c2a4f8c5870d1527be3f387d68f771eec31449ed852e0cdc16b493181960b2a381c84708fa24c2374c06b0dd21c0a4f5c73b13d31bac3e2865e93cf065c15a49e582d605c403c4743850a07a2379c7430de6278e3e1865e93c31bc43e749df85de1a2c10b837893bb16e40dd851e93b726a43ee49d985220ada4ebc49d094a102a4eac37b13a71d643ecc7db0fb127460da82c8939f06340f449cd8fce1e624e5c2d513931d5c4e3c7e70e8527162b4828703e2023c30d49c3830213fa4e0c37b137f1f1c3e4875a8dc7000403586df0faa1bea370c0010dc61b824dec51313771cfc4dcc7b90f2926de14782b6936b1bc43af49b3894212b420549b181a20b5a4d7c06d00de0dc24d6c00107ee1b843e0877093570c7c34f49a98dda1cf24d3c6690d15269622382870c311b9e00086e90dcd268e345865f13431f644cfc7db0f8926763e2899b8fb61cea4ccc06b04d2265e37c87d10e6526560d682c493270c840b7838e880f101c00a45db8392176c296498f931e264623b847f1261263e4ad84791265263623b84811099262e466854f119d26264c389710a9e25ca4c3c5530a9625e24c2c26106f1) (ReplayFast.packedGroup 6 0x29e63df847d0f3d29ae4648a4b890220f2495cb4310b1249e3e484810f7d248e4c6895b08fa213a48fc28f0fea0adc4cd8744923711dc4a049179182120c41e47038e0611e4241884c9227241c487c84f121b120c4994907890223c623f8846917f11b423786590795229627a863e910f0a9c1b38a7890cf0abc1568404908b0a4c14a86e08fab1a0c3ea830090430a9c1b388178cfe0bfa407c67f149520363188a6a9013296c03c80ff05f91ff615683048ff318d423147f5851e0b5a3edc28f05a914fe29f862d0a851f5608284048fa707fc101877700f11f4601580608e3b2d44370871d0ee2167c0cf420b8abe082a0a0c0730281005641680148f9320843e847c190621f223dfc7f10f811ef640087be8f7320243de47b78ffa1ee23cfc81d0f6d1e2e414879e8f0b1fd43c54783904a1e123bdc8350f051de63fc877a8ee720443bc440b9032102a3aac8170ee500ce0198754873f010c1cf43cd885a0f321e4c42d07910f2e21683ca8eef20643bb43c5884a0f121e1c42507850f161cb83c487870e5c1e1440b901e102a009c01308150026004840a802300442054015924600523e8c91700291f2649380148f83211400a47bf917e00523dec8f100291ee645280148f6f244c00a479f923e00523c5c86700291e1648d80148f0724ac00a477b910e00523bcc90700291dde48780148ee7243400a4755901a0052202c40500290e7e1cf801487430e8400a43fb87f600521cec39d00290e8e1d180148e6f1d5439b47298eaa1ca2389c7550e250fde3c283f680d71e1403540018f0a00023b7c7850f051c963e087248e3f1f0438f47698f821da2338c7d50ce11be63ea86f88ec31f543b746df8faa1b7a377c7d10ddd04ee3b0813a8e631d8439846298f9218a237ec7db0df91d3e3ed874e881f1e2c20740218f1600823b6c78b0ed91c663dc87b68e031ee43cf46718fa619c2314c7bf0c511bf63de862888a31dec22846f98ef21142207c777081d0fde3b983f682771c6409d406b8e0201aa377c6f900d51b9637e806a80431bbc01040018dca00025bacb6d16e92cb601b8b2c8417194c1054a118c9a28425c5c6d317152b163418ac4828301d40a046ab8cb21aaa536c2a714d92f363228a2e96af191451945db8c9e176a583c56d16ad2b262d98b06956b152c5644a8f85462a3a54ac2971569178e2b48a94839700e40e541cd80720732228c39908a1178621485e2897f10a42f044bd884e12fa1d5c427097901261ca83aa806b00d40244047806a011a1e2c03b07890f0e01d83c281b300dc06c4b6388622d8a52cc36714b12b3e2188ace80a300f4028444988561122225c42b0895039601f80e481c700fc07140e7807e039a2f9c4310be5076e02081da89a710bc26943bd873a0ef22fac4310be9270e1d189c289ff0e8c27f44d5885e1352268c42f09a10f361cf83cc87930e7c1e445f7886217da1e5c39f07952d7e1288b5e969300f45a44a35823628d20a4c42f029127fe01f89fe979717645e4c4ed0a592f1e32c83c70a751bfe37f806a958f0004563870694b3195c33f86be8dbf1b7c0004205840a08aa3f3ca7101e61f8c17887538ec21d4a3a6c7e70e9902460488a58953f09e454f4bc58c6614f25e1c6270a252f0606f82e48dbb00040cf86dd0fa21c723ddc7e70f752efe140826f00f12ef610182fe97771a0417f4bb984f201e25dbc7e50f852ed625a846a9767197407082e4976318dc35c4baf891e122c35c4bad883a107c1174bab8d1a2ea64ed82bc974f18dc1714ba5854e2e8e340820705fd2e862f386b6973f198c56889a10d112e762dc852497371b242f486128e3701ac37c87d10e352e662dc81b10a492e5e2f686b688e710bc21584e888db11b431784728f57198c34646ff8f561bfa181c58704650bf6181863705f92c763218b1c972b123c24883009727191c32488c68e8f1d1c5a94b9180b6048a5c0c5bf0c2d2dd65ba8b80971f0c2c1ac838e971b15842f486189717138c0b889e5144617ac35d4b898b0e14925c3c18d0ad214925c2c1d305c52e0e331873c9703186430d841d0ae6102a5bfc54f0aae24da246c48d091611aa589c64316252df620b841307b92dee2b2853a93fb174c4fe435b86ba0d6c03c4b79861a217a5bbc6350d692dd61ce839f07b92dce1418a5496e3195c35d86b9086218dc2be82e303ae17ca35ec36d06de01e235dc6bd0c561aea5b7c441098a13a25b6c431085618625b5c5a10b3625ca5b4c4f30a752afe2798b4c8e7b1cf455f868c96cf03445b2c4b508dd2d8e27984f50bed2d8632e863e96bf15fc1064b5d836e147a5adc1a1040608a25acc20303152d5e1438b55809e07ba5a9c6630d4d2d463e886dd00011d963e08764969f08dc3014b4d8ca617a429d4b4b851e02e44f94b498116008c02847758eea0fda5a3c65d168b11f44b24b43890225ba4f9c2b713e603c25a0c2a106220b2a59fc5870d212cf614782d8967702e415b4b398d022bda59bc4630c7a0b2a59ac2c90c7a118a599c62b05c52cc63ca8512965f0a3c15a4b2d81aa034c3714a678d16282c303465181ae194416b4a1b839e286a136c27d04da01e24cbc267132e01aa3caca670f292cae2c9868a8e2324f424188588de31bc438846fb8df601aa594c48110b126ee276852a857726ec15d4b278196)) (q (ReplayFast.packedGroup 6 0x1f344da87410eda0adc15a80b7017202f428586df0ece1bdc1e2804702ba2a9a1e2c3d508f20f12575c563169912ae27688e70aca12ac542ccff11c5140e360865314f512ae28188e9088212aa281c61f0c4e154c68244ab8a0623ac27688e711be1b3454284ab15d62fa2255c503095623aa542c503093e23aa196c4330a0623ac1ba810b056234642a3855311d233fc47186cd150a0cb46354d198c3e189c682c65f0f9e1d0415b8507817220fa281c6231a321a2c28185071a09346630f86270fc61f743a087c7056a141432f4d0589da239c3138d030f9e1f143a08a510fb20ad42848d04950b1b345424d178326066c42286df1a2b02dc15b4d13856a189c28a4d1183261b82687c19704d1341e0b68d069a1b179427c8bc69a17179427c853c961709ec5854d098aa623a2683c16900f12c5636984410c312b5627985b916292b3e5c68cfb15a9050e1af8657071a0e2c0a18ace957f156c55f4d0599ba1a2a681c65f0c8623b432388e10c82114c67f88e3098a11ac1e38d0191b6120c41f4cff890220fa67ec4c50d8e1ad267dc5e90ca61ad40a786b699f3237c252849d17d133de2b6861899eb05dc15a4733867e0d043994bdb8cca164434547338dde1ccc34686910cca199c5ed8a1f0b4609a2679c16306fd33c62c98ac299df22042d088e499db09844744ceb80de0142674c26517b716645ed4ce7898a11ac236863508b6038c0a586b899cb0a8c152880499c70eb45f44c9b8b26326a670c6670d19337e2cc869099bb188c2884cdb857a0ad405d884499b31bec37286df108a02d415b4bb197860ad20a1c13f02862ec266bc18d0579334e2c58cd299ab09745ed8a1f19a7199434545d78bba175c50f4cd18fca2d4a667c023005a07b2666c5490c9617644dd4bcb8a922f2a665c7950d213326561834313a9331e18d8c0a97632ec41724cc588e211ac0a68cc3814a038a660cc050c4614aa610c1ad14fd16262c48c2097ff176460286a90cd62ffa65fc4f90c7d32f633686a2997709643024cb98c36184412585f6995f057c26e4ca78b2e180a3ccc7990a5531ae65785ab194d295665b8c6b06b605a452a838a996f05b465ac283072532ce0cb82bc99630eec0168524995f1a7c33a8ca6995b0a8c50d4ca791be12846534cab882e1492652c2c9166a0a941518ca4995313cc2a048bf81a212d445f4ca7895a2fa2543c569150d32961dd839c8c5318a43ee4ca3868232860ac837a830709340c142b983360ae25dec2ad1779327e15781010601060e0c1820c84e70a1c1394c9d851e0d0c16b4c9b94a6144264cc1ad05420c441624c97853e0b8a64ac3c30ed21dc2649c44107c932464f582b696f718c431d8b7a991f105c3fc444f8c4a1a92226c44d089e26b25c0c2a905560e72140c281087e2e02646c3b3190e1482645c4c513e9322634086c706ce195c5d04c878c72118a642ca130d21320e190839299030c744304a098d46282430045ef8bde1ada63fcac31417282c3014c7d93721f7c3454c7b8d16282c3004c798d16276c15a4c7784fe0c6c1c94c7589ee2772639c85d064221f2638c0df08b629da637c32701820b2a636c29f059131ae1ad838c98d324cc1e3895a824f0cec1bd812705e1319e2f3867b0d6931960e182e2989310a421284eb09e631244a54c6389ea148a534c65b09f6076429e47a5837629a22d2c3490d490fde2d283f70f4931864b989670d8e25da62fc5d70d492a961af8aa498bb0c7418d885a818f21c406080c70f91316e15287bc98b3108c214860098af251c48c8823143d31561af8aa098a7116431f4aab8cb22aaa628c29705ad313e0b086e4989b13dc2914c4b82aa0dea624c6450a55311e4aa8013001200443e04beb8cee19d4425800917d52fee6228bfa8b8f16f42e38c42988b16d42e08c4392a2004c004801100292fee4b989490b76004c0048bfa988321dc2da8872987f192444e4beb909619d433b8bea987b0a441784c3b82be0dea61cc0c1018e1efa61bc31f0656218a61ac29f058d30ce61889810d9a25ba618c6c30d8225aa617c3290656216a616c3a1074618fa615c6d10d9e25aa614c15506760dea613c77d07552b1e56380d8984b10a421386a298470e641cd87ba984316543b84c1f867a303260ec5d90c961a8a60dc33d16352fe647b8bf89833276419e8c1897cf00245f346eb8dd6276260cca3906f5303e6078470982f0d141a386e48f6f22ac3db4c15814a0392609c16302b621c2608c8c50026002400887bc94a7294c3014c0f81c2134c2354c0d8cde3012605c29f0589302629d854104aa17d2603c24b0be5301632585d90d49300e276852e9803060431f4be980122fa25ffc4b70976287a5fec88d112e16ec5f7c00917dd2fee00887828f6f004c00880090f6d2fe6009801100121ee25fbc7130f0d2fd603587ad097d2fce15181a705892fc625a83bf08d91cae2b881fd80021cac0fe4bef8022004c3bc4bed8c7211aa5f5c01300221efa5f4c013002220125f3c01300221e120fac1f50dc52f9632682d497c7194c2f6853a97c30c5c02d822897bf259c0c98bdd922a250c40f86e297b709742c58a1e97b3198c5ebc7c517ab1f643464bd38bda13e42c24bd184ee0e225ddc2031776004a5d1c2af174600424a2c9450902212a48dc91b12892f3e497847f1289) (ReplayFast.packedGroup 6 0xe4c0b78a6a9aff1b4c53547fd8d021ff26bec5a90a3d35ee0ff82288e131bfc38480d89af30d0c4654d778b3e1a426bacd4705c6062c12783728d0b30b420384050d091c6e2db85a9188d059e38d816696b30ab427d81a116b135ce22989f5198a05341de800501c532763268c9c9ae317ac3094d6f8b7e16b46234585840e16b42f285849a6f18e428e44b9872e12e2226c00d08990416005810497d319fc33d867d17d1335602080430a7d174621684310a7d17262e483ff0ba132b61328cd493fb19644fe45d78852175a25cc427097131560058c5495ab156c56a46f7872a1bda387c6c10e1d11360078cac87330e642264c0f8cba303a5ddc2ad177521b62af886c9437003450d4b0b8b7e2c2a698c2911675082e362820a820b1a0c0824d198ad634c2686c6c91a3133f632b8d3699cb195467e4b2189e62c82637c2a518dd2ff62e38bfc828301b40a04b1f8cba2c7a639c5611a19317662e8c728b8f16cc2e34c458b5e31125e9c67b17a52f8e27c8be297df22345f74be991be2fa23e8c2a119c9106e20d87d0879b010c1e643cb80860f2a6b6c37906fe0ce40b286e48fab256400487d49ad700b42314d69840e0c126b3c3b308c5024e04983e29acb16cc34f4d6384f618526b0c9db0d21357e24e84a50025347e1d4819b0a291f564ac801300221dea2a6c4ed0a9a144a082c105055e003c00284090faa347c1824d5d83ae196c6544d5b85062f9a6a8c5c3046532561a982a705c5202632e8b3884e3159432d81d7078e20242a0828304e23542520c0df08b611ba404c1d70aca202452044b9897212dc64a48098c7618b40eb8565101135662b5851c9aaf0ecc56dc56b15b535561dd852309ea128425680089953157c6544d538b5e1a7a6a8c63b1a9d0f2602183c89a9f0d6c5d9807883db023402881ec86cb0a9c0e9836505c53536171863d08d5352e0cb85971a01012e141804b03e1091e1c5838d04e2341a017c0070046333c01781f10a42091c27981da9a9313ec0e8853c980715346014a1b801e286a6a3c2e702960b8a6a2c67f06ce1ada15dc597032e0aec6804d438c3a1a2a3ccc7990c01350635b86b5029e134269fc4571a7a18f41644d3d834606cc1d04ccb88c60e946658510877b118c20b83bc9a7700fc02082e69a730a9406082c8851707a4046828a9a6f074c1b682e29a6b06341644c7d8b2631f4684402583d200940f74d338af618fa50dc2a914352c461548b109a4f075c1734d1d831e1b825a8c59b15852ce60568b509013347417181ef009e0d6a0a2c2a706a60c3417282e303a6073c6938277050601e44048145167208324fec3c7178e27f423545df8c960d142ef86a49503036c5404d31809a06dc0f84d2f940e34b60d181b30ef5293e1518a4e9a5723e4130888e9a530c7461a4d27861a341c1c44d258e6e1dd2691c3c707c134863f487d90d11347e127820c9a3b00f402081ee9a370d4c1c54d1986c217ac35b4d098b26340627685490a2533fe2c3861a9797192c5e54c5585560d6c62a807899f310c421786b499c715cc2fb4c5581b60b92629c261119d2f9e02781f096ef05941bb82ef02f208d43714b51828a03920fdc77103f61b925a6c4c30cfa1ae259bc2a9073d02360f4808d03d92c7e1558b1e90db13cc0db81a5073e1502174c86d17cd0b8617482e0962b1b3c51345438cb215941e3854284a7093c129818a948f19f432a8c5288eb10b421784310caa2ddc23a48dd8022002406742058b5a081246bc3b5166d200e19389308ec719942c7868a808f011c542449f9662297a1eac65307a9011e02388d51006235c368876311be127c32f48d79006011c46a850111ae151c2aa854b0aa6236c47388e9050a291c58a88dd0bca10742e748dd91aa151c2aa855311b623a452385ad19f1235e5a6865e9007200c46b88dd0f9e1f143a087d9094e23ac4d0819303362acc15b80b70dc21a442cf858f14f733843b849a195660ad23c8c1970b420ad4312868a893f151c2aa854b0aa6236c47388e9050a2c5452385e50b76127c5f447638c8e192432188e1117623b44d98c548e6b179c52e470f8ce633ec3298a7b04ea0d8456746f796a21d8c024450b93422b0a283c7910a250f562f883610d6d011e41f8d15008e239c68085650a160f543ad87c70a0d142e32086470c86238447683c719150f5605c804711ce34042b283d5056e266c3e285078cbe338c68443d58a0e065c02388e702b60dec1bf823904b20cd405c8d010aca066c0c6880311ae0a34147884511761cd40eb865b05d607ac068804501e21c2c38787150f9a142c32f855304d1011e283819b032634041e780471006235c46e86450a96197c3e187cf139a26d43a086f10e2e0f5441f80b902b60adc1bf8295078a1b7c37b850b006a336409a80f087ab191432f87cf136a0f541bc45078a0e33fc68085470a96154c47388e9107e338c68ac48111c5338e6718d0588fa2382671c44111be0f1c686865907ba2bb46714d038cb227d2283c507057933fe4cd89eb0f8a2d363228d0311cd2a9e39286e48edb02dc370450b82ba01f408a44ef898a12ae32a846a87ab191432f87c30f9e27344da874106f6054c0ae83c50dca1b844228d14878b08ec11b852c865b075c32d82e2808f200c46b86270c3e13b4277832d0956236c2aa865f0f9e))) (q (q (ReplayFast.packedGroup 6 0x268a34cc6610cc637344ac454d86be1aea1e8c27b086210ac30c856d125e158c4a68547030e070c21788c507a21f6c19a86bb1b5d0f4627687450e922944380851107a2300a201c4030f8a1f642a6460f928219744fa440384f610c421586190a8e061c32f437392a201dc2dc84010b8e35bc30684031156183c3e28699035a061c4a4842d08621e5c4a681d10cbe1554497899f16f601341b982c88f2f23143a8c54b0e191a660d6829f039e2a0c164802306e5100e4a8818700ee16e44a484010b8e35bc2c384030d3223140eb8a3312991a660e189450da61b1c47b8959042a2b7c56141878c8a19240c3460f8fb2161c2a6cc99134e237a201c95100ee10042e38d6f0b0e36da0f1c09b05b101de4a8807703c625540f2c6cd1289078e306840307f21a1c2e7854d03bb10b42158ae2830f25340eb88c480ef2544215843100ee23dc142817f9b52186203bc95103ca05fc2c38401080601dc4a48bfb0e3615a45b681e304b210b43a8818712b22afc4a686451b96197a0c3c6431b8a197c46281d7133e25342a8892e80ef0dd4446858708060fe428085cf00ee077430788aa80ef01dc03a842f086225644d98d030d7637343298371030e2532307c1970386190c107894d0ac6075c5b688c504b228420eec1dd06ea161c2b181e1129a061c6e488c5053e073c6d982c886e703143bb41dd96da09640ee86991a060dcc2168077086218ec14f82a30a76076a1b9c9590c860dd40e1807700ea0b14164831511be0dcc19e860f118a073c17280a51b611a660ee8259038618c432082c5062a237c34c88c5066e183e14b89ca842b0a3c1a18be483cb22344a8840307f207944aa85cf0f2e2c540da88ab031a15a46d3894d042a369c4a686450ad2161c561868b12b2189433082b519f2266c30787c5155d085632287dd0f8e08526e1c33506f1370619a833717d21afa58ac40307f2173c4aa8b1511ee15a46d3894d0b0e19146e08b6d04b21d4410a4dc18c1e36fe2b481e8962b15a41428dc30da62c525fec569036a1d0a58ac42d085607a428d8dbe8f2f1e5c30786410ad2369c4a685871b6e2abe216842b03d2197c28d8551155d1e5e320862d0ad2369c4a68587085a10ac6e18b6d11ee09643a8865f0aa224bc1ee851b1b8d1d4621784310f9e1f144da87d906f22b0c19a86bb12b10856216842b0cbe1544571892e83cb25446d3894d02fe161c200840317f6061c46f8b1511ee07944628dc9118a0cdc14b84ed0b0e1b04366860d12b219bc2a5870d1b821f143ad8751042907960f288df1b4e25342c3869917fa1e5c4554d8b9b161cfa681c6730d8233e25fec29f058e293c16282e7005a2ff234cc65d12821a5623e884a83cb237c58a8da7129a161c03b80750d321a543cb88ab1b92231414f8dcd12b20dcc68182e305c224bc32e856d16da373c0f2899e9b9f30541644dcd8cae33e2681c07700ea1a841b982e30cba340a6e4c54b11be23dc03b8075085e10c41678297066e0dc435d89590cde1c343e187cf0f8a1d344da821594a20bbc1bc821515691e5e27681970a96144c3cb874115952c562158431162a36a62b6854c9a0711e44a04bfd814a1dda2a6cdd1125d061e2c3854d13d222ac15082c50346061a4f4c54b1b9d15362768587085a10ac18a88ab032e27a44628b2f0e7e26e428b85130a9a0e942a38aaf87ba24ba4f4c42f086229644ac864b041f152c6e641878cf213b4322854b030e22ac1508305058a06cc5578776830f065c4f4851282ff254420080770806340c2e38bfd17f6083c1068183030e05fc6e48da89ba3120c4254dcf8c8a065c6e6c9e9156937262c386450a96197c3e28a51156a065c4558dbd862a0b12681c58712a201dc20183f912aa340c6de820d0b9e05fc0c48dc89b9715444cf892e9b9315a46db8dc78c8a197c2a88a65125d371657389d31585370e2b4828516d936f66818dbd12a13706216842b0f2614441d28dbf87ba2f3a6dec5b9129225542c386451b77152c6dcc65f1b6f1f146dac7d90d2136ce0628db1819a1dda6d7c9590c96151c6d6c50b0cbd340e4a6842d085e212c23e8d03128136ae06b884a9b5325346d3c5630ba11bce14b86f31b2d36963e3865e996f153c32289e91a952eee1308a529573065c55c4a538b2e352c2a48a5297730c3465b8a5b048d2ed66a3836500f128e61bc89d314bd0b6e51c89b685a70b6c31082d296cf1cfc4d489b90fba2bea5adc9cd0fca333460e83bf17692d665b386a6961f26fc3864a9f8b262e7a549c1d116b1094e386828f15f1017e101800d000e2a4c18b825317760bf402f80ff001a2a7c5ad47fd835217145874253801a094c12487fd028e2ee23fec203001a001c54983170ffa12bc0094da38b62368a129c203001a001c5498317055a06845ad8be100be004c27e87fd04a6051c03c4da38b8a004a08dc11b08c536862c985189b3f0ed406484629b3b2ac44994d9b8172056c39d4d99883a1a7a6cbc34917c936564cd87d915660ada50ec3ff1439364e05e884495270c5c081868310ce2a4a40bc359102d36461aa82fc9b1f18dc6864d8d8cfe343220ac619082a184a6c5c9b91569362610487fc9b0f2b9415e4d858fba2b0a6c1c285071d316e02e82328f5b0a8c62d406b80d61eb26c0c2a1058d35fe1428d7e974319ec5d04d7f9afe) (ReplayFast.packedGroup 6 0x91a46ec07111b905160388144928b01c462a494180e2353a497c07114a9246e0388ace91ef01c4683470f80e21c3a139c07104e500260388008802301c400848df80e22e8a136c07104d9004e038801286b701c41ad409180e2024235ec0710d7923160388aa2911b01c4511481980e22e2a40ac071177d09d603882748fa701c44f2472180e2296a03cc07100f11b8e4de82b4876301341d88d2282930524237469580e22e540088009081630b22e3c4b103ba081c42d458590da2c0a218c1930e3910b62af842c885f164c63d442d89e621b457881ec8843125431f440197060ad21fcc4f90d0216121b9c879095e128c62341dd8962128425682e8833b0cf41bd418784c2059619b837881d30594132837e80e301c44aa84a7128901de05a80bb0dcd01c603b895900e223dc21684010d96061c34a837280ef1a544a0866300ee03a432c894d17ae24ba074c42d085e27d203ac553153d00060008721033901c640a80710c8201dc03a888d0b3636dc48d407581d201dc64c88df03ba2312038c431118a237c4e7843100ee1c343e287d90f9e26d407481b50dc601d412c8261111a2cfc038407595ce1082038c311103201d403883f9046608ac2e387d318de0182462c9cb118a242e38688ab8f8a212e3ec8a708dc7272c46286e311be19a4425894908622f5c386443180ee10b421885470a9e2da44a6484b8dc6237c33489cb118a01dc2c9868b0fba1f1c2e846e38dc620564a480770b26272c4628db70ba11b8e074860f854227422e8c5530e1910864ac860f06f10f46130859b18fd0ede0c68c6c81d301dc2168431115603a446f866915be25341e889490b261a2c3f18741076e25643298421118a075c2e885450a8e13ac31c89d90166332a210c8ab00ee03a446f866907a225242c9868b0fc61d044da87d70e9a0a44485881508420cdc58089b7165e049c178826504ba006c0c9809d0dc50ede455807701d2237c33483d11292164c3458adf129a0cf442583b711890f4656f894d115610b4218855f09e6174429d81d70ca623144ac834307a12b7e07488df0cd201dc322854f155f2f5c32f4a878b261524541c68b0fba1f1c3bbc6450cbd03a645580e912b21ddc1a188c512b2212c4a6895900ee25465ec892f8a9e2b42425c077085a075c32d8ca90ba225242a38a9e8eef22ac07483d1118a256433180770eee164c4a487ab0fae1f94602894d03ae157c2e847778cc601dc56187d70fca30144a681d70ba2151c5cf43d192b2198c34683b78c9a198c03b87d70fc6271c3f289b50e821f6c3528ae7165e26dc12082650eed03a6217843114b223143248431085e296446283b70132212c07489b70e72266c4e387c507a103a603b8431085e29644628a87076e026442580e904ba099449787d70fc6271c3a08777165d24be03b88c5150e0dec074825d04ca1a442c9894912a2246e03b865f03bb151c2ab81dd125d212e03b88c5150e03a412e8265051e242c40a84210682183c37d86410ca61954541894d12821f0c3e7854f138e1d0412989b700362b7c48d86de876f01dc218842f14b2231454380e904c2223412e8265051e242c40a8421155e0edc3e187cf138e1d0459789b700361ddc1a0860f0caa250456f82d902ee33644254adf9b5623123bbc01b12162054210837b0fea1f6c04d8129085705dc37143b780ee10b4215865f0a8e153c2ab894d125e154c1ee8a9312920edc3bb49518f861f144e387d90fea04a44a84aaf886210bc52c864911892a1e46287570eb6271c3e386491506183c1e8c7db038601dc32f85470a9e0f42541c0770c82194c517894c81d301dc1bc837f067e0d0430786410ca625342a782530e1a1f0c3e789c70e8203a4425495180ee334c485881508421ba46708cdf0ee903a64db801b051e242c40a842102c203a466c891b82ee0b62404c59b0d151e5e171880905c11a666c982bc8803246c32a869885bf06ac0df8457074107960da8a8680ef251442581e512aa10c4215807712a20b7c308861504b21b4c36388f712b22a0c446842d0856100424188c5125e1e5c1ee8a390766252234cc42d085e1a62541c95105be01dc21584311ac51a664fa891a8c1f10bc1fc84311b810f462e8894c83cb0b7c4a88431085601dc0f2861085bf183c16f895507a21a62239c62d03150f46215807708622544366861704b20f442a3865f0f9e26d41bf815108e528ce0d68b4094230cdc61d4701862a0b1a16fc60f0a8e254434c82df0cbe1f3c3e289b50fb21c024e7c8c513971004425499f832626b234cc69912a11e5e2178431066a0d0c4ac86c70d751db60dd8b408e031c043d589588e9316844d142df8c860b7c36389588e0301dc4a8842b085e10c436386170d7609646e146998ada2f3a307c07712a210ac21888f70ada0a1430b86d3179d18360d78c5a8b8f06bc01382328a9b06b41664475852e365a201c0cb1a511006216842f08fa183a16fc42d085e10c432086430c8a19243238959129a23144a086bb1b9a11d431982df0a890f4632086431a0625621b9c9410caa339a0c3c42f086215320bfc76d0ee101de4a88077030e369c4a686450b72252413d858702fe18344e7820e82ff09ec215843102fd061e4a880770b72252420085c71ade09ec2c3818706e6100c45583d10d3210c421586190a8e)) (q (ReplayFast.packedGroup 6 0x27343f28cc09bff06840e881ea9b2f13d46cb4ac98b660c641038ac9045609e4030461f859206d430f4d178df61b9468b86989377152c4dd4dfd8852109c3544dfb836229ba6bdc26b1af537e629f865907912d664e387e516b21fd245fc8bf0d4d171e18c86790c7a115422b85c7028f0bfc0a383049bef13ec1568a029beb271c3f282d7117e2d4a6f9c15f1be535a631d8694828f051c0834a97855e04046b48010889f08dc11d844f05a9069e0d38a9685b70b6c1bd4d4f8942353a6f9c9d50f5537c601b803905a5141e31185068e030a843804def8b862e426f6c725039937ae1948b229bd30d0c19e88ba877b0ef4018846287b70f6c1e542f3839e2c4427b8d7505e6062a6f3c55312cd37962c989a2977717645dd4de38ada378a371c6250c461b8a5b2cb651839378e22283e282b31f3c3a089d902b22b2a6f0c3111131377e1d9856707b93756149840d881a1bda6e8c7a70bc136c60d081e704d609e403c4da783a6079a68fc1a303661f2263dc6df0e46072a5f6c1a303661ee254cca9914bd285650a89370aaa25c250ac5510a9628520acc01b05220cf433787c30f9e1d344da82f1033a05641bc4b918cf236c21e0c3c110d12d0e0058101172201e2571c04711c9299e0a9815d0dc927de1a38ca08d331a6415a46af8cf21a7a30fc2c903660ef20a4c2ab08b6037c0a480b087a7075c14f84fb034635d21d8c675197d076627d81d8874f03140668c2c83f70ec432288530c920ec441e86411baa1abc6e884c5074e075c4fb83b103f621521d3c6cb168507ee1d888410c82075c3578dd11baa13145f688470fde210c424861f0c3a18842ab8da710a2377c42b859315c61f5c3f187dd0e9a1d043c982b7056a347c28880b303260e941d383d30ff2299c63d84a904ca174c41b86bf14b207ea6efc4a70d5d369e32086af1ba237540eb8a010bda157c2798da69ba3191c1d8884c8d5f192435783b11079364e6e886b89a0f18ec6c98d0682b302740ac46af8762375432386af109937762568dc89bb7226419088789b9300240098dc89bb319ec33e801283f7011c19a81fa9baf16c42914dd58c860ec442c4dd3888a2e325d3c67d174d2e5e33d8b969ba3133c03c4b3196621a2a6e7c67d09961afa6e6c67f193d06f61dd81bd0a45372e33e84cb0d692a360d88a8c9b9300443df4dc7867e371612e83789b87002400880130f0537061038bd29b67128c6014db186321a7a0fdc61d0c420bc417780f701f203d437081fa9b5f0ed42314dab8c22025604a861283b307642a04b7780f21af45d9415982b22dda505ca0b0d1536a6325864d1199364e2af8af0978b1f643d54ba789961ae25a1c1d706be2e9c35c43b18762191432488cd16862c4c6c984c50c82114c4fa8b1508de0f2c0708bc50d8e15b42208273093a2dd25e2c3b116861914253897b178a25c4310897915c61f8c3a082b71b4702e4672c4a910e92f161d886450c9223345a18b131b261314158864108a627d423783cb01be0ecc254856b08c6129424e80cf11ba13d457843b187622c745a186410c922e4c26289f5078e245a4fbc5e913ed2bb612c81e893ef158c5e249a5890624e229ac0ef056d0ec65768da303ae2d0c32089a5098a0ec422989f519e633942f685e90a6a14dc4fb8da788a613144f080df13ea2bc44a6839e99cb2d0c22981d70c822804672856313ef120c49a89f7127133ce241893a99cb14f427c8cd5893a33ca4d2c64712c626943814b698ac617a429f49a58c8e2da44ae89a50bda17a44b089f708aa129463749a58aca191c5b4895d0c82335429e86330c7227dc4b086c7134927de30f86210aa627da5e2cbc519c926962208cfb134a2adc03c4aed8c86191c4b281d7168619043888565078e150457684f9094a1f525f6c565078e2fb42a04da3894e2d0a0a1c6c50ce6050a5f8c325125d05160688bf0808305140208c949b2f16bc2914d938c8a191c4af4d738c76075c2a08025166d358e6628462968719145a18c549abf19ec4524b438c9229ac4918b430d5f190448983b183ae114c63883c70aca150c58a846b0a822f8c26586af0c7613ec61683b100112da63208b69079232a26aac55f09e62bc4683863e9a9f12b462d4d239a4625cc2aa89389a530d9c15382ea9a47155c2a989349a0f075c59b8ca886e707741b94d03980614825a1c643168533e622d863e966f0aac59b4cf3894a25340048011073e27d252ec67b14b9339e46e846298ff004400a4c6f80120044009879e98b7004400480130f913156240896898070eec1dc840b17cb0044009839c979f004400980090f1529762f68a5c977f13dc31f4bb9877217142924bb5851211145ba4a9d854e2a725b3cb6705692e8e36186c712fd2e2e2f485610c212dee33f8b6c96e7004c3b94b6d854e18fa5b4c61d0c4215742798af5156206342c38c78962b00fc021847096031af435c86b7099e2b9e2f5807895c7187459541438286297256fc1b1112927de2c989f6959f13cc0d88520954709846794a5b8bd214f252ac335154127de6a18ccb0fc602cc4fb4a2388a635cc238445d8c72117429149e5855e1f224e7c7d91a85160e2c1818a93971874346407180e22ee24dec071176909c6038827092b301c45b9495580e2368a4a6c0711abd017e038805e929301c46aa424780e2) (ReplayFast.packedGroup 6 0x319c66a4c898fc626d43a0837f01de26da52ac67f14a92ce654e8b39191208344434e7f8ce60c6473f4ebb81723a9a70cca071c313ae631d82ab15e210126e2c3391b8936ce6d984629c0f16c47034bc185562f0275bc3371d293ad60d88d969d67195422c4ce986fe338467486909d6306b433f82a116822a4c1d34eaf8ada06c41d98b9c9d5b06c42dc85690bc6271429283bb00a138c60468e3103d13aae730856b0c762992754c33714e2274c61d4e5f9806397a5b4c1d716d107860f08b1e9d4f29c44ed89d89d4b104c5ba4ea3834a07a2750c41d0b993a7e25784a318b53a6e4228e9a9d3b065c5974e9b856e02d473a4e0b86f63a543ac899b1c153a661b4820d060933662cd869093bf2cbc0c78cd88e9f19a43a289c70e9e1f643ab89de9d2f05f410e4cd9965e065466c49c99392261274ac37b139327243fa4d1183363442175c65703a60db41754e9392aa148a748c29b0001116622c84cb08dd3a3e73d837a9d1b111456b4e7f86ce0a9c73f48bb851e0a4445d4bfb988a2fec2d58972899b133435c4b6f8d8e2dba745c36705c527564ea868a932b0a7c4ca40c186560a7c61a80c11a5a0b12744c54f0a593a1e1e389889d0b238c19b88c89c4f151c2a585551c4e25ea741c4ff0c7d3a0619b88d09cff1adc5d78d990d3e15cc616457f8afe09442f94c2d881600446164e7d8ce619fc4754e7b9b2a1d62612c93f184931fe33d867d0012376463f4ae78d8e1ae435b84c915cd39e60d98c6c944b125c5124d25835a0b2a562c65714b22b145124c259222206c50f480b8cfe2a82134c99904d2202c692429d984a198c4a941f7853a07dc55e4e778f861f9461247ed8cc61f8c3f68ac315121a9273ac6e1108a063c15a4e678b5237226fec3af1ccd37c62868ac2889f22cc1e388ac82bb37f46f8864306f20dec0ae8153089e2662739c00b00061efa734c5a10aaa268a0e3c2d505ae07240e38b2c8a9315247344e718d3a355a737c65d140535662c38d589cc30ecc2b581b50a423234316863309ee0e9a51cce61147139b605c89b69cd317646534df79bee39a2735c6751a9d39a650182af073d37d6147864d068637d47224e678b6e1492498c2a1126139962d185910ee9395634088a49473297c0cb8a390fc6096c72a89b51895398e0cb849e9cc30d141a38a5f032e1f8c72a89b50e820dfc66d8c4e92630c4c4984e5f8b6e147272ec0cd018a1f2272dc683180530660ad80b91831212e42587589cb302e448f42db82b602e416d4e5783862f2a72aca5f04be1f8c372874119b5394e06180c90f912a2e0ad80b915160dea45fc7e5138e19bc45f8a949ca3281c06687c09c9f0a841898b269c9b033406280149c9712a443b4e4984ba313a24fc5a1093d35f627a8d7c9c8f00c41ce4e458cc6390e3eb868c9c83030c06487be952f12bc2518a969c7f13b466547af819a03143df47298aa2152c49a403b807600e42974709852e271c3a687e508ea2af435282410ae2389425f87290f5d04be32d81d705d5028e09780a30e11349e32d8d269c7b16040c484fe985b00240098c2c9c4b0a5c3378e2508e92aee3f289c7026604bc55d82d6951b157c546412d86f60de4040812c85e7069417949bd854e26f25acc1fb16b10bce15482f29aeb0aa46ba421583f60852379c64d0de52b261ff8ac89983192c6604b43862e2d0a1e9c65b07a5355632d8d549603195c58049bd9a7626f2017c1b7005d247e0fd891e9b6300346d84d738c6235ca107c645041d02c615580b09c130c647044de3809e378a0d3c311034d2a5e18b8a969a0f18c46834b7b8cae2dea567c55f159d1ff627b87fc8feb07ec3fa47db83f61f6a520c65d1481353e2538d4e9b9f19546e74dcb8caa372a694c6571a512a7632b8a9c972f194c5cb41d98cb6076271dc31f149d153618d854c9adf16f46b7471b8b6a1c6a3d6c29f0f592a362798a8c9c730a5415b4e37807e038403c4e3584ca38ce0ae837e81fb1f0c3e789c7136a1d0464e837b136e03f45974e3184d601e2717c55f09e6147a702c8531c0a21422fec7d70fc61f944da86a50bfa0de270dce1b107538b62de8b909c5715d427f4e01936a1d041bc837b04ca097470045c18b822fba5b9c01100122dca714c5871585059e0dc8b40825b04b40b34e27978e24ea627c155189d3896177817d82fa07321cdc3950736144254bca970d02004207ec1290855036e2b6827317ce074c0f440b181b603f40584be78ada09cc5f380789c47073c0f44ccf999e07b2653c261194d38862c38ab4946315b45184b0d877e2c321cbc397073614aa3caca5f0b421e5455a4e1f83661e1270ec59b10ed37866f088eb065222026f0c3151bc1386e41f8311107138660d681a303661de270bcc1306f52aa60d58aa89b7b0a846de4709806e1c224eecb230c76277270ac5b90c352a262e98a889c2706cc0d180149c230a943bc4e0f853e308261cc1a303661efa0a4c65d0291175e1958a4f187116662cc85d69c1b08fc2964e0b81d626da704c5b3040e08aa703c4f50a3d381632d81d71401380e42282b48cdb19b425b86a6971306345c44bc593ce16846b0442b80361fd404d842a85bf0ecc57a82df08c510ae1bc837b0fb6020411b842a9453168466447e9978a1fa210ac343138e1f9451482149c03054c68b4cc18bb2)))) (q (q (q (ReplayFast.packedGroup 6 0xe740088a2d19fa19ec06f80790c7e0f3429a8de30db615ec35a472f9bb2300237ac0cb18691bbe09f80e480e701cc058839c8ab319ec65f453589a212542048e828a6719a455742178cd21f0c3e787c50e9a26d43ec82ef024e0de43458235042e2662168c2a5065a075c5b486bd163e2c1c1e4418985a225ec0c48a7c85a306d44ba81ad11320634107859705a10b660da865519163aac1e542d19746312a0c4cc4b0caa322c1e38cf280d714dc01a806b0c8219145c988cd122e114c2b283c717c611ac66284cb08c6105c608406b90fe01ac44e848111921b1c46782610b36245c23e88c70caa322c1e3898b0cbe268c3e78625136a1d0429a837e80d721fc53586c7103a233c32a8261191612a442f815b06fe245c3ad83c70f8e262c32f4035806a3adc01a853712461b1c40e8d2a806b14dc01a806b09022242035c88b110a1fdc32a86c71916225c2418889078e22542a7870d0f9e1f144da87d9160a01ac4d740ed8b261a42035c15b19d100d622986550c9214dc350837503121b6c2fc80350902244c2418943103e22bc2b6828f1a2a0cfc742867f05a21ce439f899b138e1cbc3e2865f0dea18ec0358c1301da0ddc62782d90e4a14cc4b385a1032e152c74b4533895e114c72a84a3185901ae32486a105a2266c3e2865f13521d6c1bf825f00d50b4674e8b2f136e3224630406b8caa114c147867f0dea13ac1a0833f103e250c48a84650d42277c37786e90e7226a43d0876b139a1d6c3ee83c306fe2f6c12c806b05a22f142ac42d1851e19242a5853318c2070c16883b303de118c02280b313e51bd631f82af055a1f245788bc512cd00d60c484530caa19242408913090600d46098ebf1b3e12bc47187d117d224c418984a30c7e347c61681010b020c1201accff160a2b9c2b6881f128624542298655162a0dec1bf83351d0a097c33f82a10dde18fc73086f509d6259c2d0880b18aa152c107870d199606640c887cf016600d459686f101e1202e32a84650bd231a45f18dcf16fa30b2035c42900d617820c4c4530caa119436384c5191627844ff84830312202c68a88b5114e098422783790a9e2c3a405c453098a27844ff818909061954645880b14aa056c7258c530952275a52ac64906fe1d643ad899b0f8e197c2a38a55116a24e474e8b2f136e25cc644c18d01663232405c341067e0344229864904b2098412f88b5101624e4147873913360f1c4e387c505b2197c0e18547131200940f481a50766005405284628313120c254818902b6275c7258c538f8a166c6da418988a613144f080d10caa2c54645864903121d5c3ad89c70f8e197c62989ed11d224e41508e611d0d06261bd837f066a0cdc13088e90cfe0a8435f863f060e06245af480b905624844a789df116914de29b880b189712044b6480b8a6e29ac29b880b12452c161a08c4a901714dc4058b0509022244457896b04c23222582c481122622bc5828d159c1603b4077891e960b15b42298655162a0cd4742867f0d6e1ae42f385eb0996133c03c8c5b009e10fc1d683e4901714dc4058481122622444b58cff04c22c141bc837f1a2a0cd460983131262373468f480b88a6195432485370902244c58a88910ada202c67f837906f6385c12c8ebf1a2a0c4c49884a316ea347c22288c51b9933fe3ac87d919fe29c44714cff88a6195458a82a11cc2259c4e4c5a10d21202e2298655162a0cd4742867f05421adc35c863f1cc217a42f389c309fe24c40078189144a0c1a29bc80b1132234429b88b714fa114c2628ebd13c225fc06889c9066a0cdc73e8aa08a6f202c1ba853714fb11f44b145379d7a14da405c80b14fa3adc67f8b4d1a5711f41ba89611a5622b4644cc8919b133fe67f8b4c9c3b3a6c0ca8cda99ff387423e88ad0e0611042b684a910de02e44db89a90eb61f741bf825919fe1a4253ec80b14fa3adc40ece1d169a3b0c40e847d0542258458288e09d871f3c4da837f04c23b0623e8960903b11f43818961103a39842e8895c94fb29f475bc47d111d29f65c98a7d1d6e2d3475fc297066e1d3c07682d69d6f2d34334833706f62f565ea875894fb29f470ec15b09523a52573c33f04b60de253ecae714fa2d3623e88c695cf11f4381881d11c219fc1b58369118a09cc48d83cd1bc529f65c98e1d1a0a2e4c33f82a115ce2d341bd875b0f8e197c23e8703103a39844ae854b14fa257a5a6c33f06822d32573c2a10cfe01ec12f837f0eb611f438187c7103a398432f8ae712ba194c2a5895e969b2f6c34885870b42168c6708c57036a15a46be8a6f0a4a2d346014e9588fa21ba70ec7e30fba26d43e3865f08fa1c0c40e88e1088212a4150886f1cc2056c4ae837f0a9609645c6895e90170dd475e8537101621fc43e8e1d066a0cdc550867f1101387616d89af8952216a405c3750a6e131422989e101a2202c70e89af0cd21a2c2cd88cf1d6e22d270ec15b0952387434849af86ea14dc262845313c203444d78c5384c229562cd8c84935f233c47488b514aa3a52405c4a918a6202a29bc4c508a6278432a8b15191614dc66a867b15421ad44d7814b04ae01e2629c7e30fba26d43e389d702b62c6c1bf833718a514de26286550cfe0a8455086b50c7e0da42bd85370be5202e3f187dd136a1f1c4eb815b06fe0dec1308335101623a275ec4c50caa) (ReplayFast.packedGroup 6 0x1f6452f8c99112934ce4bc8987153d314e330873c95bf07ec330863318a6239c34182df1a66151c2b489a312f2161c2cd8adf0a4534ce3198d3298a7314c1dc81fb0c6622ac32f85471a67107428e4c5383f634ec4be8d3318a625e42478bcf1aae2dfc5ec865e9a7719f433d8bce98a70a446298d39926e120c4294d338aee123c5e74c538ad218cc5588a650b0e15dc0c68bcf056a19f44d48d8512f91a0e3418681179d3136629865e92ab25546264d2b8c72115c74983a099ff129c4b44ce9856212a443a8c1911ce33a41a188cd19df0a9c23e848312be24dc32e8453076639542528ce7893a339a674c15b01723a3a66dcd1119b5334e60b837b1c920de265fc54b09da1924107865f0f861f144e38a510a22007c74881c6995b194c2ac40b5816a38e264fc1fb052219bc3dd404b836e012a64ec5631ae60cb20fac66f05e22af407a80f703e93246148872b83f632422b8ca2f02bb057442941fd847a006c55e82f10d4a15c40bc809d03f9026e11e801b06922a5423a8abd0d4a026c0bb872a9913195426282ff0d721afc363857e98ab19ec69986b69897371c66f8c0106822952600ccd319c2337c50f8cad1c652f9645d82b4875b0ed41d68be48bdf19ec2f74bf581ae39625f6c893148a22525d1c1fb0c8e22b25b3c0b910b11e861d981fb1562148c2a3818d0f412cc623e895c95fb23e423e884095b33adc41c4a678c4e0ada371cb670dc6189c59847f1869222fa3a3c5d30b4b19bc2d2430384b20c0a053c0a7060117f618988628adf26dc59780b3031a35f46d942df8d02396a169c4450c310a66340863e82bb2c3c253815d161e190c42b8663053220ec254868d106e1f743e3865f03ae2b6214ccb0f053212a441b429982ba0a7c14c833506590a66331864305321fa43524299961e190c2938bd90cbe198c42487ef093a12943468dc90fc617f42b789b506f20dec11d808102a62fd20aec15d17da2f6442b415d907a190c32f874710762fb442b82df10a215542e888470cc60d0c3218afd10aa198c1a18b0f0a4e21243f7849d095212943468dc9106e1f5c3f18c73138e1f944da884d02ba0dec2338ba315ce0b4c14c8ded14cd0b7e3f88c0105be2bd40d587ae9803151c58788470aae21540da8b211afa16dc24e8dc897db129c5874b1590aa155c4234747907a2c3c3a3884d094e0a3c42b8b1517470d0c32189c70fca0b5c2338b52965b1ce43eb8df105692c5672288568e8f20f458787f10cb2114c3a383c71bea129c42b4747907a0d0c3218a0d13ea034425384b5193a1d1c42b40fd8686190c42488430fde03f2587c9130d422bee491865908a60f1c53b89f5029a122c2694aeb88ee213256cc54703f6127425384a510ae3724331868d0fae1f8c4e387e5136a1d0456c88510aa62154685865b107a0d0c74e815c95b3151c293850115b221542ab85fd108e0d0c6ab883d0ae6381256cc5a91a1617946ab8df8869b195c7454133869a0bc409986a68d5f0c3c3574aaf8942377252dc931106d2956670837906f6054c65649ed8522279a4efc31711ee07fc6c849d182be0dfa4d8c7bf054a0b224d7c29f13a100d625380348e3b154c6d042318f8a1f6455987ef10861f143ec87cf0e8229c441f879110721d8c42482b5056e06340cd81930d1a199c118871d0d2108c63e287d9013202dc41b831700be1efc257805d094600241038b3f0461267632b82e3160e1af24c5c20905fd202e47d87d1890221021a5c5930fa108f61a582ef047a1a923d6c5630e5f194c52d40ab81561cbc45080b3031a210415e89a90fba240424088fb094e240c3d687ab12091eb63638ebd0de902ae39788a1005a06343d681a10f72029405588410166202a3d6c72f114200b4059818d0f5a06943dc80a50156202c420481d88f623e2405c1fb057a266c3e2865f0a9e155c23e88ff11e629dc47c47ad8f5a1cbc01681c1001e033a3d6c72f114200b4059818d01861ee40d287ad11f920160fd8a428fa307ec2a986e313451eb60fd85530f43197c4ce82bc8e9f0ff420485ce8e5f03145f646f588fa23e229bc9cd0fca2f2c6668c05183a070c1df8335096a353215fc0c5168106260e78db0830f15a470a41498cae158c56c411f9c32302a01ac149124500ce01a893100e6032c69c82c9100a1ef43bc8783073e1f0431d86690b421a2c3f189b50066061c5758014806b047c01a8a070f8100d6039811f057e00d40c687bf1072214415284570b42083c42986530ab214dc25481888a6f19fc64f81011d31062601a818d10a220e42d0820f10a619240c4883f12460cdc14b8a770e9e26c215fca070f79047e15f831300e6032c254811f0dea14dc0688a2d0f7a00d43df46f59896215a29bc3bd0fae271c29b806b107914de324803513da20fa0c4c18910ae20e44288847107a20fc33485a10aaa102e32489a2831301ac0c48536842f168457d403385460a343d687d100661d543bc87c1081605940c3870d066e097c10b45078a0e268a039c657053e01cc0658d3b1a7d01ce32b829f019601cc6af8db288171e2c2a5878280e7032c14f8657094612bc0398559002230b4004840b00260e743fc407381960a7c03982c88a6b120442943bd8d1a1a443348cee80e7032c23186f5023e12bc25184a90962195c201829f0e5e0ef40188d3b00e6)) (q (ReplayFast.packedGroup 6 0xc441a86630f16197c3e187e5183a28c441647d3894e0034001800b124d1e2e2a38043007a0f841d98a31104a154c416475390021e2c3a98043007e28323c5c65d0ea70034001800b14f11a0e2a78a828a6b19fc35b86b90a6a2d7c17f82fd055e289229ac00f055a2894180426f8f9e1f143a08a510f0d03661378d7080e319a44044031806222cc3a9897b01b201c44b88381900a03de2c98db680e31f4c473807111fe1d4c4bd8031116614d44b4885319d225f407b8683036219542628c8b079615ac7038cd481ef23fc01888b30a6a25a44bd885319d225f456f806b054e0d9c1c0895f09520ccc64440d98fa6239c01888b30a6a25a43a9897b00e223fc429897901b225c4674897d0d8e3af41e681f91d5a01ac15383670cae33f45888b3881b325e43a9897b0a6a25a442980d90cc603da06cc9790ea625ec01888b310a603643c588750e7a206605c81fb057a1434383c65f026b36543e240d980e223fc3a9897b006222cc29a896910a607ec48e88270d16268c3f18547136a1d0437880b508fa20640c6819b0326065c36f88950e0e09ec0f8804519ca02d405c815b136e0dec078813501b1206601888b310a614d44b48da3057903de07b897c8fa71d4c4bd8669006222cc148853512d2214c6d1881881ef1b1c75e868280e3221c29a8969105201c413b80f711ce0c2c1c9838b02e21c8207bc0311166214c29a8969110e01c413b80f710ea02e43a98ea712f503de0b78c8280e300c445988530a6a25a444a8da3006222cc429853512d201c415b89a908fa1f744af875312f603dc3464071910e00c445988290c4a0a3c14888cd11ce0d4c03887d307220e34142830f12f224dc4bd47d3806222cc14888e7051e2334429853512d220a43e983650cba1a0a49bc0311166214c29a896903f617e42cd89a319de2622443c0311166214c29a89690da21b4c365897b12fa198c69989710f1621d405c8819051e0a444668cef11cd206601888b30e7a0ada3c5c535095225a20fec66f03f91e1e4f381970b2e2f0a3c0c5930e631a443ee87c714851c261a982a705fd1c061918d648dff06bc6bd44659a221dc221bc393071a09f43904289871a0e4c1448720881f19544468d9288070d2438443d783f61f0c596865e846f1114037856d0c32338c7464209861e346a07ac1cf1d4500c611b803112f619e418a82a1094212b42588bcf01ea0334062814704121e2a07ac23700621c044bd403187ae214c07a88ff105208dc1508d391cc225c40ad8031112a0c4407a88ff105208dc1508d391cc225c40ad8031112a06b415f8b41019a1e2c201897904f614d44b48205129900c634380f511fe00c44668213145201ac4be440381ea23fc01888cd0c9208dc150894b123a20a441385f907ae0f6432f89891cc22dfa1ebc23710ea0c4c1eb43d98f8a1f643e789b518950b6619a82d68583159c558423791ce14d44b480f511fe00c44668237110d098e1528a3e843f19bc51041f98882377a07bc6610cc60f644be86cb154103d61c0895f01ea25f41eb831b112a0c7c4bd82c112f2166c18488e70cd21a2c3ee87c70a6a25a401888cd0c9220a432f82d9131103d61eb831b112a0c7c4bd82c112f20c244738031119a0c7443a8da90a6a252c48e88270692166c334829715862a6c4f787d70fc61f8407a80f701f21d343f2873107562af40fb823d0efa1e043c381f90dce1d8437f805704c610dc207801f043d0b06429848107ae20a44b4840312e211f4241895f126e114c1d9846305823982201c031119a19242fc83d70612239c18f897b0cd20c6c44a88290d061d2c4be846508051d2e324866906921c243eb8a5e88cb20645b744039cd224da1ecc6690cc6239c1ac897c87af281c527878b048b06cc110c0cd05990836110824504190e0e1c9838d06ba2562018c03112be0e0623e885280630e0401880cd018a293c3c5438180620334062878b08a6214c32e829f058612044b4894d09fa18fc0e785828063114c2328403053e20a461a82c908c60c6c018841700c60e0406f81a31c8d0e0632e82e5141a0d6c1c0838307960f5c1ec809688cb119432b829f105201cc3a98cfd0e960b1416480cd018a1e2c22681cf16ee0d346a38d39009e062419747538a6a33fa232c753018a26bc3a98853018a25f4589853512d20a7c1648035035a22544b888ff056225ec33185a11a66268c50a847d08ca257a3a9c8ff12fa2c4c14f88290ea60334065878b10ea214c0d181cf1a7239844b88d2b0cbe11f44c3895f01b619746a34d2b8f9e26d460d88e71b7a34ec4bd4aa788aa117c695475390a614d44b48753110f129c4bd475391fe25f429a8969090611f449b895f08a6118c1d9897108ca34ca3a5c073036a06b40d181b30f16281c22b832f153a2dec0568e3d110d08de4a588270cd205f43f1868c82fb0cdc14b8649136a1d2c3a9816506f60b541778127046e0204553817c860719a40b283030d1527be17889ef0d1535365c189b699271f743d5468388fa257a232c56d0882198c2298829094a1274254868d179e21d43f1815b136a1bc438b837f06f6306c23282590686239c1da8b75119a1a0c27082a70cba290431f84fd07391196220894b19260f7402283cd10a61194229815b08c60dfc1bd80b304720d0c08a811101e201f40514d3b8f8a) (ReplayFast.packedGroup 6 0x25b45e9812512d607ec10e88e305da28fc2af84f31122054c3e7865f0bbe155c6ce4153852226d43a08e35130a054c15a89d9067206540c78bdc85db0a444b581fb103e24544a1896706e2154c3e78c91136a1d0470080b7017a38d40a98b0305690876092896b06ea07ec17686d91a9e1a5c22e8a211062259c44881f306e209842cb81970e5a087222ec4f90ca616bc2af8031123a209c5ae882d16de115c54942ed821625ac0fd82ed17ce224413085df0f9e26d422e45df86e2259c2d78d4e85db25ac0fd8b911122353c176875b0f8e0dc432f89670aae355c49942ed84c2042c22e41258bbe0494258887103f625ac51787cf136a042c1768b911122098422ec37f1826213a176c96b03f628bc3e7874111c62f8c4ec41258bbe07ec4b58a2f0f9e1d042a783750db22fb444884b110e2049418c88e3057334c442741538676054c1bd412592d61f3c4da84b110e238d43a08d4f0572238c1038821119226dc6e38253003602dc0c68ac91c122524135827917be049403c42b99a9e25ac3e789b5096221c471a8741103e24544a182ed13b22b2c00d80b70572063422e89671c020cec581c33917bd117632b8eb5129211745818d5e97db07ec4b58a2f0f9e26d4130837f17a6056c4274bdd816e2f722efc6970b0e2f8c2ef4be78b66353a5f1c84f01722f4e25888708bbf07ec4b58a2f0f961c643e78741136a1f0c3f289cd0a9e207c4a18c9111c60adc4db86250c4e0a4c4648bd312de17642ef884f0a5a180c0e582650e4a334a5e9c6571cfe351444885d304c2180a5e7c27314292f1e2f4856304912f0e2a3854b0ca609221b8ca4312d5092635b86b50c2636ac0a788c504921af41b848538a8e152c4294b9b911a1ae25cbcbb7145d279615689e488570e2418080ff12b10ae63e789b50f86271c0fd881f122a250c4648e850571010e021842a828f003c101805f028d172610985c8971b114c32c863e97170ab415780149703129c4b54b7f816626da1c1c0b910a9000e001838296ef000c5f84437800610da144c0030511103e001840e954f000c55349df8006277a1d6c00307590b4600182d0933b000c4ce47f180061fc25b7c0031c8d2da60018e309673000c75c4aab80062aaa596c0031cc122fe00188be9643000c5f340db8006036a589c0031a7d050e00181429603000c58043a780060e9a138c00304e11a160018684848f000c1234b0f800634f24a0c003128124be001892e9237000c48d48f7800623da387c0030e1d2c0e0018b8084e7000c1394afb80063292433c00310cd09b6001826c873b000c1ce43a380060e8a202c0030809101e00184068743000c1d043fb80060fea1adc00306b5024600180908d7b000c35e48c580062312446c00311192056001881484eb000c13a472180061c8203cc00300f125660018958958f120442a453f83a214fa526c037158d249e45e885f1afe233a088c7bf0147028c57d87c08147000c1d08755073a120c23e892709de118c3b984a90ef602cc3c286430cc6056c34687e30fba26d437887170f8e0dfc1bd8111022a197c11c834300fa151c0518a4d008a03c2218c763016a1e44559868d0d220ad40058667086113be00183a1073e249c2778a7895f7129c49345278bd60d8435d42378a4e08da57ac527180d2bbe2938e3c8aff149c2bf40319c5e00c2570cafb00612b7e587803095ab32b40184acf993a00c2168c2d1006105260a480308f5b1eb401845598ab200c255fc52717d91cbe397803095573ac40184aa196d200c2549cdf700612a465778030825f04bc0184a8d9a9200c253bc5271c5529a66938030865b0cb40184a5d9aba00c251fca8d006128c66ff803087b7149c1ed43b1876200c21e9c3d30061280650080309453341c0184a219b8200c250acdd3006127f62938b1293df2e5c01849c394ba00c24c4cb8b0061261e6aa803092fb2b3c01841d983b200c22c2c585006110b6216803084e309c401843f987f200c24bdcaab006125e6549803092e327f401845438a8600c24b4cca9006121b6436803087ab0f54018495f8a4e32e24a6cad50061246e48d803092972f1c0184937981200c248eca91006123fe639803091cf342c01848cd964200c2281c503006122ce67d80308e1f1c3c0184895957e00c2443cc71006121d6634803090a72e6c018483594d200c2418cbd3006120b65f1803090532e34018482795c200c2412caf50061204658180308d571aac018420b841600c2404ca77006107560ea80308a7314e401841d183a200c21e3c3c7006117c62f880308bdb17b401845e58bca00c227dc4fb0061075e0eb80308ca7194c01846598cb200c22b1c5630061157e2af80308acb1594018465b8cb600c22aec55d006115862b080308be7149c2f941db8a4e076a2a2c545006114fe29f80308a7b14f401845418a8200c229dc53b0061200629389888bd317a401847d38a4e270a27fc52709fd13e627c803089e713cc01843cd8a4e0f322fbc5270bed0f2e29383ca8ab7156c018478b8e9a0bba3a9c28f13ce065c6c5446d84ee0e3a15cc42b0fea010e094837a807b06ec27a8dd6801b083c00f8510801702ec15c4003801a000c005803d124d00fe147872a807b1f4c41887530c92010c01e800d000600fc0058e7314f2120c2298a0d08da204453b8655096a))) (q (q (ReplayFast.packedGroup 6 0x259c1d9846301660adc15e8625031a1a0c412456f83ae0a14583835b159d105e3a08b2e881f090c2f0417f882e104c1f241298e7a1d744b68569112204a4499898f0aa2114c20780f903f6250c48a881f0cbe1f3c3e287410fb22cbc2b7868d17b61a440ca818f10e2199c2d1817e881f24cc2a8803e825325b41d9884f1246114c23180b3136e26a43ee875d12da15a40948335059e03e434387ab12de195403588fb050a1b245d785ef16ea2ed4207843d0cf6316a39ec75d12da1cf44b7889512260f1c491473d81f2198c39e875d12da0a3c59782b7031a1d424f5ca47180525b6448896701f2246e1478bc48ebb03e4448896b0b361a74597818d0eba03e4448896b06ae259c413c82512251a766b080f886af065c1a5435589ee0e8a094c28f01f222440fd869d05ae1f6c0e183570e8a259c094818d104e25ac2b4835511f6246c5768378923707ec3ac875b13361f1c15b865f016615446468932904f166c3aecdb70e5d0d5607c81fb051e0b5c3ed83570e8a259c0e182851b7d04a607c889103f60a3c34e82d70fb60d5c4a18915103e2cbc4d4875b0fba04a41aa88fa8bdf17bc2f5841518b51d162d0875286ab03e41aa89230caa10044b7435581f2266c3e2872f12d60a144d487dd03f6197c2a8893312460d544718c530f561a444b785870d923634746840e8e5f07ec517435781f21cbc2cd83571ac22cba1abc28f031a065c4b3874506ae1caa397c1c3051e03e44b5872f12de324c4d482b70e8b03ac427472f851e03e44a18915103e194c39787ad12ce13ac31985a1032e279c39f89a913721d6c3ee85130252155447d8933050a1b24686891a8e5f156c279872e8d3b0a3c448874513360ad40c689e712ce0adc4e387c30d3a25ac3a8c84f017221c42b48d7d1d3d1be632985e90d6d1a760fd8a2f0cbe0d5e279855f0aae2994499435594e203e2094c37906f62b9c04081290dd23384732869085f321c4390816d06ae0d54186805f00b61a740918b4305f21f240d78be08d3b21c402f8e528b0b13cc31f437d805e0b421b8caf105a30a8c15287c8841717a435a41e1937e174207cc96d0962213c10588fb1826082c47d892308a60784168896701f222bc4b683711122383c46485d10f9e26d419481e506f625bc4d983351d0a19541508aab14062bbc17f437183c20b444b38553041623ec2fc884f04c20df4609891312460dfc3ad875d0f8e1c641b885d1194e191446485d303ae150a1bec4b112d90b464b68d4f01f222bc0da896d1b2e0ecc489421d84ba0cfc1be41e58c921a841a1837b0eb61f1c32f89130a962b820f0c96b041623ec427896d01f222bc0f08a4f0546068c18a832b11c621c4168896f12461334464821d12ce13dc0f244cd839e19746a380db12250b460f0892312da19cc07c88af0546114c32a863f09fa353a0f0c96b041623ec427896d01f222bc10483150656238c4388e5d03c2232426682c90c7618dc0f28967043a25bc61982d0899b03e4457820b11f6213c4b6832b10e20c54471896b036a259c10e896f186626cc168c20b12da244c491856d0caa353c34e8696843b19243378c1b0eae1d6c20187c70ea1078607c88af1cba25ac14f8e7905921f240f082d10439078607c88af053e25b4105820912d60b0c0da8d1f1626087461886730cae18fc3e98a770812179c12481e11a81087601a896c841725b407c88af063e38ec104ca070f92347c11040f992da128407c4125911a133403c40f9843a2244092896d041223ec07c8c2b1a9e244c1058cb713d5082e49184531226082c46440f991920a3c42788fb01f225ac6a784b110e202e439589131246153c229820b878e19641058d6281f32324147884f03f60a142c284b110e202e44db8739138e1d344e68913090611f42b68d4f0bba209c3578d570c26238c4b385d30bce13b4295896f193e0f0c1a4866f152a1d9c17880d301f21be2486c43d12191616142858512ce152c2ee8d4e8b0b151c2fc8c450c26353c54585e4841323ec491884f04121f3c3a08bd30cba042c05c8d31056e238c1468679061e0d4c57b8bb31782041a104c453109e07ec2c2896b18560a145bb820910e2238c6988739139a244c6a782710ada19d42d58d5715163a3430989671602174c2768c0f15270efc295458583f6244c5178270830b18b40c282e28a33196c0eb898708ae1612105c8fb0bba25ac1d2828f0a32259c2d780310766082c0c6893312de155c57c8ad08a330a3c0cb85530b2e2ae428c4a8b8aa2152c4998d5712cd27ae4b389498b5e355a2eec5630bb920c60d28d96904f161c2d7875312cd177636782850b561794309421d92da049410e8d4e869f0d3c2ee8b4f0fb50bb627d865b055218fa10ec8fb043a09dc4b583230cea12c443882ed040e3824384818d036223244b3855314c21cb605c884e85db12c4438821d12d6238c0fd82b913361f14517865f147e379a10ec3230d9e16f4735869e824b25b4092821d05da2f4a34bc5e704910bb642780b905da224448985df12ce16d46ab8d4e8bbf07ec2a589eb19650bb613d84b110e20bb418c8d4f095a1284704884f031a06bc0d08a8b0f920cd446f42ed896221c413d85bd0bf2238c1768c311a9e179c309845d8ada243a176c96f1832213a10ec96d024a244c6a788ff1245054e0ec87c8824b) (ReplayFast.packedGroup 6 0xc9c4988803132a238c16888c900ba0c0a0f2c05301e7244c01981b10ad6381c74f405381f221c402988af017203cc07a8967006603e4087896b1d5e244a087c1350e5d03d605c81fb0a96197c39587cf0c4a1d0440c89a281e721c402988af017203e460980330426250c48a881f01e6232416d89b71246244c1a0833f1352114c3ad87dd10120dfc60080d1133201fc5a540f38066075c07988e312f2043c07a81af0f92037c23e895a821f03e4694896f17b22b4449189130a8e1aaa07ac1d70066034407a804510ea07ac13c826b1c6e248a07ac87100a622bc05c80f9182627cc07886250e16266c3ec868b0b0e206407a40f390e2014c45780b91d4e03e2029c375006606b402980f3021e232414f865b03ae1e5464c84fb1ae9043e079805312de00cc0d680f9182633240f2858701eb00c44b340f3806603cc64c835681e7014c4b78033035a21c414f87951932238c60d875712461f9460f84cd12d5014e01981ad00a60d5c14f86570f2a073c07a8b1080a700cc0d6887118260a841888b410cfe02cc72e8203177a0c1419a88c501e60dec13c875904521c54029810e86af03e443888e31d0a04a63348bd5163503d66a386bd0312013c489403381f21a1c09488af109e00cc07a88fb08b20d5c277871d08f60cbc10444ef88b22b84489447b8d0e01cc0354357909e03d447d8129115e0a8422c835701f21a1c23d896f0ca63a2c035447b88b200cc2b18357025222bc23d896709e606d457887ad03d911661ab8129115e03e434380f511f6213c448845912ce16842a58751150625bc334806b11c60a7c1a64459825222bc07a803301f21a1c0da85691afa13bc4b786d708b2161c292895f07660ee4224806f0bee36aa277c0330ad204a445781b506ae213c07a88fb01f21a1c035869d053e26746674459825222bc0da864501f200cc3ae8dac86af213c07a88fb025222bc44880f900661164277896f0ea2259c1ab85691cba032c55481cf1826161c66488c886af03e44488129115e1164277896f0ea2259c019835718da2324379875d8aa224cc3d6863b16591bce277896f01ea23ec1a181c3109e04a44578ad10de61f3c47189b51262385a3a8c6630c8a1d42277c459025222bc42780f511f603e4343889109de1a740358967053e168469a820e8d3b04a4457884f01ea23ec07c8687135e01aa277c0f901ea23ec09488af109e1a1c72e81cf00d5116622c896708f625bc42780f511f603e434381d700d511ee07c88910b421a843218dad0aaa2b844994459825222bc0da882686e3196c64a40f5825222bc07a887101960c7434e820881eb03d407c88910b42259c2c38033025222bc2b48aa906e103d609488af0066213c27782a308b206ac27b875d0f5a24cc2a882850ad22ff46be852101ea070c3828c031192238c379847b12de291c4ad47ad8ace29923aec129115e1e6c019445989de00cc09488af12ce11644b7875d0f37068c0e885630e851d7607c86430cc622443a8c54b0e91116622c89668e3b13ec0e887ac8d3b0a8c0d182c88d1f11ac35d83cb0bd1116601986c909de003c07c810b0d0e248c48984530caa1164259843d083a2624322854b09da1a7438e86bb0d72174c330868f0fb211ac3cd8a928e3b00cc36484cf04ea2b5a34ec6550d920d7c1b1827501c6185c359846e88b319545d7845906be0d8c0714371806604a445781b50ad21e5431d837089df04a44578e5d01f2042c01986871246244c2298a1d08c61a441d983b5075a0e743ee896705a21d3c24584910f8e290451688c901ba192413a865f0a96214c5704033825222bc44880f912d6166c34e8751031a397468f81b508ae259c01988fb09de1f743c98a190e3900ce019887112d603e4448859b0eba213a019c129115e25ac3a881b512ce154c68f82a503661a7407c88910b361a1c44a88fb00662e7c4b74895863a2c9a43ac56512251d464b587510d3a04a445787959cba0b223aec26102b632123a8c0f9025222bc448859b0c760a84168829f11c6232433486491346155c2a989330bde259a2a2c5d30a891a764898129115e003c68f875d0d3a1d442b589668ebb0f3c32285650eb91d464b587510f2a21c234ec75110e225ac3ca869d12cd1e5607c8129115e154c448859b134619a449888e28ea30f3c07c889112d6166c39e89670ea21cc43aec6410c8a191c27d81d110ea15023a8c73d12ce25ac4488553109e1594322875111f6197c130815b141d1d4609488af0c8a154c07c88910b361c14471866913451cf62b5869d89ee29922f7c56b161113be07c868b0cd2238c1508309058d0d5e07c8129115e22440c681b50f2a259a175c56512e106062a584ed1cc505fe2d081970a961b8a094c12911922244489892301f20d5c0bf896b0b361a720bfc92312260d5c4d487dd0e7e26e442780f90bde259c3d5896f167e248c22989130766118c2b6865d058214946ab8cb10c76060427780a51482116417584cf18b601e4027817e8bdf03e44a18915103e16840cb8ab50ade0f1c47d8aa1147225ba1abc4530cba213c07c8943122a207c1ab896b0bde259c2d0819713da0af447180b910e2010447d8a39041e25bc1e38aa08bdf15b4229865d0766118c05982b713b20af414688e3031a395429285b718b6122c23780e101b50d5e07c859b06ae)) (q (ReplayFast.packedGroup 6 0xcc07c80d901ba276c04940f980661f143ec80dd89021eac42c40d9831a00cc0fd865f1226275c2a38481125621043d5815f02ba15c43f18b5710aa26d438b885113a23abc64688390166086408a409380661204489892b10861fbc4248841106e1eac6f983450d3205743f187dd068e1b944da87c701d227445ab885504be214475788388117003c00380ce810f18ec1dd89f10a45017e066816680a709e41358078806703e404388e30cd2014c47d808b12d6244c01989670b261a0c39889230c9209c446440339226022c4b5805f10e2021c471803300a623ec0d8856b109e024c457829101721cac2a78824812700cc0d8854d0f4a331c1be408b810e238c049818d006606b44578acb0e7e26e40d081af0f9204044b3808b00a623ec364805f10e209dc4278483126615b4092812301b2184c30d80790bce10f449180dd1d66316a092ce8d1c422852049c09300da01bc590890e8127022c019809300a623ec364808711c6017c438888d018e22bc091c58701f219a44278ac11a61024e04580930caa248a049c45d0125031e13b831b0715024e045805311f61b24043803304ee0364309861b0bce031c0498c5b121a213a080c08b00a623ec3648087006609dc0d885b90ad22e740c380d90c2629bc20885e718b6024c063c089011e08b410881ea812719f4092408b80be21c404388e30066024c04588af018e0a444b38eaf126625342a8872d0e55031e04588af012617e44b7805f10e203e404388e31286245440f81011192193414b8669018e07941eb410180a623ec01980f3115e024c4b7808711c6017c438805311f603e44a18915103e031c2a585550ade24ca079c2130636047a063c2910c8619a44d1872b15a2167c2c780bd016e1f3c3e287410fb22b2c670899e812725bc02f8871010e238c4b5808b115e024c3f187410571024e07c805f10e2021c47181fb0066269c678858712ce06c4018872d13b2266c3e28a2e811700cc02988fb0636082418d8bf2810f014c47d8033010e22bc0d68704810f014c47d80330616017c063809306a6021c0b9813f027a29b2043c05311f600cc185827706a60e2c153832d174a017c438806f0116021c42780b901e625bc3648aa5101e17cc0568ac481e703e40fd803300a623ec13b86870d421b542f189670a962b446d687cf0b0e1d0466b82328127031c464805f10e2213c05c89b713361f1414781510e56244c491854708a6048c40483c701a204fc4f98173008a024a063c05311f600cc185805f10e209dc07c8915103e04045c7838f109e25bc19a83530e4202e4464807b01e6031c4b5410180a623ec019830b04ee04041c4412380661cbc2a5896b1d5e259a08bc659078e3312080c05f10e200cc02988fb04ee03e4343833506b20d4c390896f0daa03ce464828f01f207ec42780b9136e1cac3a08547122611143f640c78cc607ec4db891f0e7226a43f287dd0d4e1a94670868b026e166202fc03300a623ec13b810b0642031c471805f05f20e2202fc03300be0c8447b89df0202045c37f87c8818f00cc02988fb064203cc063824681d706c42dc85690456094430940c7806603ac0d781a10f92213c02988fb064203cc49788c9052e0cd407c8123018e22bc0c68acb0e72271c328895b08b607ec16b80d10e7e26e43f281b112ce09dc241834b126625ac2b68205045e161c2df85ad156a080462d897b099625ba102c03300b6089c44686130e8e25ba075c0f90246031c45781fb066a014c47d8033064203cc49788c9052e213c13b822b0b0e269c3eb87e3138e1d0416b80eb13b108060fd82970cd236b41eb855303cb152c201412380a623ec019832101e609dc12788f7072503ce019805311f603cc45780cb0a99031e019805311f60c842a6810b17e6031a079c05311f607940798387024503ce14880f903f619a4427803300a623ec1908915103e08044d387d70fc61f743a087c7016a276456580bb031a03cc4b381930dce268c48988050a961414491847d12d623fc3dd8b0b18b612142284201840203cc4b3420181f207ec019805311f609dc1098915103e164c4b586c912de026c4648acf0a9614ca0f2c0f902a702cc753412381f20cd401983210426245440f812300b622341ad896f1192026e148866903f629c475384010fae271c3a687e50135048e14886690fce048a029c053109d04764d186250e5502c613d81e880870a3c0fd865f04a61cac3e187cf138e26d402182d680a700cc07c805303ca259c05881a1035a06bc3e488af040207ec471811d1156120c32f89331246152c44340b180a600cc16d896b04f60b4445781fb03ca259c07c80b1062e238c08e88ab0cbe248c48985470a96114c1e38d9f110e054a058c05300660b6c4b5827b05a222bc1ab843101610806019805f152e1f2208ec8c91d0a3452058c03301f23a7c2d68205045608cc72987c9040e080402d811d08ae28b4471807901a229c405887d711923a144e387f48863014c01982db12d609ec1ab80f9051a279447186691d3e29c42d682050fae08ac3e4874d03e60aac74282ee86af0d5c01942d180660c9c40182d106af017430682290af23a7a16dc1e512ce014c07c80331286245440f8553060622bc19382db132a1c344644303900a1f3c3e287410fb210c216dc7c50fb21f3c4da803301f2) (ReplayFast.packedGroup 6 0xfbc1f683e700d2019c0328429084605444ab8247129e03e4454842702e6187432286470c9230944618453053e13940d5842f128d06ae2298ad509e627aa0b9c12102a2255c123894f084e197c090815112ae091c4a780f911520fbc1f683e700d2019c032842908461f0c3e589cd0e3206ac62b84170c0231242c38173036a292449641ab89c6254c21484230b26154c300415189c6190c14e87e912a5048609084ab02a2251c27189530356151c21385550a96253c496837d0992179430c827304f60b44445895715320a72264c4e7024107ae1be8441078e23fc1d683dc8357048425584c9057213a44ab4151824213444a78427095605cc49684c90766122c07c88a909c6254c22982b908c6093c4ab80cd018a07ac0a8875509ea161c0d5852289a3048426883b30ace2b74273c48b09cd13a6271829d09af2edc56844ab87de0fb41f3806900ce0194321864709ae255a090c12109a1048e0da8d7c82430484091824f0766159c56e843103d504864a384e909da138c1f783ed07ce01a403380650c8a152c090879d0fd60a744ab8527125a11e41e58c2508a612aa293c4e309d219144a3854b09da04843ce87eb053a255c091824f06fa00cc21881eb0bce1aec0488cf689d3138c4a98123049e13a42b0837d006610c40f58b7511fe1794048893f0c221aec323858712ae198c690829c89d3048c12783ef07da0f9c034806700ca13a432086430c8e255c6128c670bd2372c0f544e9925a0fbc1f683e700d2019c0328479184a1964091824f09c6254c21881eb18ce255c3f4829c8247048c2644427882e154c4a344178a9e03e4454819f0aae24b20cfc1b5104903e6271895307de0fb41f3806900ce01940b980f9125a109c0cf85470aa6315c279882515622bc41278431031a06c40d281eb11161d542bb8cd908ae261c3f184171185109e0b9892d01f2138c4a983ef07da0f9c034806700ca161c2c98c57084b15742798ab08247149c454894f09c6254c1f783ed07ce01a40338065084e23d421286310c82196432a854f12ae048c0a88c570b361e944454425929e149c454845307de0fb41f3806900ce01944fa84e90a620f2c322812318ae0ecc127843108c607ac06680c509ea1d5415181ab114a15dc291412389c6254c21484250846048a298c3c709a1139623180cd018a093c218875503d60a8c56a442789c6254c2298427085213944ab86630c861a8c3f587c715a228bc274865908d5149e229817301f224b432c84ef878e11aa272c4e5109113a62a78557078e24b2272c4e50caa13bc27486b5049e10c40f585ed0c8a270451744ef8caa0cd435c84e98cf619f4273c24f03d513960ad823110d5138e092822689c3195415c8c6689bf0df430d44d785723092269c47f044d13460b9892c899b11dc11344c9927e11f442444c789f607440d044c585721ad20e3c64f038d130e32688be89830d2471244b38cc61d2211ec66f047904ce3378132895300e463d43fd87fa397a253c64d1575129610985c6893b19342d2421f8c9a087a23dc6c90a4d11962b48b9881271b3c049445d89ae1b5222dc4d70965116626b86d88897135c36d444989ae1122223c4d70895111626b84d28887135c268403389d200ca0b8c171006505ae0b58032888313040194431893a00ca208c4e50065100e273803287ef111c0194387888600ca1bec44100650d5e271803285f3137c01942db898e00ca168c4c900650b06261803285731314019427989c200ca127c4a50065091e3638032846312a4019422d8da600ca113c4a7006508263618032840b1b2c019416f82de00ca100c6d1006507e620e8caa81271b04366809283d7004c00880090ea90796138898c834319641e38540833f07ec62c8da50f69061e0d8803082e7120c4244151884e10a421186631411048e2c984ed0f3103e607c8033024611fc496412382a213b44a386230c4e13ac21484230766048c4a7854f179a1f2c38c8d590c01048e16087ad0b0e16d40c68c7912a503e60a884ed128e0ac40b9894f01f2159c09140f981f2255c1e5892d08f224fc32a8c8a82e7054427684f10c46189c214842303f6153c0b988f5145e1f3c3e287cb0e821f6438c86050c0209841f783e7056a0adc00d819f0e3e1e8c34685a682e7153c07c895702a213c43138429084a108c0fd86cb10921cbc3e187cf0f9627343a087190a6205cc461835f030e222c302825913262cec4354187921201a440982b5016a065463d417390921cbc3e78741136e02e4254886a81f3054431181fb01f2253c73b8a2e81f3054427680f9128d05460fd8151128e152c0908167939a278a0a8c0f9129e07ec2a78121139a1f0c39741258902212207cc84901f2120c49685690562048e25283b303f22b741e684530952339a090c425085214aa080c5b3144103f629d89370ae62472049c80b00661204049885710b200cc4c6891308a6040441b80fd0766118c55780b30b5e046e27a87a081fb00cc4c6845315be21243f7884310a22d5c3e780fd02b226d43a08a6b150a27dc61d89d1054e197433c83350472280c68b8aef04be0bfc18c88388203024c25888568127024c07c885915be0404428823116ad0406019898d1226114c1d984af0236118c25180b3024239046e48ea71b122a1207cc4810065036623283f68127))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0428c89a08743115c1d0480b834a06dc00a480395961c2c0c786e10af21fa612f825b0991146628c80dc87c7151c4008d23078e1964404846b029a1ed40d0894b04aa01e402783e3158e0e1a3dac4f90f691f9e49c87d5890621523e4c1c301a21d823dac6fb078e2df462147ad88a627823d2c22d1b051e8e22b886c8f4315ac646479986fa18422fec309164902a605483090bf902a664088d4814f02a405345ef836e17ba3cac4f30a3d1dee50789d68ee3031406683fa8e3b024c71640c18182024c6f7420184021c72244c285091208b41c54489845a1222371c5a10dc51d961168a2a86e3075c1b8427d854a33e202cc27d00b208ca371c1970dc51d860fd8b3c8d3b154c3c3434b8126116206cc0d901ba154c2a5885909021a7206ec1fb1b7103661a581fb125220cc2c9858f0b3e036406e47558f9e1f143a0869b8fb2268228cc59f0b1e164c0fd80d98a1a197c3e287d919c2036414a80b70e550d2e0cb85a10d3503761a581fb0a3226a44cd87dd0f8a197c2a5885901ba1a7623e869c8d37358428ccb6705790f4e01a88b885170d4c3cb8af6849715ac53241298cb6075c4c3849b0abe14645148d4708ae092c139805310da0a2a060cdef08b2089a01ac85902521a6c1ba8765006a25dc4d780cd018a1dc4051403582521d844c180c118da00d469640c182521a6c42c80cd018a028c0e7876505860f4c3b08983018221ec0ad8e0f113627f42a58a7304b209840f489810ada1c421e9c69b02521d844c1875506ea0a7c32d83d30ef626cc1d3477b90b21a6c0948761130639e401a80a28ec31d840da8977035a226c2d08d2d031a2164094820f03ae2c7c5a247618252216434d876506ea31b406680c501461d844bb8771968e0bca3b0c1290d36216463680cd018a028c0e780cb10f6056c14f871108fa259432e8b111a8e0cd406d837b13021d642c989cf0f011a6e3b0869b13051d863b889048e3b122438e469b920a2ca434d876113011dd632e835b170a25023b0c22d0ee91a6e094829f10b217e434d889b0b361c4423e8965165a114c32e827112ee200409284ed19960334062877a8d3703cc094c7610d3604a44828765061223b442c8b1d14e21f743e38711090208b44c08a43145e067c4bb469b93061d8434d87648ee30c7c3b247618ec21d943b8831f13051dc63b087710eeb216438884810ee70df421884128ee31d843b2830911da19a418d889b11a626042cd86830816151c2a9855712ee24f43b7c1b5076613cc2904765940e293c69682210ef51d86482812990b204a44c1874b8902089a094c8d30e9623b442c848102521d76118887a82530cdc09488588e97393c1508c9910f6226c3aa874b13051d5618a8d2f1b791d2e4698859163a12043a5875b0f8e197c388847d165a25dc2e8854b0d391d2e46988590902056c58e837f160a2b9c130825f0e961f743e3865f0e2211f434e8b2d0a9625da3a5c83309ca24a42fbcce10bee1a423a4c22d18ed1d1e2b181d711cd1cce2748dd0803f007c00e82bc8e63065c689472d83f6154c68885bf099205e61328a7280370a443e187cf0e9a26d43a082ef06f20dec56589d9016a08d40bc85bf00361b82034c56d00d11c9e19b804281f32bd407c89588e3f1c8417f45158582082a259c64309650a1e0b582db006505ce1be82b902a211ec0b98032846f0a1c11b44138ada0a145ba41c780f6071a1d4c413006508360cc83a90a290506150838b071a25640a0813d0d020bf43828a4f0419130618483590e3912261ad817100050bc614b866f09820bc439384890ede0eaa38ec38b071a05ac4ac47158c8a0cb2058c1ad03ae158c058470b8676328237fc513156a13ac34c46fb8cb21bce1e3848c8dd3190c5a946e5902a185a36dc16b02e201e236cc3d90ba11b5e1a18d148a0f1924283870c8dab1d443a546d387ee00ca26fc56d09bd1b4632a82b90d711b361398618886f0c2c21b838b02e21c82050c1fb1a22142414a87bb01420ada24dc65b09351b2e33186c7972e3012361cd7d1a051aae1d98add049e10c43ea469d8e2225944c081eb88a619641e3846b0ac207aa34cc29f0cb618fa105c65304151a4e32a8d5e8cef12d4277c65908a613ba328c31f05990126024876509a101960328a7a81b3019406c404380ca010a181c065060505f6032817c8c9f019466943d980ca0f6230dc065197d1626032858883eb01940fa460d80ca3002302c06514a917de0328e648bc701944d6426980ca09a20e3c065038d171e0328e008b7f0194627412d80ca04b22d3c0651a2d1696032899882b301940ac459980ca265a2bcc0651ad915c60328bfe8a670194399439980ca0e62298c065182d149e0328a1e89d301943b044e780ca1dd2272c0650dd1138e03286fa89a301943b844c980ca1b92255ca5d03ae2c7c1e4449b83ae280224cc31f1815124e3e18ad0885f2fe4214c01100260024088442389a6108c33a8677180618cc349851c884f042c06744238cea19dc2568011002600242b587728843124c21044178932126c31f43ef8ad231d21f6c65507cf0ae4235429d9ab6211a0d5c1b5146d05ce0b5807882a30e1c0b88032824b0a7c0d181cf1622351c1ad8959009e079a090c36301f30b4435d406986fa0f72033c659078e23fc24683ac80cb049427189530242) (ReplayFast.packedGroup 6 0xca429c23110b521262a9854f033e224a413cb1b10711de62f686be8ccb0a8c70845d588622fba244c6650cce13420f1c29b03c50a2e30187790c0109361be803283570c7c61a40f9845a0e341c5816b04e903d638482a711ee0934145404181ea010443e829f107203e43ba8eb681f3010443e80f511862224141804f01f2224c0d5885281f303d4141806f008221f42ea831f11320c244408669053e03e41968839090211f4424884f111e226c44b84530cba122207cc0f5008221f414f835f06a60d6c44d88810cde03e418f838511322b64229865d118622243af8b2d046e224c44b848996562d6c3eb40f991da010607c80410b0a226c07a8353110219bc19a81fb0ebe1b1c44b882709111d7e0eb85650ebd01060208875113122fe2b383b3095a128456e8bee8b0b230c44440418082161441c88bf01ea0dd451e88971072161c435c481105308b426f481588a621aa2c2c0410b0a151c40a8881134e1f8c3a08acb031a225c07a8375147a20e40f4848103a6213a40ac89701ea0dd451e8839090211f4427888f0cba0d92244c0f510e212222c2c0f9113607ec6d645818d96176460e81391029010607c889b03f616043e787410082226433187c50fb2161240ac6030c0208e43bcc0850b31161634688988577196c0eb82ba8b03197c51785530cb6075c44982bb94520b8a020c0f9102a089c15d889b008220a42c0818d03f6243c48987790776161431d8523122b12842e0458583f61612489c2ab0b0b18fc2c284eb0a9e176451787c3139a3194296490f85522efa2c0c58110531974266888e8b03010456585811101205607c88151135160615380f5061e0bfc11384ad09422fbc2c0863f0577114c15d48159072205432e8eb6902b20e4449855315a21f0c4e68815054e220469884b110b5010631b862b0082108c449855315a21f0c4e68815865a395c17140418c5618dc07a81fb102a20e419682e31102153c2ec872f038601043e187cf10b627343a080b914ce14b207cc0f506be20a444b80f9121e18dc339881517d1243e07a883906be243623e8481111e0814368481591320cb4455872e81f3205431b83ff105203d41af887119fa0cb410280f910912056438865701ea0d7c15882050d720b44256890d12b22052486c65701ea0d7c10286b905a2195c1af8365121325644244829905203d439a8895912a2fba47ac63302911cd6364867b0e692256438824e9053195c07a835f0d9219f435c82c109960aea3b3c4ad17dd1c8e276852d078a08fc1bc46df83862f240eb45e184761782295c67f110d0d3612388288477090c11d837881eb22544498839069a120c444847d111e12040fd8231044e216c44c8781112e03d40f5424189da152c241847d03f6197c52287c30f9e066c0c989cd0e8202d436f87670e460f0c295852f0482072a44ac83911ea0a9c240847d111e114c32e889491f702d4254829319e9103615a8d1317620a4c14a801f081923d641c874b069a226424184811112220447a88931d6e054e1d9845302a6118a47ac88903f622143fb8303112e22ac32f854b08fa07ac44748ed8baa21f2471c6351193114c22b862f053e2c3c1648a1b074d230e2418838869b20e41a688bf890622221a6c8750699131e2b284c6915f0cf4353488b8a961a9a1a6c883107221f414f88990baa22bc2408b2d112622fc06680c50586028c0e7834d08fa226c44786430cba1e046a3888a917f0a7c5968c6d162606342318431074a0eb445f8645157d22fe32d8298915f21f42ea8839065e22a624082308bab293c2ea8c34912b10c472a824f17dd22461be819f079a377a445c0db112d221e12386f890eb089c438c481107121ae1e3880910d627d214cc4f9053121ae0a684448bab281c06687788b8316bc2e041f58cca17545054057817220e202ac05700aa0a5c0fa48538ad607c2424c2051091077e0ef88d8909f08b4424c6db0721209e1ad8385046d1bbe31e862f08ae114c37782e4903f0e241c5845d0db507062b58bb91c0e10c446e8c8c827f0c8c6a84051854e0c2c64a800f8f2e2032002c2e107221bbc0b8813f000a003c0e081e701b6014240ac391071605bc198458389fa160c31f475f86ba0d6c4ac8b548e6330bc43c46a78ebe0dea0cec67f06ce0a9c17f8301144a1cc2096c291067a19bc32187c30f9e1d343f289b502b21a9c11e812c821b1f3c3a089b50f861d340ce8815021a276240ac66f067a30f2135c26b1b4d1cc62bf8814803b065c32285df148a0074322865f0f8a29443e78741032e177c4f38731156a027c6ea48158cae1afc52c867b04210aee23b888e83ef0a4415d41f583ee07d2383c48b08850fb6023886087c711e4637421b88f21e7a00cc01912fe05ee563822680332b1c00c412f88a60fb200cc019046221da00cc85503f6248441580b902b61c1c1f187cf0f8a26d43a086f10fb22c6c1bf8e6d016a0af415b8335119e05ec1468625025e1a2c0688819043603c400c86dc87c7197c23e848312c224e42298659078e0f8c46c896903be2092383c10b10aa0ac407a89730e0e26a43ee848308fa24e44b084310766114c231824f0d2223742c38ada8e0f215407a89730172042c15882bd031a1c1c2a889390862092c3d084f5049e2372383c0b903f61c1a409c1950bc514660fd865f0f9e)) (q (ReplayFast.packedGroup 6 0x2ac16348398c8a26ea413c5691bf520561278dc28ff70a3c20047c98b3631e20d4c1a900811d3e009800900220e7a2fbc2050cfa0b043a745ef89f60e8a2a0c7c90a8110160d8804087f70fec202845a89cb166c30144ab86f2097c27285f6889f0a1c41d42eb852e0d2455e42878902089c24188a708fa22b424083d911420a1c45c8205027619ec33e824f0f6d0a1e45b847d115a114c24188a70902190c331828711620ecc218824f0f561edc3eb84f50fca15ac6ab82eb15ba161c34188b4850f22dc1ec88a108fa22b424188a70902113c25585ef116a08b41be828704ea2e7c2c388288bdf198c54344ab890211f44568483114e113c45b86630c8607ac6f288b4886f10dc02043d989020f64118885c889f152c40a43d987b222e445b847d115a114c2408431049e1eac3db87e3136a2c6c60d8343113e227415386810956197445288b087b322dc23e88ad08a6120c453848111461fec32a82b913ea113c322823110ba10c412787b7094e22d4517878107b222c444e8d5f09ea17bc59b481583d6154c45a44ab916e198c3218483114e11f445684811146056c3c088b506fa07ac2b6854b1506197c53986a70b0e163c2cf87c30f8a09641a387e50fb2185467085d309d2309c351442d8956075c21640fd89e603f23fbc2d112111dde33f83590d6d09fe13f804086170c2c0204773972201023b3c15f19091d3e0a88b9a89b7136c08a45af949e16ba387c3230081060e0c188790cd221cc59587098fba1bf63e389d6830721cc1ba89d70f9e1d040c1868f986e0c8c42e89ed0081060e439818310ba38ec2d7ca071c3e08843c2418393ae1f3c3a087c30fca060c43d86c50ce627b424cc0410e0207720c1c18310be2ba44378349052e1924606849d0ba620dc4eb87c3138e0b540e185430403120c434418386ea060c42e8e3b093230dc5038e1e830720dc4eb87cf0e8227b402083230902080209ecd3115c503d610082a706a619e43848af70f2e1a3c09e81830b5e13d407a8d5713211a3e33c870906e20804577841e882f02e465940f586a60a9c33c8af701ea19745d98bc1082e041a20fc2a7131a114c737413f86160c8c475413d84ee06c409f841f054e0d4c57b80f51c122e541c4813d0022041a106c47908fe13b43228555079e1ddc3e187cf0f8a27343a08a510076083453986a704c2097c24183cb0dfa0cd441e884d10aa0d0c22988590caa0ae4123868e8dfb0cd4421884d0cba114c4fa82b90dfa216441d8531032e380a37ec29f16221ebc30f420d8aaa083225bc4b719791bee1218e0c839708fc0e546658cae1954463459d9166194c2f48563178e25643094449832a0ad204ac095089116162c288f28b1b06d457d45718902211a25cc1a50e7910d62408850885717641e1876b0ed210ac5568603010a10d427283510ae110ae2c6859d097232f426840f581ea0d4c153842a8b8319d46a945858906210225dc681055a262a249c63309f21a7c6cc85ca82af2d6424941458a9e1f944e385d90c921b1c3128cc105ae0514354413b85721b440a8888c81ab055c1a880d480831614020889710e204ec4418399845a1dca0a0c37d0862159c5ba405786120502020c8390902010411388988083015c43e88490732010443f84bb1136198c2058593165a224a25dc4bb10710e6631e8398897704ec44184bb0902081225dc8710276220c25d888d02a20ae456c44bb897619f433d889489772b6443886d087331994076c3b5019a118a02bc585008221fc147864901da226402b83b3095a0e6432f87cf0e82128415a85c117de063463143998766151c40a882680af03b444c85850732226c09d88831126015c2a585530e1e225a02bc05701db0e6444d804110fe192434386fb11261bf432f87c50fb203b444b8839090211f425d888e8dfb21c43a746fb8732226c020887f051e04ec44186fb031a0ad44d48c530fba29c437e88808df70e6444d804110fe04ec44186fb01663a9c4db888118a61bf61ac890d10711bee3d08584873304ec441839911321bf437d88890aae154444b85dd09421d9a37dc6a1102a089c23b888f0df61fda413c915123920562a7854b112e22fc44947f78cb2205237ec39900af2264020887f0962015c42d43998a120e64449804110fe0a3c09d88830a8e230c44486fd0a9e225c51e883910d6010443f828f0732224c2a388c311121bf441c83b30a9e225c56e85b717de120421846fd89e62094558818d0b0e2b9415a43998d0e1a841cc888f0a12152c2aa874f0cb2222437d88148a132f6456843998cc61a1c020887f051e19243fb84770e9e2b446d687cf0f8a163c2cf8741056a066c0c9850907321bf23a7c5010276220c2a98555112e2224116828506fa137c3a784128bab114c32c8b5889c3290c2c985530f8a268c5288cdc827704ec4388230827721c4461888915b21fdc020887f0276224c43a8899110a216c36c88970c9207ac2a5865f0f9e26d425d889b0686209a25dc4a7049e175209dc58510e204ec42944a7848e138209dc3b310e204ec1278bef15b604ec438824f17de21d444c804110fe192444287f70b0e16a434888970fc60f643a0865f145e2124412887d031a2cba09dc8710861035606a84a7097604ea2e3c5d10f9e1d044da85c71c6a371c1a085a680af015c01f40918122) (ReplayFast.packedGroup 6 0x89c01288f112922aba012c10d108203d441f822710a2048c42c866f09a6211c02c835b1622079401281c303a625143df804d076a00b442a82850d9e15b41c881f10dde35aa016cbcb131a1e742298e370fd62d92012c35b1622325c17182e1107618f415587bf009a0ed40128855131a05642318e37008200b41354025850a15b4012405989a6211c08688410506013c02c81d70aca07ba02cc10d1082048c269884702862154027828300da03d441f88590cde089c4288073131a14dc3c787b102ee161c2cb804106460624250844514821efc0d7805882ef17642a98ab50c02063426c81e70d46281436f41438d9e08dc2b74123844e23c4086884102860c7c41d8851064601041af80f5107e089c091885502b32c444c6827108a62f040fb87bf016636ba091c735155d03d618780f4821b01cc00e8859021a20ec0ac883f06ce05dc42a812310a2290c2a987cf0f8a1d04528878700820c645d28aae824721c40bb885502b220fc113807302be048c539825904c201040d88e09155d05de00e885902b220fc1b3867302ed03a6074870b0af20974264415990e2043441d8291003a2164339822700e61fbc421815f0246197c53986a70e561f0c3e787cd066a08e419d80bd016e27344da87410f122b2c401815910aa05de36086b7094212b42f38dc882b30104113815f003a216433987ef108609942d388510dba28fc27881770a5a174c2ff86bf096a1372091c01d10b219cc09188550a9e155c2a981d7108e214441287a3130d048e2a3801d10b219cc360815910a2048c2a588470a0622cc5e786bc82b3007442c86c10ce60dd42da8158821b0a7c00e8859044e01cc7078cfd0082085441b815f021a0b244d78c3910a22a0403c815d10aa1b0413981230416211c19a888b14290576130855314e50436113801d10b2383c0208215106e0a040af80730586057442a826114e626342a7810d0f5d0576360815d04150a0661a8235949e1eba10ac32b0bae30d20aec36f0d82036c0ae420b853e0cb41728cfd0ce6089c35b86b9029a082c2f38215182a110c16489af0fa6108210ac6730d6e089c14f8cfd065a0b9435c814d0416179c03c8b1109962f042348dc9187218fc2dd89c509fd082e33986b90d6e17cc2048c5508a6110a0ecc01d108106ee3af82ba834b0ae404886d0824f0a5c19b866910960dec0b28081034a0bbc09382350b4906963a687d714e10576091884682b31a5c55741238cae05641e783cb079e048c4fa870282b323d4105812388f211fc15c884c80e719040fd86430c8a191c41d8859109a0a7c09188550bd201cc42b86c11b96114c2ac8ddc828b0a04020407382462154323884d0c86216432281450c6601cc06fc2470572082a039c64503f620ec323884d02462154343864310b201cc0a284fb11e2114c40481eb01be03b41fd41458c862164322812302922152096c1bb0081048e09181fb10760a7c323884d0c862164322812d10ae19cc5c6412d825a190c42c864503f620ec323884d053e048c5c686b106ce20fc19a861d0c42075c24d8b1f10a230e45958c6d0fae1ebc3a68b19031504b60fd883b053e1c52091c64509f618cc0fd883b053e190409187bf074e39e2091c1fb10760a7c323884d0c8a037c534410d8a8e20d40ec85e9078e2c52045c10d02590076045801d044d01a633a8aae803b022c557847f108e01a441d808b028a21540ae87ef108616ac6ab88510a962d5c00e815900821c7441f40698116051442a815d0c8606941d280690962114c41b8463095a089c55787af17d620c4428854b0cbe26fc09141a582ba051442a808b155e16ac113847f108e355c428854b131a12c441b815f095a2fac3218a450cbe06343e789b502461ebc636883d06861a9a091c453054613f431f865d107a0d0c61d403d807a0102045c857028a21540ae86a106ea107c4288123107a069403484530cba118c04587af05e6293a045c8570cc6107c428815d028a2154091883d034a01a434687e3136a114c23180b30cba15a456e846506ea20ec10a85b71b9210c4251848f1d4e20dc199808b107e30ec59c83350d2906962b483b307760ee44238703079611fc32e89f5141a110406f8dc90f7e06946be42158ad2149469b8463031a02cc5d54123828a215420f88510cc6057432187ef10860d0c091883b0086085472141238ad206d4091848d0b0e16dc4d18dc90aa211544238d670e7a1eba246c52514de0ecc60187030796123220fc15d0a961422034c703079a26340344145828a05744a88856828b05742a78145107e0cf426b8c0c87a3190c3634145828a17e40ae86a106ea19e41e8885110ea20f443e822708b2107c354869e90fb0c5418c883b177601021e8c5f907a105162fc866310ae051442883d187a2089a0a2c145107a05742a78ad10f961c6433188570cde20fc2ec85f90d420dd46538041044e116420f8b910d5315d4557414582ba153c56887c30fca271c31285d90c860d0c0a282d70d52119c42648758c860d0c36345c188a6115c1d083c910da1cf21e8c8550b82215c0ae847f0bb2153c42383d1076615ac02081b10a4a161c5cf45c18d420dd422c85c108fe211c7388aae8b8317045574871896220da2dcc5b90081219e433863e90d727e4020485b88ee21ba429c2611546274441b4849858a))) (q (q (ReplayFast.packedGroup 6 0x406080804080bf017c02043ef87de01020a3c1470081014e029804081d703ac02040c7818e01020c3c187008116b64be80408b4f2a9c02045a397e601022c8ca31008116264bc80408af31c0402043f987f20102236c46d008114d610985348ab3084c75043bd84260ef20c4c189008101ae109806a857f0afc020454d9a4a01022a2cb6900811506703804088cb119402045379d5e0102281cdef008113fe51f804089fb277402044fb9bd60102252c4a5008113c6707804089b336c402044d797720102262c94d008112de2a68040891f1db4020448d96460102234cd6f008111565de804088771ff4020410584260412215ccc70081107e610804087f731dc02043bb91be01021c1cbd1008109b6136804086b72eb40204333971e0102198c21316bd0cbe5a08040865729fc0204329951e0102193ca3b0081016e02d80408447088c02040638426018a103c20700810c8e10985cc844b089402043218b66010218dc5b100810c6610985ce862f084c2e5405d80ba0102101c203008109de13b8040845f08bc02043118b8a0102115c22b008108ce119804085e7084c19742ef84260cc2170c5ad00810b0e2de80408577170c02042a986320102140c311008106be0d78040837306e4020427b84f601020d6c1ad008109ae190804084cb0c5c02041b1864e01020c5c31b008105ee109833281e71954262401590aa0054079817b12020dc4467826b10ee062c45a80b9007e26dc241847d0a8e1ce449c8961138e0f1c32c845310121ed42a0418b82f606c4480417b82f625fc42a80f3002a09ac43b83750032056c45a82a104ca233c19681c71932062c19a82f513020104094866316d62752132c855003222d40bd897f04d621dc0798015059e09744c0834316361d5c241847d0fca24e44b086770dd109763298aab00d5071e1b3832c81e703cc42a41ab8b4639d424440f381e625fc0d588010a12071a11bc13515a1071e00a81c7116a00644808481130219fc10283590501071e0d5880101e625fc32280150cbe1f143ec818b062201045b586908363097400a41ab802a09ac43b81b1054206ac0ad81c6836308dc02081b104d612040e089a4846f09ac43b88b50172005411b863b051a2e2c395854715e108de079897f04d621dc45a80b90902099419a82a9130208dc45a8019120209ac241847d127225842b5865d0eea114c5e0804b019e359a154c0191202005433f820505031b4476042658032240413588770902005413289810cfe0a041028359119e1b445fa896084cb03cc4bf826b10ee20ac49080b90c8a099432f872b1b5a1f3c3e282950526168c2c887410fb20af4670881284cb006448080f312fe09ac43b80b90a8e154449c82650f561f8c3a082bd031a11f46ad877512c109961358877017208de6a688ce8357005415081ab038f17f448041ab836a03cc4bf8645002a06ac7268a33135e233c035898119920d0c2c386a70a8e154429283b3127106ae0da82ba834f069c0204185866a071c39040f389022e0200acac7046e233c16180f30c7a0aa415587d5002a36bc49c40f3830a08dc46780f3065a1d7c3f340f3830a08dc46782c310aa09ac43b87d5127203cc45a80b905c2151c1328d67191a115c40540f38faa24e40c28237119e0b0c0d580f3165a2c4c4bf804112e609945b58e3e858721544d280b3046e233c47482c3053e22d41138ea712fd0b8664888e88587061411b88cf05022604474885504d621dc113897f0f561f8c3a08d31116a3934092865d1d8108de0c288e9058622d411b818b12fe0c6c02082e105de25cc42a86d513020bcc1278c7f02763b02179c185058622d411b897f03160c6c02082ef11d219a4691897f16d6102a177c2c3116a163416188b5036a393439e87e685c3061416188b503160c6c02088e9046e25fc102898110aa1b544b981b50b1a0aec72642c384d621dc1c18855058626040c28205090611f449c89610276093c63f42c391d20a5c1358877056e1ce43f289c7069211d454a8bf501a22584229848312722024395852909390a06102835f19fa1fdc5b842659a4620043af832c830b2b1c4808019116a06140c5ca4f140e393413241859202006445a826b10ee23a4415885502b60b0c1098329035a25fc3348127119e0a7c63680cd018a39340e78185031607cc11181e90a8e0a0419a833d1622195c4c0428182b62c6c35387570c421e2a0c2c019116a0a7c0c284f70bde0cd43228280858709ac113832e85771cf44d2428190021a9a135c8a910a9099e45a80191201099670982cc84bb1c141848a071c2508de71d831f140e3934709865083ff326402041c983fe0102032c54b03f6197c3e287d90d22152c0fd865f0f8a1f6423f8481046e1d8c0cd8193051e1f0c4e38aff0f9e1d044e684770b26167c42180bf0a1201940f18769014207241e186670e6620e211bc28f03f6152c32f87c3138e2bfc114c7c514a21f3c3a0840c842b08a4020420b8cd6317a0fbc4530caa0ae423740d7906e035c43741f18e9201020f7c9550081079632b802482ef009432e898c82b313b42ec864d0f861f2c4e687e50e3233342ed84b7078610ac3b587690e6e162430086030876099a0a1c83b02470c7c71d8a070f5e30e4328410d938e1f9423a86a50386151202cc701155d00b61948040804b) (ReplayFast.packedGroup 6 0x21ec00d885d0146275c3e187e503fe218460f83ef10ed006e43d886310ca1fcc4eb801b01822182094c105016604a443140cf820a02cc0418863019e04a627a84f7014621744eb87c51b2a0dca067c0b3037a04a442e89d70f9e1d044ec886116f6115c06741298cae04b4051829f0b4e10ec6ec863e820b04140418405106e12040e082008183275c3e287d9010621ec06087ab10f10416041801710c6123c4d7886110be04142a7890b10f21cc419484fb05760f4c3c2863b037904164d7885f091e21843f98877024e15a439884fc81072b3411388790106217400b89d70f8a1f6407b88770f5602363e287d910f603a4123808d025e0f2c1be81a5028103de322854f189903a6330868c811b21bc4488164811721a41e5812f0b95020e56682b1010621dc113817b10c6275c3e78741136a21943f980e901160de419a88371c3a05842df853115ce0ce404640e98562020c43b822702f6218c4eb87cf0e8226d443287f306f61dec07487e91c3a20da074c33506760d041a3808d90c2217c43d82470cae14d2045c863044e21e44eb87c50fb21f3c4da88650fe60ddc0458155106d022e12d84aa8107005c43189d70f9e26d4322854f189a21e44298226802f218c43287f3011a21744eb87cf0f9626d438c808b01d2005c0c68195031e065c43980310abe13cc412858715e221a43c280990dc203dc13089850aae1dec30386030256020c12184c881ef023442e80e90116005c0cb887309e6157c5788785031a00c44eb887718821b0c43c817b11560414430401790ba175c4eb87cf0e8221943f982b5057a0a34149829501ee21e411381dd09020ec405f8017074103de3aa89d681d3023442e89d70f9e1d040748acb10c203dc43c81290832089c0ee810108b103de046885d13ae1f3c3a080e90d361f12074c18d01d203dc4398825038e2bca07bc14910f603a407b808d10ba275c3e287d90aa621dc0f0869110f1078633982c2829303a407b8863011a21744eb87c50fb221943f9801b10c22b0c43c825d025221cc2a9887681ef151c0c685870a1a1e5443940e9831a0c5431d80e910f20edc17a885f10e6142407b887b029221da074c3150c6e218c046885d13ae1f3c3a089b510ca1fcc27f887303c2217c1538861003621ec1618877044e03a4688834b816a20da0f0c08d10ba218c43287f30e4e21840f084190696089a20cc5790ee507863f988650e4e078443043158832217c2eb8863011a217443287f3076e0c5424643b7811a217443189d70f9e1d044db818d0f8a1f643e189c703f621943f982f5008621cc19f8193076e103a20cc18d03ae106443b856304f607a220cc18d10c6023442e82f510e6175c4eb87cf0e8226d443287f301ee21e418a886110e202d46148dc50e590ede3928d11039a078a18ac879094a0ec40ee40f781ee275a17ac08b011a21744eb87c50fb207ec279855f030e13fc2a08af109ae161c43c82e9074236b434589a710f61984430865310cd0976046885d0182078608081dc838f16e4466408b8116173a0b2c47910d1022e2638ad28037022c337833d003504a634383f906e502c62db85890147031406680a30f5d023643185af03c20c5443c808d13ae2f6443d825d106d023643185af03c20c5443c82a102ca02c443b85630cb6071c19681d710f60bd44de8129119218fc583808d10e613ac434818d0aaa127a0f0c8630b5e0594058887710c20bcc34381e110be196c3a38372844b114c40441e18c920cdc14b89d70f86271c16b80d1106e035c2298809040102c643b87f30e6202c4140885f024e21820b2c5af044a21cc0b2859303c20a044308709134d07860b286870bfe16bc17983b710be19246264165844a21cc43185af10f21cc418a826110c2059442f829f065a0cd437e875b06f105960f08164844b218c2d781b5044a21e43988dbd08460984430812910be05944df89d6844b06d42af87950bfe16bc34384190502089443088111216075c42f4419836a157c27985210f2a10642fc85af05e60c8c150860f08be175c72a45ff8a8e154c2ab88730ede21a21dbc5af062a21e40ff859b0542071c196887b05ea2d4409487dd10e61e4c2a983b68be70d6433f82050db61ae42f983328bfb0d6410285348be70b4413645e18df227bc33e82e88baf19642e7cae910dd0b0e04982c30b3910b60dd842c8a5b09ec26f448d8e4e218220fc0a90b5d07be161802d0d3e18dc20f41a9835207ba1e9c2a5018a123209bc1370979036606c83d2804f009c06745198cb61d1a06cc4810e2203642b386aa81b312041138983090225dc06c875c89130dd414788bb16f2249a144c72102e20a22207c68d1aee12221e2cb630c2902060fd854b0cbe1f3c4da84ed06f21a9c1e280811a1d072e20781cb0a59027e0fd854b0cbe1f143ec876309da1f0c4e6803b0f9e1d044da817f04a6291415e82b5072a007c149809f108a14643d480bf0bc21c8c47d852c8b9b21a42e5c47910dd17162b48d7c876f196c14f88c905da1bfc1d383b68b870a040c588d48b7b03340628684837303340dc88d68af30c840ee40598cea15e2020c0590081124e41380408427084c249413f827e0102028c0510081001610980048383070402045b7946601022d9c6e5008106f60de80408183030402045b18e3a0102058c0b10081)) (q (ReplayFast.packedGroup 6 0x2a7c43d4027810e21dc00b80830306218443989d70f8a29440138371054e03d46a5879704ee0c2c0e9881f153a02b40ce4027810e21dc00b808303062184158887313ae1f3c3a0885f018218f415782f7055a0bec3c28e9d04ee06bc10a80270056118a060c85f010e21dc00b8083030621840fd887313ae1f1452880cf0c56175c6a5830b05fe0724240808710ee005c041818310c209dc439855313ae1f0c4e684ed0bb61f2c38c83750fe6089c36d88790182164c43d86cb0bb20d4414540cf93fe021c43b808310e6275c3e28a510f9e1d04240869d010e21dc00b8083030621841858ae910de114c2378497144a093c1dd408d869e1664303408793ae021c43d808d17b2033a046c08d10c2021c43d808310e6275c3e287d9002e0c3c1858a5f10f10236041887313ae1f3c3a0801706ea023443c868f019f005c43c86cf019e1a7c2d58372819f21e433a8372811b275c3e787410f8a1f640418873010e21ec044885d14be06b44eb87cf0e821f143ec808310e6021c43d808910ba19bc3e1874d002e1a2c52f858704fe3174215822b10be07cc17540899596269c2868508810f021c42d8655002e1b24044808d0c8a033c06b8869174203a4174843d082503a632a8ba6811b022400b82850caa1b242f485631b96023420a81d70bc2217c32480d793ae1f0c4e38017066a0d641af886118a2217a067c47f010d022632a845301a211bc00b86c90caa03440448ba1050a132c26782e901ae033c2f485630829035e2b683ad087a2adc1f2804f00f1033e32a80d1019d022600b82850caa1b244eb87c3138e0cd41ac888d06be218442f82970c920b540e187ad09961acc044808d019f0f2c506408d802e0a142b1841511ce0ba2044c56d05a5021e4eb87c3138e005c044885f0c92021c19a835910c20a5c16b80d103ee035a043c837010e0ae474a408b8d920df42094087802e1b24041887313ae1f0c4e6847b0d761b6c2e985e91072021c437824d0781022600b80890cae0d7c4278d8f19f902261428016810f04bc0b983ca8107020c43c81dd010621e4043894910d1021e04184d310f1020e00b8acd0116021c0418877045a09fc2dc840501d60222041c9d70f8a1f64046808281830814199408d810e022c06780c1159a005c046858701d2101413b822b03921b6c199846d10f60cd436540e9811a161c06785f9010e022c0608acd0d0e005c102887b0d960cd420282770456072440f408d819e153c04380c1159a275c3e587190f861f9400b83750fe6023410280e8811b033c2a780870182275c3e587190f861f9400b83750fe60234074c87b0cc61602046cacd002e19fc1ac86d10b9d021e4eb87c50fb21a444eb87c50fb21f3c3a088650fe6166c43b808710ba02343468ab3089206aa054c22d051203e2046c9d70f9e1d041a540878116033c56689d7011a198c0438b248117275c3e287d9002e0dd40458a710151022e0678acd020a21ec07483b3011503a64eb801702520c2c074412993ae1f143ec869113ae1f143ec885d0f9e1d042c3859b10ee2acc5c382b4810f275c3e287d905460a943c281bf010d033e067887b020b2f644eb40cf959a005c2eb80cf020a21843348bd713ad041610285fd0cfe0f542f940cf93ae033c33f80e991562182067cacd002e08142eb83d5019e0d7c4e186b90582093c17440cf819e2b3400b85d70d0e275c3e287d910be0a3c07485f310c2269c2c3818681d3275c3e78741056a06341588017040a13cc17783590abe00c429589ef0a420ee419140cf959a005c10289d70f8a1f641ba885d18ba02a407489a700e2161c2ce88768183275c3e287d903f61914323864910ba13cc437885f08a603a434c408984ee08cc2328569083621ac28f80890d920f1200dc183083d005e5668017003621cc4eb87c50fb2272404fc22710f1020622680a2802f02044eb87c50fb2030443c80170502020e5388860802f020404180c110f2006c439809f0b2621dc2c38081002e152c431890b10c206b413d832f034e028a04fc08110c6030443c89d70f8a1f64158801b10e6005c43287f3041e269c0c68861065e20dc05181750406027c43d867f1042115442f8335118a01ec30d409f818221e428589d68107047c42f4081803621cc00b84ed0a961914431886510ba275c3e187cf0f8a27343a087d9019e020c3b1809f081e33846bb872509ce13a439b87a70f562acc34882b50b26064c04080650395027e4eb87c50fb2033c348885d019e041400d887310c6275c3e287d90ec61f0c4e6801710ca161c2c9859f10ee139c3d5868d0e6e21ec04f86610102091c19a86d10a5a1732082c9d70f8a1f6467040cf90f203065668226810720dc00b801b10e6152c01f886513ae1f3c3a082bd0e5618943f98a830a1e090200dc0170c8a020c08280b30036161c2dc82bb10ee21e42a780c1023a2172060c08300360aec43c858713ae1f143ec89a703fe218200dc0830036218406081ff10b90306060885f13ae1f3c3a08b7f0209006e00d88630182217c4eb87cf0e821f0c4e381050166020c00b8645052e0cdc16b8405019e276442e40cf819a028c06b85a7054613dc21d8dd90caa18fa00dc0c110be275c3e18083002e191443d812900362ba442e886f025a114c29181ff07661fc443040c1820a020c4318017019e) (ReplayFast.packedGroup 6 0x1a941a283470a6216fc1bf807f00fa007e0dc819b0176007c01041b9851e0a4c37b8a4d0a2e0acc07841ab847612fa0d4c1fb1b75069e0fd850d0cbe1f143ec85870906008c0cb852d048e06963d58034833b07ec1ca891109c224840f5837d02fe152c32f87c30f8a2734528827b0ada0e5c544839a831f22a400b4185857200d20c1c1fb0bf2197c39781051a460ae427741738c6e2cca0b7c4b1002d025604a861082cb166c6c341618fba38a20abc4211481052e5fd871b12fd052633b895c8277128c00b40a9861202a2099c32704ee084410a410d8c5e18e4337810c81e70d2454a8475026608f424e821f08ce14a417840e3908e008e240870308a6052c3a5893b086208c45b98017027623cc011803501c6113c05c8ea70f56365446d87e30f8a1a043a089b7056e2304146865d0291038e0a5848108622dcc07184f5027623cc3a5893b036a16342e28461127214840a0855e81c71d2c49d813b11e6008c01a870301c61964394850881c7038c09d88f3004600d42408231002e052c2188b730e9624ec381845302ae1eac14c87e30e8204f4227861f0b7a068c0794157926a1d2c49d813b11e6008c01a8643090208c400b870307961ca44fa84b505b60d5c13c8155089e050449c81f104ea297c1c887d7066a33420aac0b9046d038e09d88f3090208c43a5870308a605541e589f508e2288c16d835704f2038c14f82a707220e34177826c82ab18dc146863b0e9624ec09d88f3004600d432184810e06114c3d587d70fc61d0408e844f0d320a8448b87f111b504ee240814b08622dcc3818453027600d432a82b9025e278433d83cb09f21de4071863e82771204381874b1276052c2188b730462005c0ab87ab02aa1f7446087c70cba04ea0abc45302ae00d43d581550fc623044da865d1836236c1538e5482af114c32a82b9025e278433d86930796038c3bc415586861eac4e98b1a829712041274149914a04ee56887290e8e348a09cc3490985047609582b681e707442c140e382960b7405780e28047120c24082050046047409783cb01e610c41278b7281e719ec2f680f2823b120401182b90caa04e42fb86350cf611ac045c24f0e9d008e045844f08fa008c47084810462089c00b8ebb12c5022e240847d023a022c090c22712c5047623e870309020814218824f044e31bc4b189ef0282055a045c47d00462384334870309020814446835f02a22e4c160808b12c20504096819f12b9008e240820508fa0d6433f86d10e0604ec2278023023a048425d843102a90476240847d040a19fc1ac86d10276113c113896317460c2c186801701720524329843102390526102867f06b21b44381822712c604ec5d1844f0eee1ae42fb82d10292257408e85e90bda1564212411d82c2166c2a7811c82c31c0c0abc08b12c1052665981970f02168439f8961137209d455a80d48047081433f83590da218c431e82ad055e1ae42fb879f076a118c12782f9004631bc1ef83cd13dd04861138963040a203c40b81570c5e194c33281610e8a0cc44ae8121029105860e486db08d9055e102877704a20cc42f94155849e004a0a0c2b112a205020a4ca351acd050601a844f090205042298655025e0f2c09c80ed0bee19ec1d68463049e03146ec839e828311f4240814111c22f343e287d900e2062c0a4895d0b26269a0a4c70303720f4c06b8a788283120409dc205098104e6102813a825b154c6f2412b8172020a07ec55d0cb20f1c41680fc8253120c24088e511b610c41138231049e23ac00b842902b6355c2c385a9063633b464241058cbe11f42a9895c81f30b441b786ba81eb2a3429f8659079103ae0fd8c3e8197032c00b40e98f8a1f644e440d988a6359a06bc3b3086206a206ac37d0699033e28a803481831bec09c828a811b371c66f860d06821812043c26b002d00d606a885901b2260401a8087130500d64bb808d10b203644c08035117207ec060899b0f8a197c5e6854709e61c442028a64818300d445c80cf12ed023642c80d91302023401a88b9051e03544c1859b1ac2030206acb29044d033e046828f01830ad44db818d01661e84388408d9652023204fca5d0abe075c279865b130e2bc42e0408d844e1c4442c80d9002a00d445c898311a6021c4bb856b0462005c05c808d120a06ec2a78bcd0e561f3c3e286250e821f641d9868b17120af2046c01710b2021c4bb80351172023441280f7038102360c6840504c2366a043c035117224a44198302810708c400b407b852219a43e4402b82b6005a013c16f002d006e2a585530bd2005200bc02710ba021c43b8083002e0dd400d4027906e021c43b80170106060c43088730aa6275c3e28a510f9e1d04013800b0336189c147851310be164c07a8878804f021c43b80170106060c43088730aa6275c3e189c710ca009c19a835906a601ec43d885f15d20a3c0c2886f0bae114c0ab8663013d009e0608027005501ee04388770182005c041818310c207ec439855313ae1f2c38c87c30fca271c3e7837510ca1fcc19a835906a61c8443d885f00f62ba406a820b0cda0a3c0c287db0fea21bc06880d308a620244348439011a165429381c50bc503060438877010621cc4eb87c514a21f3c3a0869c8057021c43b80170106060c43088730aa60c2c17e880d0392120411385f310f2)))) (q (q (q (ReplayFast.packedGroup 6 0x5a02ec05d002d0326064801682db05b400b424d861a005a124c325002d091e18e80168187030c00b4243895e005a081c103002d046608c801681ff03fc00b42418d42116211ec6a108b908ee3508444846f1a842fa42318d42135201ac6bf0069085635a803484231ae401a420b8d6e00d2104c6bb0069081616880348403081401a41f78bda00d20fac369006907ce1b5803483cb0d8c01a41e186c200d20eec36d0069072e2658034838f17c401a41c586b200d20e0c35f006906fe2f58034837b179c01a41bb8bd200d20dcc6b3006906ae1b3803483531b2401a41a78d5a00d20d2c6c10069067636280348307194c01a41798cfa00d20bac67b0069059e32a803482af195c01a414b8cfe00d20a3c2ab02ad04d62c581f482532c4c30f41218c8a3a22024c395009101461a98050823b0ab40a3411b850a20a207ec501029503e62b38dfc81c3033473c40df8cba2f0205ec29f065902d63878dda8047120c011406d844e240a015c6e10fd1006616080348017002c24184810046006c00c80bd04c2089c036859b046200ac642406d8902002c24180230036006423e80bd04c210c41d981fb0562258c118824f01b2005c46e815b14ea03f2035c65d01c20b6c237400b8902020c05c800b00d601b401a8c190dae2394241848108fa008c0b3895d12ea02d42fc89510252046c24a84ee816b208c01a8c1911ca059c4ba815b017225cc1be856d04f604d473d837e80db01ac05a848100d902d6339801c80d71d2c00589191046056c05c89750902120c23e802312ba01ac01a8175136a1d041bd837f057a02d41a3819501f101fe5a88261142501ae229811d01be03dc4b9400b8016056c05c81fb00d61cec375847d14e6065c24184810046011c2a9854b02ce00640f5896280d7002c05c8483090211f4011806b04c2177c00c81eb024101ae241802308fa1204005815b017207ec0358019044e258c417892500da07ac01a854b0dae1cac353865f05260a5411c83470f9e16943a086f100fe0af4078819b149901ae240815b0172154c648804702ce01b4035803482cf19e400e4135806a056c09a83470472169403e816702eb1f8c3d5416781721c5c08a413583f60dec097c9b50fd9046e2188019017a007408d412982b63064035897512ba232c47284530cba0a9c4a882991029046e118824f002e10a40ad8c1900d625d4080895109f101ae0fd800b0aa62494417806a8203257446588e508a619745b640bd886200a4080406d8906008c03680bd08620406118824f002e10a405c811a817b120c23e8023017a25d44ae8101023b129c083c24f086210a2080c019030604ac09a40bd80162494417896308a604bc06f83bf0a9604044bf80bd179a1f0c3e787c5139a26d43a08a51107202d4206823b0bf634442df837e8203129c1278431188d02f6276854b001620bc49281fb12fe2f3405e820e80db120c011847d03f6161c218802900da002c492882f12c611a4229812f01be25fc40083bf041e13b45e680bd8326066c3e187cf139a26d43a088390a5e02d411d84a9160a1cb2036c483004610c4014858708fa07ec4ba895d08a6037c127869108521f7425387c71002197a014c311063610a200ec4a1003a12b4214401d805212c400b806d006a007460c83ed025101b61908029044e01b456385e70902024c1ba87ef108620fc0f2883d0e4e151c5e1824909262142036c47f09021fbc421883f03ca20f442387271292154c4284029896216c425684290642089c3b9801702be081c19082a903f60dd400c84590202153c53986a704b20cd401482fd077601b408340b7841200d201cc0bd016e178a01bc3ff07f9003601b80390ec21ffa000c55302ea16242768d01001a0002014c22f06b608ac014806081f334743f440ef84ca005a06fc653078e0f9a06ac313002d02ee2a981fb04de197a045c7cf0fc6272c32f406b82f220143e78741136a193c05a8d1105790086240801c803f091c01a401b88620ecc1be85671bbe2b74045400b8902002c241847d033a008a005c1fb05620dd424084830046002c2c982670042197c2a5801f0fc6006c0d2401f83f6008432f854b0a8e120423e848300460dd4158800b0b26099c00f81a706fa163c2cf8587136a1d0405a8cdb057a206426880ef002e12141bf82590c2a17942578428804312041ba82b10016164c13381a70ea9007e0d5854b09da059c01d400b890207ec0058019100a04b43e786250e820472005c1a908fa002c33086630cd200d406f888711c20cd41b38d15118d002e0d4847d0906008c0d585f903f61a2c4d187e3136a1d0405a8cdb003e006c3d48035004208ec25f83f50015008634587e30e82007c05a8cdb0fba1e4c37889b50fae1f943f081a903f61a9435183450016121c01080ba80371a1c00d824701aa09ec13980f900d506ae0f5881a803f07ec3138623056a14144d1400b936a16fc1bd83350e8202d40d481fb05620dd400f82b50016064c3738451017600d40d586610d221f743e3880504ce120444341ab8c521a2a05dc1fb0cc61eec1eb401f936a16fc1bf825906f61d0405a86f10f521dfc0d481fb05620dd4312812d0d16268c13387d70fba1f842aa87e50f26120401180d5006a0d1c29883ab00fe01f435184bf07d6007a010c7a9016a07ec1f483f50356) (ReplayFast.packedGroup 6 0x114c58d8c1b06fe197c1a188e504b2151c46586810c2a15ec16e418f90a2063c3d5847d0fc625744da865d1af22c6a0c7c85102ce2cc2078c15703560b92068c18f10a102360d981a30f05014e0ee82e2808b06b4022801701960b2c0888850808b06b4180868703fe239404682f7053e31b405980a310a2073c0ad805303ce011411182e71622034419a86ed01e1088e32088af02ad014e12c805314e619046a3408d83fe239418089191046151c0be808d119505f60d6829f023e31b405181cf062a151411184731a8d02363348127109602342a7817d0fc507d619a8343050103fe0a581f301fd07560a581f503a90c061808975005a168c051430192ea00b442881110a9907be0d281ee81ff03bc07f8300861b0c341938bd904190c9e18688fd06520c9c47c84cd12050c3618688fd03f6197c2aa88f311fe0bd2194c8ff061a17941ff88fd064e240c11385ab0126158c04a43278f8a1f643e7874101121e441fc88d4864b05d410842c7830606ec16982bb03f90a060a58281058d0c761028958854b03f42e441118c7a0a6415282a3063a0442190ce8111d50c76076802285f7192435342f792ea242c46542b7837a10ba11ec1bb041507f60dd81a90415077e0e08201072107560e482fe827f25d40ea84f3127615ac09f41d592760bec0ea89748343154c2a7855712ea24ec42b81a108fa258c0eac3c703be20920d0c54f0aa625d427985470aae24ec09fc1a105f5003e15381d3001e0d9205ac30900ef293c728405183f625d432f820d105e0bdc1148903032e09dc03b8291051e23ac09f88d100a20d4c0e988570712120436d40779206064c0fd865f0f9e1d04492882f056e215c05c80770ed6065c0fd865f0f9e1d0415b82770f8627344e381fd0106065c05a8277031a24ec0fd823d0ada07a40e181d502d20e2419a835d0fb623420eac1c312762c840ea84ed0a5e11dc1e141fd816a1f943a68925105e0e4c1c5816d066a1c840fe88ea862722dc0058856841b08342278375061b002c0ec42f39876089a163c2c70b6d0836179820c860712040ec42f38042089a163c45501450836181820d0c86197c3e789b514e60de419e88eb10ae056c163420d861a24ec4ba831306860cf41798377041a23446f0811e86270c0c18986430cbe1f3c4da8857162e056c04143138c861a9a186c303061a25d2187ca4f01450c36321865f0f961c641878313061a1a9c539833506860cf412c88d111d603840ff854912fe15b442b83150f82037c53e43158346388a189c6430cbe1f3c4da8857058e23ac19e8b1701050b1e06580d585420354163430f8c860bcc353830d10ae058c041430392ea154c2a58555002a0c0c49d430d82b6215a181c303060b120442b430383d60bee53e885685e70cd41a180bd11a108c607e80330c2e122c11881b884bf089c1278431188e179412f801f02ea0ae212fc227049e10c462385e501fa097c48185630ec9097e1ba82270c86093c2188c4709f217942b1851911a20d0c12f825906f21d6c3e3865f1c4e0bcc4b1425f81fa184c208861481fb089c2fc8587012210c4080882f124a03f4234897505f60c0c481808303b2056c12f81eb14f9097e321854b041e197c3538a73032206643e78345068e097c10c87170992044c08a809d0dc10c0e1cc82fb844e040416b42f78906215a080c41d086202442c386630d121f743e38ad10202008c733802301c6155442842f180460762080c0830122161c33186890fba1f1c56887e3136a10c420e801b07320bc42a58dc311fa15dc2ba81d902b6306c23e8cc902010bc60f582f105eb23e4179c47d03b10bc60f58587085214640ec821b82b611f466488c6812310c4048860b0c12086c1be801f16e9099631a817902ea0bc2048c2f304360df400f861906fa007c132820501220822179c56d043503a6074865e85e31d3c0c2816708d5086e20e821b0b520bcc218874f05e10bce2188b7285e30bac1f142e9830a059c10a421b8862107417482e10e9e0024009801116e60bac10d42e9844e107418c85730aee0ba4177c3cb0e060bae0c2816713e90ba600f82b884df055c13742dd853e2d8216bc02310ad07c61688573044e10740f883190c1210c4004801106aa06d436141f18c1615cc304841d044e0b5c12a81f105b710c421742d785ae07a20f8c6db03e10b5e0da831903590b56013824707250b4e0f281e100f10b462b6837d045a289a15cc5630306085410582f9029e1b32067c01f0576033c0c182b8858705e40ba8dc28583055c0e082108577060c319817902ea0ae63a7853a82f71b3c13581bb030626cc10a848b0d9e09ac0dd81831366082c0f2827503c201e415c85dd00121d3c00885ef02f50ae62dd843f0c2d09ae15c8227029a26341134225844a09ac27742498d9e2ec42c386af008e092463542b9844e134c2b842b38ac20b4a14cc00b050d0a362a98ca68517059c0c289fa851312d4068897a84f315843cc42738e8239b2137c1ab0415080e1f083dd009e111a081c0ef040604740818304829b0894277814d094208ea135c14d047509961398cf684bb0b842d9417b8ac614ea044c7cf0f8a1d043ec80888217042c0bd425b82160bca128c10b08b506c608582ee80c7042c031406182160182084c10b0211005e0d8801682d305a400b405b80b6)) (q (ReplayFast.packedGroup 6 0x4169820101b606e400c818503ca07040e283350006062c0828107002a0fdc035814504ba31bc5fa87b6820f041c227410580020b4c10080db031607040e28003020a005441d8107972604f4023410583ca0b4c10083f7028a09746e44101802a0fdc11840f38402052c1268281042218c407940f1804e09341c740ad837e0b42047c09703ce159412781db000e018a040c24f188d01ae1fb80190372051412e8c1080a705440114017830a1c0a000c2270002023c0058111002e040445b88d102ae038447181610106014c12d814b035603c431f80bd16222bbc1d180ad060d014e088805311c606b40408c6d051601ac71b80a30312013c01141018002023c001808302b604042d08299020e007c08281190c3a19145c989d5066a02f208cc083011e000c000815b02320402083c5a1002a02441308a131a85040614c8107002a007c08080228103055c0408c6c820f008c3c086450aca05f40ee8b92802f000404780030c92041c00b808302b6024400f810514f902460ae8014802f0004047800b020e22dc3248111002e056c011816b02e6007c0484173800600542a986a682d70b3c0fa8320820f1924000808f0006041c041815b0233057400a8023023203a62a580e88233007c0b541078c92008c3c0801504f6007c05b408f8002000c42b8119107a055c04785a1020e20ec14f88e30106058412d814b035618fc05e8b1109d6028c2a58cca82c30c3c61a41078006000442b8119107a023c05d86e302fe00542aa81bb0a32007c4238279083a0c62047c157020e20ec0d6829f11c605f463680530146073c5888a63089a351c0c282eb1c6e13640278b49011e0f6c01981a705d9041e3f7884301060e0401c80150a961464083411990ae000c324811902c2005400f81050e0603a42a5816b83760a9413c41618aa6313208cc00110ae1fbc4218003023220ec04186d9024e20fc70d814b0b6e028c218811c8233000442b87ef1086000c0b58015024e007c41f80830072152c0a581bb0571040608382e10a59005e00b80cb0a9903fe5058623193502de08084de812309ec04884de80f303bc07f81d500f10006001800102c2055c041818f016e007c481801515fa061408c8a4102e5063e113808302c2055c000800312062bf40c281051482005408c817381c20a7c42487b904b606ac588405382ae014a0b0c003117a058405b801f120605ac00a4161844e22f44208003120605ac0b0890082d719243c0411f8aa60052007c18502ce052c174800f0421034e0e181e2800301b40b98003108205ac2a980010cbe2f34323802303ba23e2000c593035a0ac447788070f861f144e38a510fb2269c46a85c30296017c15f811f0f7222f400084550c920a6c06982d882e7000c4508841070205ae480801f02c3041437a403983f600e2029c1d300a504661c088a08073197c08c87c50eaa1f640c9819b19c21d8c2f18039052a1caa09ec669025901be2e9806e8233167c6dc4105849e0b6c081c175037a0ba2068c22710ad01c608c807880df052c13740458296040a007c25703e601e2001c435000500160d48561056610541634003831e25d402280030cc605ac038822301a20a9c1b88353001e06cc142822d05a2213c12a806f0eea0012068c22310a2063c4ba800300e2011445880d1027a04144d481610235003e1a9830b0706003c36d410592e6034402288b102d6088c42880b900e207ec472813d0522266c39587c5100209c4082416b8006232c02288b1031e25d40688851170639b2001c0d1031e01140e481ff11fa080407281df000609dc4ac81b1040a052c16040e5838208040ab816b0db6074c52b82e302e60aac160818501c9072646581ff11fa063c4ba82c30392040408d41c983fe23f416181c9126a0f2c23c82968587011445882c3136e266c3e2828f03f625cc3958d23100221440ee81048587034402288b1017221420ffc04503fd088e022822311610ab60ab8201004e07041c8828512b2081410882090c6e05d457a832c852f0bac4ae41c9850a158c0e44281804e0714110c24d0f49072610082208233072408c82fc84db021c01381e504da0e4a0ffc1ff1161088e47e81ff80162142081c2ad020507761e382ea831f10d4113408d837a184a038c02310a1011602288fd00e225d418f808c8293062c18483bc80e301c44284141850a0b52079c14b04120bfc108857f030501c602288fd00e21204046822d070a25cc07988cb028202f2079c04511fa03cc4728309011903ce038804511fa1204116820101e6062c0d6818e81e725cc334834907a22dac011847d02922a6a038c04511fa023418488e503ba0a5c32484810cd2062c0ff897316d606cc038847d13461f5c4ae8023138e1d343f283c701e60baa110c1bb0c3210541fb82c683ff011447e8481011a062c011804511fa1a1c152811a83bb120402288fd11960a7c011847d12ba1dd41388151070e0504220841312e506ce4b98b6b0d05063e50382cd058a03341518782811b281c527808d04421e0a06dc171196901fe03580da808b10d4218824f1b86089c4ba804501a221440c7807f05860444011847d12ba114c0c284ef0c7e03dc2bd8c6105d101fe068885102b610d4218824f1b86089c4ba8045054a190c3d5807f004611f43f187dd12e60df44ae89b50f8e) (ReplayFast.packedGroup 6 0xd6012800d02f6000c05d8014804b19140018035004a00340008043002a1e0418240538902011612380cb140e30e41664043890219142a584ed10ae168423f898d0d22211c0b384530fae15b466589cd0f5e04940d18cc5161a1d0a015c38b00560e4a01ac00d004a00ce000802d8902048a015c16d05a500960008003004a113c0bf8304804b00340018001089e120465b8015033a0094142883d0ea611fc2c38847095a12842b6808d1b910036029800d120e0002006c001000600d4016800d02be00ac2fc85970902210c3f780330896215c34886d90fbe20f438c8161051a01bc12d4033804a20f4324815c805700040018035005a003400a802b0ada00cc0c181bb151a028c02e403380ca0c12015c0150ada057c0d280330a9619140158a730b0e09642508613095a0ada019c1a5136615b40c181bb00662a3410a80a3029e011425084428057057c2a5864514e619142a584ed02be2d5c353820f0f861f3c3e28191033208644e6871714a2044c08a803b073604c404e802a806b00b400680010006017c00a803500860c4a02fc15f02ba120403980ea806b000c016800d002a113c0058035004a015a01ac197034a26cc59782531352152c3ad8033066a0bca016c16f001a00040018035002a014c18285a1008600b4065805f09da152c5898cca80cb1914074405f81960176022898c805b032c23f802d108d0116229806708c5010e2d0804300ae01144f4844e80af20f4005889c808b06ec03284811076211c2aa86e28087246c2274035800600340008053060a154c05d844f0b2e17e4065803501aa120402b883f107a063461c866918fa075c58f898c806b19242838091031a058c02b402d822204a2006c0351366014c006801503de0072006c053006a0004006802d09e2292a016c9b3003b0074227400d80a6000401a80030086057c006802d0552011c19b855305f500360298001008600d44d980030ba21f3c4da8a11095a003402284a1085d01160d6805d008a20fa02ec40900be0afc08e8406801b1a1c22785d10f9e26d4508815f043a1f0c4e38649059e0a3c0068e351946171c27183f107e619c4611404582220caa021c16f006b0004240885700a60004001806b008600542a581bb0aaa151c13d88430fde211c03e883b00ba01e42a581bb0a8e00d42c3858f0b3e143430a8b2f086626a43ee804480fb1fbc0be80b1107a049c41f405d8aaa211c00a854b0376151c02e8079907a01960eb8543131901763f78843002a06ec13d8127107e0fe402e86910b0e185423b843d109a10a40e584ee80bb07ec3eb87e3138e1d044db8b2f031a066c0c981e901a602fa022c64908ee338455984e709d21c4c3be80450f1a32bc25e813719460d0450b404599c23aa40af89b50e2e30ec651837f0a6601f408a8113013a03ea01ac7670d221f8c3f089b50e2e1e2461d8ca3066a08e42d2815f0306021403e8caf022a12d40598035191e0aea021c01504f611fc03c858f0b3e210c3f788470ada010c0328039107a05f441d404380ba1fbc421859f0b1e161c0fd865f0f861f3c3e282290e821f640c6819b0326338420785e301420264334883f00860112032c15f011626d41bf8c3b04721c5c3868ea919461f143e687d90f123384134808500fa137408a811308ee027407d8bf70979010e0fd865f0f8a1f6455987c3138e2bfc3e78741056a064c0cd8d95081e02fc021872503c60cfc03281cc80f3037441d88470ada05f441e86491b71017641d81ad00ad011602280ef0466016c02e8079054e1ef2035c05300061fbc4218553070220ec0d680570db21e04039883c80af032c52d8c6d107e242c41e40539082012624080008067060c11e402582ae0092000c2270001006610080f3063a03c200bc69f1b3215cc18b400f823e000a000c001001e080400b885708fa258c0b38185042205e40ba8080802f0004007820105a6005c4b1847d01a1005e0c2805310ad003e00080030032005c15680e503be09dc1428015001e01aa00bc019000208040198015050a213c0df80ad002e0822019c0190002080400180330092015c03586db06ae08240e386450f0101ae0018553003200041008391071a09644ac81b1040a08242e984e50f661f640a44057818e03ac09e80468093154c100805701ce01aa007c14b0402015c2c9855304b20a0c4ac800f040a082410885d30306139450580ff026a294c3d98667115a29443ec84791a12337c0cc804880d709dc21b40338b26154c10080270066096413b8959040a082407985d309ca0e343d9824714a21f644d38217032e227a019c02707210066000820105a605c400c810500d6040400185a100320004169817103c207940e081c50402154c0198003011e1244084410180320004169817104021b4c0804047808e227a080c06b003200041698171038207141008003002a154c2c981010067059c1d4803308661a443ef87190c02174c13282148203005400180db0316041a035c01900020b4c0b881e50402000c0358101020b1b4c00a410192b2154c16a80e78dc6113a035c001040209b200cc00105a605c40f2895903c207040e280030402061400c8083021201ac080808f81b606c42d08553011e039c2058b4c81cf19a4682408f82e2256407382630e0630e41e78387009e023c14e406b8106))) (q (q (ReplayFast.packedGroup 6 0x20940004077919a000203ac2df0001012e025800080e7150400040718a6e0002037cb2d000101b646c800080d7300c00040699aae0002033c86d0001019668c8000805f00bc000406399620002030caf10001017e18d800080bb1484000405b836e000202cc311000101561dc80008093146c00040478a3a0002021c523000101062928000807713d400040398ad20002019c5b5000100b60da800080570ebc000402587660002010c56b00010066000865b0859003e00c800f0002067c00084f30abe2bc40da81ed03a21ebc4d84019801e20ea00bc001030613cc2ad803703762a44067400f80020a1c0cf8022801b071400c4009898a0002001c501000300040168002800300ac0108000800700cc0158001001a0c0c0158003090205da001c02b0012000c240847f131a215c3f78847002e00e2006c02b00020c0c019802b0002190c006800300760094034883d0fde010423b8093109a21540078a4308fe211c0ac814c807700ac0008643001200340018025107a215c3f78477051e198c23f8039109a0f5c04d80e30a8e152c22987e5107e17544b8822506160cd431d8b94806700040158303006600940a14033801a00ec4818033116d00ee0158001060601240158043001a0054240883b096e1e6c3d740098012000401281d8805b011c015400980120096240802a801305bc00080250c96000c00683750fde215c2a580091076197c016808910aa20fc0288277010e10241708681040e00ec115822f035e016c3df82af0e3d00960158477109a23c401580250001014e06480c30f7d0146121813b1b9101163128293052a301411f84a880771a0408e402b8056000c01d8001008a083403640458056000c01d802b0006154c006805300a20112029c22700650146000822700a1011611388b68087000c01dc075000100b600180010c86290c3e587190f861f944e685530b26198c00684ed0bb21b2c0608c1c8057010c000802d0c86003400a827b044e076401d837d0ada00ac02986f50092011405880831bd204bc58d4045808a0762029c1eb0093000c2a58509000100ae00a803b0ada000401681d9001a00ac005817d089d00ae00a8043005a000401d82f5001a114c01581ad00fd00ae00081d9044e00ac022c00b07b100ae00181eb0a9623bc403802b114100ee000802d05e100d605187b8805b0054116800d04f6010c05b8015001a00b401a8023107500d6116818b096e06b4054803b07f6036c2d180cd018a1dc45a4840700c204ca016c0430006008c42385550fde210c001802b8072020a00bc54b04e10036000800d002e17e400780030b2e2e7a006c02b001a0112015c03500920034015802d1276234414f80d101c211f404189630eea05c41418387009e025c1278062806b0124006802b002e00042fc800f0c8600b449d805311d619bc1a480d108fa197c1e8803512c50126000820d120600b6113800d860a0034016802a808f1204421404589060342015c44f000602ec00bc0150056008c0228016807708b40a040178056008c02380010056000c2d0803b002e01240f5805514be1f8c4da86f516360cd405e821a80ab00ec0414049808e00043a88002805700ac02288470002000c02385550965011e00a803b0002083403680450046011a022c03b002e07c408d403b802a005c02280490902003423f803b08ee0004423884d0cb21bcc112403b850a000c00087ab0fba1e4c3f187170fae1f944e6874d0c8611fc2d084ed0a962ad401d839b0a2206341d28705166a20fc42380b30f5e15b418a883d0692087c02a84da80a70c2405a8d8080931204023c0170056048c42b40358f860f1c01a40458902005c022800c806b1f944e38349043e2a540868288805707640004017889e00ac00b80030002065c024818114be1f8c00a8741165e00d40cb8acb082e011c1b8883c809300ac021c001041a01b400a80d10906089c1cc893a806b00040018181061a093c16d402b889e00d400a8003032e00043d587e30e822cbc23f84810302292c0158302806b000400181970c860054181830502f6152c32f87cf0f8a1d045288acb0491005e22780830002005c0018a5f08fe12040cb87e30e822cbc0c08015001a20f4015c56f108d009609d8224802f005400b802504be000a012c017000209ac18240178006152c000816f00a100361818000800b059c0bc81cb042100060008481001a001400b818b046a12da004c0cb096d001600084810012005c00680010006009441d8381002a1fbc421847f108e00142a58038804b002400b800d000600940d48015107609dc0158035107d00ae04381c500560e2201ac66903f604b2015c1c5010e05a40b680708013005c004802b001a00ce0c58077096d00ae019800c8013002402488568027060c27c81f70a79002600b800d033a26cc02c8499095a1284004801100260e841ce842708c500160dd827f0009009604382770055005e00b8035004a0004483856508ee120442684ef078e072c5be8250806b003401a80530001005e01a802503060034000819d136626ac18f817b083a084c00b8317041608540f2870704fa2e341518245080d00d622780350006009400680010086003c02e4043808601763718304808706ec0d485470aaa010c0dd818303fa079413a80050ae1010e15d82850829) (ReplayFast.packedGroup 6 0x1a1c0098481021620ec07b847f002a00dc423898d004a021c0498009000e059c05680b3011e365441f8759029630ec19a80a70f7e016c03080b11ad1004e00180010902003c07b8267006e241c012808700a1003e0078007001a002421880290025005e133801b0019004614c8008801f00240078005011a0072007c0030c8a120423f8847004a003c2a78db90b0e028c0108040801f0004240847f108e01c41334005800a215a004c0030002002400b800f0022210400382271206166c341866911aa0a84037800300020f2c47982eb1039008e00081ad004a10c4054803d006a321c02140098002005c0078841004600040048025086200f45fc40178002003c11389030002000c4208017114202e40878010802f003c0414011800224044208075001f00043e8400b8a9e098453940078002002c0ec8007001e004400b80228023000413382990002000c2a785d911de228405c8bcd0e5600fc3e187cf0c4e27343f2874102420af40ca8044801f00040ec800f0222004400fc06f0045004600081d90532003e0078001002e1612007c003000222840ec8007001624045e687cf0e8234c446a800f000a026c1208226801f000400181d91142002c48080070a9e0552003c0070105002e00081d900ea001e0008302800b000445b800b12050006003800501a20004011400780020014003800d85de000a003c0010006008c42385510a1100164838001800a089c0004005804a000401080050142008401284a1095a1d3c1014005806612b402384a1001d000600b80030002001401383cd002100060008857000a00340128431003625fc00188b700e61f3c3a087c3139a153c2ec80b90c8a24940108007136e1cac15e86250c4e06541e881210df623ea003c00701460102000c017000600041e6801f002300141278201086200940068021012601b41ee804f009a0be416983a10412026421380110ae601a200fc003000a006c00a8001079a198c2ec868d0fae1f94602833500061f7c38c801b002a009401083dd0866100c208854f19760e42000c0050036114c05680270002005400f844e804f093c218820105d606140b381510e9e0b4c192401f80061eac3ee87c70e5d005e0168093002e18b4319863b074e0b22002c98d060a0064002400181da000200cc45301da02b4000c0c50002005e0168088800b001400680ad004a008400b842700c60134032804b083a0f941428446802f037c520835d0382122c11d4005815a02cc0068021000a005c017801502ce109c05289fb09160944004808519b2113c0c68ba8802f02b40598017089d001601080ad01660034142844f002e059c0d48019000a072c0f28cc313f500667528250802f1eac3f18741136e292a006c00d0105004e0518021004a0102004c0a300420164004400f8c5a18cc31d803b185900360498481131a014c056400980560102003c05900be311a001c003001a003c004801310ae001c001808b013e06ec0a58855006220fc0c6807a8027005c003800300fa075c040809f0146004c0bc8042801b023404f40078006001c004c00f0006002c32d801903ae022c040800900fe027c033857d0156003402487f8801b196c03e8091008e00341e440178032000a006c14700d5001e00c81d880070034003885719e6001c1e78002801b025c11340078d0e003c158800700aa025c013801f00ae20f445e81fb031a005c15e8be50172003201bc0390029007e0c68b2f03f6005e4cd87c513521f74040805d002e005403b865e802f01f401b81bb003e005c06781030791017600d8cd9002901560518027812e001c0138079030601f4040806103da01740e8805507420e7404e83c90a720a2c15d80af0c7d0276040818300fa005c018853a804f025c03e80810862009a04bc98d120e114c08b80ac800f003c00381d9001622f4481828f00120634200407383422b42018c08100fa00c402e857300aa0c8a013c05d00e601aa003c00f000e2344013897f0342215c04b818d14c2120409540978012215a013c007004d01d600d8022804f0c1400d82d6801301e40114007800e003c03a818d0012009c04b88cf107a02e40b240278ff620f4240801b122d00260138097119e20f40b28009016611f405688c6812f198c14787c90029009e33185f909120ad439c89a90fba2b0c2c3809100461c0c48b80e308a6175409c847f066a20fc013822080eb001c03c890700ea00542cd8b9f00ef155c071407581fa01da004c0e308fe020a003c009013a028c007885712fe07ec0d0865f0f9e1d0400380b71a6223ac03e808100c2025c3e08075055e2e3453e400780f2001c040827700e602ea04ec0a3001e002405a809d002a161c05b8b9f1586155c3f1884704e6230205dc08101ea16446758236816f025c0408073027601aa05ac025012d00d60668034808701ac2178059008500d6062803480030d540004003800604fa058c0f9000100de01b80008037006c00040298052000204fc09f000102b606c80008153035c00040a3880a0002050c949000102760c380008137140c000403d807a000204ccd670001025e2d68000812712e40004091884a0002047c1530001023621180008117126c000408984960002043cadd000102160fc80008103157c000407f94ba0002018c031000101f6279800080f3)) (q (ReplayFast.packedGroup 2 0x1c002800901a2003400d802301ee2152004c0090222007c0004005920e0004240801915d50006000800500120a6406840018002000c002800f000e03dc00b40058006003c32280090026001400a815f0022002c000800704ce00dc0d28033095a2abc0de80a101290056009816f0009004e0008003001e) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458822 : (runProg 6 (evenMask 217) (s2458822,get4 s2458822 0) p2458822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h76 h84 h92 h106 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458822 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1053,(R u101 Z1895 101),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z342 7),Z4001,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1224,(R u60 (R u44 Z2242 44) 60),(R u121 Z3149 121)⟩,⟨⟨Z631,Z4075,Z631,Z631⟩,Z1496,Z2541,Z3388⟩,⟨⟨(R u65 Z847 65),Z4164,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1634,(R u101 Z2745 101),Z3754⟩⟩,⟨⟨⟨Z61,Z3926,Z61,Z61⟩,Z1103,Z1958,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z396 1),Z4019,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u121 Z1268 121),(R u110 (R u106 Z2361 106) 110),Z3211⟩,⟨⟨(R u110 Z697 110),Z4095,(R u110 Z697 110),(R u110 Z697 110)⟩,Z1540,(R Z2591 u122 122),Z3495⟩,⟨(R u84 Z891 84),(R u101 (R u65 Z1703 65) 101),Z2771,Z3793⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3945 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1148 7),Z2054,Z2999⟩,⟨⟨Z472,Z4038,Z472,Z472⟩,Z1320,Z2409,Z3292⟩,⟨⟨(R u71 Z739 71),Z4117,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1559,Z2644,Z3570⟩,⟨Z915,Z1773,Z2796,Z3854⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3964,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1197,(R u110 (R u106 Z2161 106) 110),Z3105⟩,⟨⟨Z538,Z4057,Z538,Z538⟩,(R Z1388 u92 92),(R u110 Z2464 110),Z3321⟩,⟨⟨Z775,Z4143,Z775,Z775⟩,Z1588,Z2679,Z3620⟩,⟨(R u84 Z1000 84),(R Z1868 u108 108),Z2829,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3910,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1067,(R u101 Z1901 101),Z2886⟩,⟨⟨(R u71 Z364 71),Z4005,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1228,(R u37 Z2291 37),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z649 u69 69),Z4081,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1527,Z2548,Z3427⟩,⟨(R u65 Z856 65),(R Z1653 u92 92),Z2754,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3930,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1123,(R u37 (R u7 Z1974 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z421 65),Z4023,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1276 121),(R u110 (R u106 Z2368 106) 110),(R Z3235 u64 64)⟩,⟨⟨(R u7 Z710 7),Z4101,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1544,Z2601,Z3506⟩,⟨Z897,Z1728,Z2780,Z3821⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3949 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1163 71),Z2059,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u106 Z484 106),Z4043,(R u106 Z484 106),(R u106 Z484 106)⟩,(R (R Z1338 u92 92) u122 122),Z2418,Z3299⟩,⟨⟨(R u71 Z746 71),Z4121,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1566,Z2648,Z3577⟩,⟨Z935,Z1813,Z2801,Z3861⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3968,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1205 u20 20),Z2209,(R u57 Z3112 57)⟩,⟨⟨Z547,Z4061,Z547,Z547⟩,(R Z1392 u92 92),(R Z2486 u108 108),Z3328⟩,⟨⟨Z787,Z4148,Z787,Z787⟩,Z1594,(R u84 Z2686 84),Z3645⟩,⟨(R (R u84 Z1018 84) u92 92),(R u37 Z1875 37),Z2837,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1075 u69 69),(R u101 Z1932 101),Z2906⟩,⟨⟨(R u71 Z368 71),Z4010,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1242 57),(R u110 (R u101 Z2311 101) 110),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4087,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1531,(R Z2562 u58 58),Z3439⟩,⟨Z871,(R Z1657 u92 92),Z2762,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3936,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1127,(R u101 (R u71 Z2000 71) 101),(R u121 Z2938 121)⟩,⟨⟨Z436,Z4028,Z436,Z436⟩,Z1288,(R u110 (R u106 Z2374 106) 110),Z3252⟩,⟨⟨(R u7 Z719 7),Z4106,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1551,Z2619,Z3534⟩,⟨(R u84 Z903 84),Z1751,Z2786,Z3826⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3954 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u71 Z1171 71),(R Z2086 u42 42),(R u57 Z3015 57)⟩,⟨⟨Z493,Z4048,Z493,Z493⟩,Z1358,Z2430,Z3306⟩,⟨⟨Z758,Z4125,Z758,Z758⟩,Z1572,(R u60 Z2655 60),Z3593⟩,⟨(R u84 Z947 84),(R u44 Z1820 44),Z2805,Z3866⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3973,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1213 84),(R Z2220 u108 108),Z3129⟩,⟨⟨(R Z567 u28 28),Z4066,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1470 u30 30),(R u57 Z2503 57),Z3339⟩,⟨⟨Z804,Z4153,Z804,Z804⟩,Z1600,(R u37 Z2716 37),Z3665⟩,⟨(R (R u84 Z1022 84) u92 92),(R u37 Z1882 37),Z2850,(R Z3896 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1088,(R u101 Z1937 101),Z2910⟩,⟨⟨Z387,Z4015,Z387,Z387⟩,(R u57 Z1250 57),(R u101 Z2320 101),Z3199⟩,⟨⟨(R u110 Z682 110),Z4091,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1535,(R Z2567 u58 58),Z3467⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),Z2767,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3941 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1137 7),Z2028,(R u121 Z2942 121)⟩,⟨⟨Z452,Z4033,Z452,Z452⟩,(R (R Z1312 u28 28) u58 58),Z2388,Z3260⟩,⟨⟨(R u7 Z725 7),Z4110,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1555,Z2639,Z3563⟩,⟨Z907,(R u106 Z1755 106),Z2792,Z3830⟩⟩,⟨⟨⟨Z285,(R Z3959 u76 76),Z285,Z285⟩,Z1182,(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨⟨Z519,Z4052,Z519,Z519⟩,(R Z1365 u28 28),(R u44 Z2440 44),(R Z3315 u124 124)⟩,⟨⟨Z768,Z4131,Z768,Z768⟩,Z1583,(R Z2670 u20 20),Z3615⟩,⟨Z958,Z1848,Z2811,Z3874⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3978,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1220 84),(R u60 (R u44 Z2231 44) 60),(R u121 Z3138 121)⟩,⟨⟨Z609,Z4071,Z609,Z609⟩,Z1487,(R u121 Z2525 121),Z3382⟩,⟨⟨(R u1 Z817 1),Z4158,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u101 Z2736 101),Z3699⟩,⟨Z1032,(R u101 Z1889 101),Z2859,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3907,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1054,(R u101 Z1896 101),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z343 7),Z4002,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1225 84),(R u60 (R u44 Z2243 44) 60),(R u121 Z3150 121)⟩,⟨⟨Z635,Z4077,Z635,Z635⟩,Z1497,Z2542,Z3390⟩,⟨⟨(R u65 Z849 65),Z4167,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1635,(R u101 Z2746 101),Z3755⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1104,(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z398 1),Z4020,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1270 121),(R u110 (R u106 Z2362 106) 110),(R Z3232 u64 64)⟩,⟨⟨Z699,Z4096,Z699,Z699⟩,Z1541,(R Z2592 u122 122),Z3500⟩,⟨(R u84 Z892 84),(R u101 (R u65 Z1704 65) 101),Z2773,Z3813⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3946 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1149 7),Z2055,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u106 Z473 106),Z4039,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1331,Z2411,Z3293⟩,⟨⟨(R u71 Z740 71),Z4118,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1560,Z2645,Z3572⟩,⟨Z917,Z1787,Z2797,Z3858⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3965,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1198,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R Z540 u76 76),Z4058,(R Z540 u76 76),(R Z540 u76 76)⟩,(R Z1389 u92 92),(R u110 Z2465 110),Z3322⟩,⟨⟨Z777,Z4145,Z777,Z777⟩,Z1589,(R u84 Z2680 84),Z3632⟩,⟨(R u84 Z1002 84),(R Z1869 u108 108),Z2830,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3911,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1070 u69 69),(R u101 (R Z1904 u69 69) 101),Z2889⟩,⟨⟨(R u71 Z365 71),Z4006,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1232,(R u110 (R u101 Z2304 101) 110),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z652,Z4082,Z652,Z652⟩,Z1528,Z2551,Z3433⟩,⟨Z859,(R Z1654 u92 92),Z2755,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3931,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1124,(R u101 (R u71 Z1988 71) 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z422 65),Z4024,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1277 121),(R u110 Z2369 110),(R Z3236 u64 64)⟩,⟨⟨(R u7 Z713 7),Z4102,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1545,Z2615,Z3524⟩,⟨Z899,(R Z1734 u42 42),Z2781,Z3823⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3950 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1165 71),Z2061,(R u57 Z3010 57)⟩,⟨⟨(R u106 Z485 106),Z4044,(R u106 Z485 106),(R u106 Z485 106)⟩,(R Z1339 u122 122),Z2420,Z3300⟩,⟨⟨(R u71 Z748 71),Z4122,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1568,(R u60 Z2649 60),Z3579⟩,⟨(R Z938 u20 20),Z1814,Z2802,Z3862⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3969,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1209 84),(R Z2217 u108 108),(R u57 Z3116 57)⟩,⟨⟨(R u44 Z550 44),Z4063,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1393,Z2488,Z3331⟩,⟨⟨Z794,Z4149,Z794,Z794⟩,Z1595,(R u84 Z2689 84),Z3651⟩,⟨(R u84 Z1019 84),(R u37 Z1876 37),Z2841,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3917,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,(R u110 (R u101 Z1933 101) 110),Z2907⟩,⟨⟨(R u71 Z369 71),Z4011,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1244 57),(R u101 Z2313 101),(R u110 Z3192 110)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4088,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1532,(R Z2563 u58 58),Z3449⟩,⟨Z873,(R Z1658 u92 92),Z2764,Z3778⟩⟩,⟨⟨⟨Z88,Z3937,Z88,Z88⟩,Z1128,Z2011,(R u121 Z2939 121)⟩,⟨⟨Z440,Z4029,Z440,Z440⟩,Z1296,(R u110 Z2379 110),Z3257⟩,⟨⟨(R u7 Z720 7),Z4107,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1552,Z2620,Z3545⟩,⟨(R u84 Z904 84),(R u106 Z1752 106),Z2788,Z3827⟩⟩,⟨⟨⟨Z247,(R Z3955 u76 76),Z247,Z247⟩,(R u71 Z1172 71),(R u121 (R u106 Z2093 106) 121),(R u121 Z3036 121)⟩,⟨⟨Z496,Z4049,Z496,Z496⟩,(R Z1362 u28 28),Z2432,Z3310⟩,⟨⟨Z761,Z4128,Z761,Z761⟩,Z1580,(R u60 Z2658 60),Z3596⟩,⟨(R u84 Z948 84),(R u44 Z1829 44),Z2806,Z3867⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3974,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1215 84),(R Z2221 u108 108),(R u121 Z3132 121)⟩,⟨⟨Z599,Z4067,Z599,Z599⟩,Z1475,(R u121 Z2516 121),Z3341⟩,⟨⟨(R Z806 u76 76),Z4154,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1603,(R u101 Z2729 101),Z3668⟩,⟨Z1023,(R u37 Z1883 37),Z2855,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3923,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1089,(R u101 Z1938 101),Z2911⟩,⟨⟨(R u1 Z389 1),Z4016,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1251 57),(R u101 Z2322 101),(R u110 Z3200 110)⟩,⟨⟨(R u110 Z685 110),Z4092,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1537,Z2586,Z3469⟩,⟨Z884,(R u37 (R u1 Z1678 1) 37),Z2768,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3942 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1139 7),Z2031,(R u121 Z2943 121)⟩,⟨⟨Z454,Z4034,Z454,Z454⟩,(R (R Z1313 u30 30) u58 58),Z2392,Z3261⟩,⟨⟨Z728,Z4112,Z728,Z728⟩,Z1556,Z2641,Z3564⟩,⟨Z908,(R u106 Z1758 106),Z2793,Z3833⟩⟩,⟨⟨⟨Z287,Z3961,Z287,Z287⟩,Z1184,(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨⟨Z531,Z4053,Z531,Z531⟩,(R Z1366 u28 28),(R u44 Z2442 44),(R Z3316 u124 124)⟩,⟨⟨Z770,Z4140,Z770,Z770⟩,Z1584,Z2674,Z3616⟩,⟨Z969,Z1854,Z2813,Z3875⟩⟩,⟨⟨⟨Z334,Z3979,Z334,Z334⟩,(R u84 Z1221 84),(R u44 Z2232 44),(R u121 Z3142 121)⟩,⟨⟨(R Z625 u5 5),Z4072,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1490,(R u121 Z2529 121),Z3384⟩,⟨⟨(R u1 Z819 1),Z4160,(R u1 Z819 1),(R u1 Z819 1)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u101 Z2738 101),Z3706⟩,⟨Z1038,(R u101 Z1890 101),Z2863,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1056,(R u101 Z1898 101),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z344 7),Z4003,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1226 84),Z2276,Z3155⟩,⟨⟨Z644,Z4078,Z644,Z644⟩,Z1498,Z2545,Z3412⟩,⟨(R u65 Z853 65),Z1636,Z2748,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3928,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1117,(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z415 65),Z4021,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1271 121),(R u110 (R u106 Z2366 106) 110),(R Z3233 u64 64)⟩,⟨⟨Z705,Z4099,Z705,Z705⟩,Z1542,(R Z2593 u122 122),Z3501⟩,⟨(R u84 Z894 84),Z1712,Z2776,Z3816⟩⟩,⟨⟨⟨Z141,(R Z3947 u76 76),Z141,Z141⟩,(R u71 Z1158 71),Z2056,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u106 Z476 106),Z4040,(R u106 Z476 106),(R u106 Z476 106)⟩,(R (R Z1336 u92 92) u122 122),Z2414,Z3294⟩,⟨⟨(R u71 Z742 71),Z4119,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1562,Z2646,Z3574⟩,⟨Z928,Z1791,Z2798,Z3859⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3966,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1202,Z2170,(R u57 Z3110 57)⟩,⟨⟨(R Z541 u76 76),Z4059,(R Z541 u76 76),(R Z541 u76 76)⟩,(R Z1390 u92 92),(R u110 Z2475 110),Z3325⟩,⟨⟨Z778,Z4146,Z778,Z778⟩,Z1590,(R u84 Z2683 84),Z3635⟩,⟨(R u84 Z1008 84),(R Z1870 u108 108),Z2833,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3912,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1072 u69 69),(R u37 Z1911 37),Z2896⟩,⟨⟨(R u71 Z366 71),Z4007,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1235,(R u110 (R u101 Z2307 101) 110),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z653,Z4083,Z653,Z653⟩,Z1529,Z2554,Z3434⟩,⟨Z864,(R Z1655 u92 92),Z2757,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3932,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1125,(R u101 (R u71 Z1997 71) 101),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z424 65),Z4026,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1279 121),(R u110 (R u106 Z2372 106) 110),Z3241⟩,⟨⟨(R u7 Z714 7),Z4103,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1547,Z2616,Z3528⟩,⟨(R u84 Z901 84),(R u106 Z1749 106),Z2783,Z3824⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3952 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1167 71),(R u57 Z2076 57),(R u57 Z3012 57)⟩,⟨⟨(R u106 Z486 106),Z4045,(R u106 Z486 106),(R u106 Z486 106)⟩,(R (R Z1340 u92 92) u122 122),Z2424,Z3304⟩,⟨⟨(R u71 Z749 71),Z4123,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1569,Z2650,Z3589⟩,⟨(R Z940 u20 20),Z1817,Z2803,Z3863⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3970,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1210,(R Z2218 u108 108),(R u57 Z3117 57)⟩,⟨⟨(R u44 Z553 44),Z4064,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1447,(R u57 Z2490 57),Z3333⟩,⟨⟨Z798,Z4151,Z798,Z798⟩,Z1597,(R u84 Z2692 84),Z3658⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 Z1879 37),Z2843,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3918,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1077,(R u101 Z1934 101),Z2908⟩,⟨⟨(R u71 Z370 71),Z4012,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1245 57),(R u101 Z2316 101),Z3193⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4089,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1533,(R Z2565 u58 58),Z3452⟩,⟨Z881,(R u37 (R u1 Z1666 1) 37),Z2765,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3938,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1132 7),Z2025,(R u121 Z2940 121)⟩,⟨⟨Z443,Z4030,Z443,Z443⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2382,Z3258⟩,⟨⟨(R u7 Z722 7),Z4108,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1553,Z2626,Z3547⟩,⟨(R u84 Z905 84),(R u106 Z1753 106),Z2790,Z3828⟩⟩,⟨⟨⟨Z261,(R Z3956 u76 76),Z261,Z261⟩,(R u71 Z1174 71),(R u121 (R u106 Z2096 106) 121),(R u121 Z3037 121)⟩,⟨⟨Z499,Z4050,Z499,Z499⟩,(R Z1363 u28 28),Z2434,(R Z3311 u124 124)⟩,⟨⟨Z764,Z4129,Z764,Z764⟩,Z1581,(R u60 Z2661 60),Z3613⟩,⟨(R u84 Z950 84),Z1841,Z2807,Z3868⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3975,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1217,Z2222,(R u121 Z3136 121)⟩,⟨⟨Z602,Z4068,Z602,Z602⟩,Z1477,(R u121 Z2519 121),Z3351⟩,⟨⟨Z811,Z4156,Z811,Z811⟩,Z1606,(R u101 Z2732 101),Z3670⟩,⟨Z1025,(R u37 Z1885 37),Z2856,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3924,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1098 u30 30),(R u110 (R u101 Z1939 101) 110),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z392 1),Z4017,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1253 57),(R u110 (R u106 Z2356 106) 110),(R u110 Z3204 110)⟩,⟨⟨(R u110 Z687 110),Z4093,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1538,(R Z2588 u122 122),Z3488⟩,⟨(R Z885 u20 20),(R u101 (R u65 Z1692 65) 101),Z2769,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3943 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1145 7),Z2049,(R u121 Z2944 121)⟩,⟨⟨Z457,Z4035,Z457,Z457⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2404,Z3262⟩,⟨⟨(R u71 Z733 71),Z4113,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1557,Z2642,Z3566⟩,⟨Z909,Z1761,Z2794,Z3835⟩⟩,⟨⟨⟨Z290,Z3962,Z290,Z290⟩,Z1191,(R u110 (R u106 Z2148 106) 110),(R u121 Z3041 121)⟩,⟨⟨Z532,Z4054,Z532,Z532⟩,Z1379,(R (R Z2459 u46 46) u64 64),Z3317⟩,⟨⟨Z772,Z4141,Z772,Z772⟩,Z1585,Z2676,Z3617⟩,⟨(R u84 Z997 84),(R Z1865 u108 108),Z2815,Z3876⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3999,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1222,(R u60 (R u44 Z2233 44) 60),(R u121 Z3143 121)⟩,⟨⟨Z626,Z4073,Z626,Z626⟩,Z1494,(R u121 Z2532 121),Z3385⟩,⟨⟨(R u1 Z823 1),Z4161,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1631 u28 28) u64 64),(R u101 Z2740 101),Z3752⟩,⟨(R Z1046 u5 5),(R u101 Z1891 101),Z2866,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3909,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1058,(R u101 Z1899 101),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z362 71),Z4004,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1227 84),(R u37 Z2287 37),Z3158⟩,⟨⟨(R Z647 u69 69),Z4080,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1499,Z2547,Z3424⟩,⟨(R u65 Z854 65),Z1642,Z2753,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3929,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1121,(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z418 65),Z4022,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1274 121),(R u110 (R u106 Z2367 106) 110),(R Z3234 u64 64)⟩,⟨⟨(R u7 Z707 7),Z4100,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1543,Z2594,Z3505⟩,⟨Z895,Z1724,Z2778,Z3820⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3948 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1161 71),Z2057,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z483,Z4042,Z483,Z483⟩,(R (R Z1337 u92 92) u122 122),Z2415,Z3298⟩,⟨⟨(R u71 Z745 71),Z4120,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1563,Z2647,Z3575⟩,⟨Z932,Z1799,Z2799,Z3860⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3967,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1203 u20 20),(R u44 Z2177 44),(R u57 Z3111 57)⟩,⟨⟨(R Z544 u76 76),Z4060,(R Z544 u76 76),(R Z544 u76 76)⟩,(R Z1391 u92 92),(R u110 Z2476 110),Z3327⟩,⟨⟨Z780,Z4147,Z780,Z780⟩,Z1592,Z2685,Z3644⟩,⟨(R (R u84 Z1017 84) u92 92),(R u37 Z1873 37),Z2834,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1073 u69 69),(R Z1931 u46 46),Z2900⟩,⟨⟨(R u71 Z367 71),Z4009,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1239 57),(R u110 (R u101 Z2310 101) 110),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨(R Z673 u30 30),Z4084,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1530,Z2560,Z3437⟩,⟨Z869,Z1656,Z2758,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3935,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1126,(R u101 (R u71 Z1999 71) 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z427 65),Z4027,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1280 121),(R u110 (R u106 Z2373 106) 110),Z3251⟩,⟨⟨(R u7 Z716 7),Z4104,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1550,Z2618,Z3531⟩,⟨(R u84 Z902 84),Z1750,Z2784,Z3825⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3953 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1169 71),(R u57 Z2080 57),(R u57 Z3014 57)⟩,⟨⟨(R Z487 u76 76),Z4046,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1341,Z2427,Z3305⟩,⟨⟨(R u71 Z751 71),Z4124,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1571,(R u60 Z2652 60),Z3591⟩,⟨(R u84 Z945 84),Z1818,Z2804,Z3864⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3972,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1212,(R Z2219 u108 108),(R u57 Z3118 57)⟩,⟨⟨(R u44 Z559 44),Z4065,(R u44 Z559 44),(R u44 Z559 44)⟩,(R Z1469 u30 30),(R u57 Z2497 57),Z3336⟩,⟨⟨Z800,Z4152,Z800,Z800⟩,Z1598,Z2700,Z3663⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 Z1880 37),Z2847,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3919,Z35,Z35⟩,Z1080,(R u110 (R u101 Z1936 101) 110),Z2909⟩,⟨⟨Z386,Z4013,Z386,Z386⟩,(R u57 Z1248 57),(R u101 Z2317 101),(R u110 Z3198 110)⟩,⟨⟨Z680,Z4090,Z680,Z680⟩,Z1534,(R Z2566 u58 58),Z3458⟩,⟨Z882,(R u37 (R u1 Z1672 1) 37),Z2766,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3939 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),Z2027,(R u121 Z2941 121)⟩,⟨⟨Z446,Z4032,Z446,Z446⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2385,Z3259⟩,⟨⟨(R u7 Z723 7),Z4109,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1554,Z2632,Z3551⟩,⟨(R u84 Z906 84),Z1754,Z2791,Z3829⟩⟩,⟨⟨⟨Z264,(R Z3958 u76 76),Z264,Z264⟩,(R u71 Z1175 71),(R u121 (R u106 Z2100 106) 121),(R u121 Z3038 121)⟩,⟨⟨Z503,Z4051,Z503,Z503⟩,(R Z1364 u28 28),Z2435,(R Z3313 u124 124)⟩,⟨⟨Z765,Z4130,Z765,Z765⟩,Z1582,(R u60 Z2664 60),Z3614⟩,⟨(R u84 Z952 84),Z1845,Z2808,Z3873⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3976,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1219 84),(R u60 (R u44 Z2229 44) 60),(R u121 Z3137 121)⟩,⟨⟨Z605,Z4069,Z605,Z605⟩,Z1479,(R u121 Z2523 121),Z3352⟩,⟨⟨(R u1 Z814 1),Z4157,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1614,(R u101 Z2734 101),Z3677⟩,⟨Z1028,(R u37 (R Z1888 u5 5) 37),Z2858,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3925,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1102 u30 30),(R u110 (R u101 Z1940 101) 110),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z395 1),Z4018,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u121 Z1265 121),(R u110 Z2358 110),(R Z3206 u122 122)⟩,⟨⟨(R u110 Z688 110),Z4094,(R u110 Z688 110),(R u110 Z688 110)⟩,Z1539,(R Z2589 u122 122),Z3491⟩,⟨(R Z887 u20 20),(R u101 (R u65 Z1698 65) 101),Z2770,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3944 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1146 7),Z2053,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z462 u42 42),Z4037,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1319,Z2408,Z3263⟩,⟨⟨(R u71 Z736 71),Z4116,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1558,Z2643,Z3568⟩,⟨Z910,Z1765,Z2795,Z3837⟩⟩,⟨⟨⟨Z293,Z3963,Z293,Z293⟩,Z1196,(R u106 Z2152 106),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z535,Z4055,Z535,Z535⟩,Z1384,(R u110 Z2463 110),Z3319⟩,⟨⟨Z774,Z4142,Z774,Z774⟩,Z1586,(R u84 Z2677 84),Z3619⟩,⟨(R u84 Z999 84),(R Z1866 u108 108),Z2824,Z3877⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4000,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1223,(R u60 (R u44 Z2240 44) 60),(R u121 Z3144 121)⟩,⟨⟨Z628,Z4074,Z628,Z628⟩,Z1495,Z2537,Z3386⟩,⟨⟨(R u65 Z843 65),Z4163,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 Z2742 101),Z3753⟩,⟨Z1051,(R u101 Z1892 101),Z2869,Z3905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458822 ok2458822)
