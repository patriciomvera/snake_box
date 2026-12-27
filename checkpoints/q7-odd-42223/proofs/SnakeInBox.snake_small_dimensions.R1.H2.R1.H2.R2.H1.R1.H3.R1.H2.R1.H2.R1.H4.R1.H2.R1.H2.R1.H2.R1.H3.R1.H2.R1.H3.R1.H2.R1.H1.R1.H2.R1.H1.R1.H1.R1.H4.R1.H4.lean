import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94569274638376) (lf 155653) (lf 155653)) (lf 30239724199971) (lf 56630687899719) (lf 9076870067985174806694)) (node (node (lf 647185) (lf 1695939) (lf 647185) (lf 647185)) (lf 1062946280693907620) (lf 1695943) (lf 15638077617)) (node (lf 100615582834835) (lf 1482805) (lf 53332287332377) (lf 3326235)) (node (lf 106113677910169) (lf 4228309039) (lf 1004422578034032798) (lf 3219847))) (node (node (node (lf 1122437) (lf 105564659515436) (lf 1122437) (lf 1122437)) (lf 8486322024707295297670) (lf 114912455614661) (lf 15638257833)) (node (node (lf 5435957257) (lf 125357748158536) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 1728595) (lf 2056371)) (node (lf 10268893321) (lf 7010591510958326464662) (lf 119311307448473) (lf 3326251)) (node (lf 3615787041520735256611) (lf 35738356162593) (lf 8302034753247350751392) (lf 1597447))) (node (node (node (lf 1368199) (lf 12080242740) (lf 1368199) (lf 1368199)) (lf 97318121824393) (lf 1695949) (lf 9224444023324234498218)) (node (node (lf 5570256915) (lf 123159664394326) (lf 5570256915) (lf 5570256915)) (lf 97318524526761) (lf 50583441154130) (lf 901214)) (node (lf 2214846491) (lf 833265998702641304) (lf 14967070931) (lf 3342663)) (node (lf 55528357437477) (lf 9445602264933327044768) (lf 15772475619) (lf 15436144742))) (node (node (node (lf 110511187435657) (lf 125356540198966) (lf 110511187435657) (lf 110511187435657)) (lf 96218878664867) (lf 7315496973) (lf 1957999)) (node (lf 14295670937) (lf 7084346957107568115856) (lf 9076770979996205891734) (lf 3326217)) (node (lf 14966841503) (lf 499765) (lf 1008927827197329612) (lf 3277151)) (node (lf 125905692598437) (lf 55531042086981) (lf 1044961022799544484) (lf 126454038577176)))) (node (node (node (node (lf 1204357) (lf 11274838056) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 127008023060679) (lf 57731273498665)) (node (node (lf 1302673) (lf 14362894422) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 53331750395977) (lf 1153052362329948336)) (node (lf 118209782161559) (lf 4026966052) (lf 6510288969) (lf 3326241)) (node (lf 106113677893785) (lf 516127) (lf 53332689952801) (lf 1278087))) (node (node (node (lf 11074117765) (lf 11543371820) (lf 11074117765) (lf 11074117765)) (lf 57727112241189) (lf 114912455598217) (lf 128108474212521)) (node (node (lf 2951695242168969035784) (lf 14362001487) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040452263) (lf 6107619411) (lf 1126035161941164210)) (node (lf 119307817394327) (lf 9076653869361651826838) (lf 977398781112287384) (lf 3309873)) (node (lf 11476983971) (lf 35738154827808) (lf 9445746396616225063072) (lf 1695751))) (node (node (node (lf 40133852209157) (lf 123157382692916) (lf 40133852209157) (lf 40133852209157)) (lf 128105521225897) (lf 1925327) (lf 7315693645)) (node (node (lf 1728659) (lf 126458870415456) (lf 1728659) (lf 1728659)) (lf 11879702697) (lf 14832804037) (lf 17248821441)) (node (lf 2080595991) (lf 4228358187) (lf 53332555817045) (lf 3260747)) (node (lf 55528894341157) (lf 581699) (lf 59930162520133) (lf 98966247473176))) (node (node (node (lf 7379382255801213173892) (lf 109964048269376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128654538793122) (lf 14832738501) (lf 13503516619794991923246)) (node (lf 14295670917) (lf 3557187619) (lf 53332287348821) (lf 3244303)) (node (lf 53328528793625) (lf 4362575917) (lf 1826911) (lf 3195235)) (node (lf 99517413499013) (lf 97926681115943859833552900) (lf 56631493189671) (lf 12215091254)))) (node (node (node (node (lf 1335431) (lf 13892911144) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 1646665) (lf 7047258185)) (node (node (lf 1433735) (lf 15302418532) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 12396644407632502292496) (lf 811059)) (node (lf 6715326495144419672198) (lf 30239992635415) (lf 123709622509781) (lf 3162407)) (node (lf 123708011454621) (lf 106115691372703) (lf 436900846807679008) (lf 11543830572))) (node (node (node (lf 13221798021) (lf 123156845821996) (lf 13221798021) (lf 13221798021)) (lf 468400752277372964) (lf 8560262138234951729288) (lf 7315742819)) (node (node (lf 11879456905) (lf 15301640271) (lf 11879456905) (lf 11879456905)) (lf 35737416622125) (lf 14430150867) (lf 16846242010)) (node (lf 1269787) (lf 101717107974297) (lf 6241869907) (lf 3195205)) (node (lf 8338730055520019054755) (lf 141300197744817) (lf 6778806307) (lf 14228185172))) (node (node (node (lf 40134926016521) (lf 12214362166) (lf 40134926016521) (lf 40134926016521)) (lf 8560118005452542083208) (lf 1053962173398220994) (lf 15906726117)) (node (lf 12147990675) (lf 11879686313) (lf 423386749323591750) (lf 3195139)) (node (lf 6375858207) (lf 34088887402522) (lf 6510321741) (lf 3342673)) (node (lf 95119098552483) (lf 1630403) (lf 59930162274341) (lf 13087473688))) (node (node (node (lf 95118293049477) (lf 117660629778496) (lf 95118293049477) (lf 95118293049477)) (lf 33538393350181) (lf 14832738445) (lf 1076488969238724782)) (node (lf 30238247673875) (lf 3691405331) (lf 53332287348809) (lf 3211543)) (node (lf 53330676293657) (lf 4362592303) (lf 6376087639) (lf 3211631)) (node (lf 6641602578041397330052) (lf 117111478853765) (lf 468430992672604198) (lf 13423050824)))) (node (node (node (node (lf 873787397950718084) (lf 125355600674856) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 3837283095438648967176) (lf 15638257893)) (node (node (lf 927837191354318982) (lf 13893173320) (lf 927837191354318982) (lf 927837191354318982)) (lf 4058562945784431853606) (lf 123709085524113) (lf 2023651)) (node (lf 48380659310614) (lf 30239925518358) (lf 123709622509721) (lf 3309863)) (node (lf 123708011454609) (lf 105015575691422) (lf 123710025113761) (lf 12214919222))) (node (node (node (lf 319495) (lf 105565196386356) (lf 319495) (lf 319495)) (lf 97318121824421) (lf 876623) (lf 7181459499)) (node (node (lf 1204243) (lf 117661971955796) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 14430134419) (lf 753724)) (node (lf 10537361549) (lf 106115288703145) (lf 423388948615282714) (lf 3211591)) (node (lf 29140078338083) (lf 869299194036617376) (lf 106993846205060452603936802) (lf 15033491552))) (node (node (node (lf 92919001325701) (lf 13893025846) (lf 92919001325701) (lf 92919001325701)) (lf 3154485291) (lf 7315529805) (lf 15906676909)) (node (lf 12147990681) (lf 106114751733905) (lf 122609976533143) (lf 3285391)) (node (lf 14966595743) (lf 4362575925) (lf 123709890977949) (lf 3244381)) (node (lf 125905692565667) (lf 55530505183301) (lf 486445941139210276) (lf 116558433779736))) (node (node (node (lf 918828892453707908) (lf 13422362691) (lf 918828892453707908) (lf 918828892453707908)) (lf 2213825486369090469900) (lf 647239) (lf 15906709681)) (node (lf 47832447000599) (lf 12148170915) (lf 48934106505241) (lf 3162395)) (node (lf 10625756967207516225552) (lf 35738356211743) (lf 123710025195679) (lf 3309935)) (node (lf 56627600613411) (lf 7822338331541218279556) (lf 9076870068535266394278) (lf 14362574934))))) (node (node (node (node (node (lf 286739) (lf 98967321215016) (lf 286739) (lf 286739)) (lf 56628540137507) (lf 98530627489893313900199942) (lf 1908841)) (node (node (lf 385031) (lf 14227767363) (lf 385031) (lf 385031)) (lf 1062946280693907596) (lf 1827023) (lf 1153052362330144976)) (node (lf 118207768879251) (lf 32988906012708) (lf 5973385289) (lf 3178785)) (node (lf 123705863954585) (lf 4228309023) (lf 1843297) (lf 10200743943))) (node (node (node (lf 11074084997) (lf 11543273516) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 119310502125765) (lf 128108608430249)) (node (node (lf 3288604689) (lf 126457259802696) (lf 3288604689) (lf 3288604689)) (lf 12819226795) (lf 5839167571) (lf 1859795)) (node (lf 12416393367) (lf 9076653869361651925158) (lf 123709622395033) (lf 3178801)) (node (lf 11208532131) (lf 35738289143856) (lf 9445746397716005191840) (lf 1105987))) (node (node (node (lf 1630343) (lf 13893009460) (lf 1630343) (lf 1630343)) (lf 128105521160359) (lf 1794253) (lf 1941613)) (node (node (lf 369322658980085779) (lf 125358687682646) (lf 369322658980085779) (lf 369322658980085779)) (lf 106114751783085) (lf 48384216547396) (lf 901182)) (node (lf 2214846487) (lf 864792845495894168) (lf 16846151899) (lf 3162443)) (node (lf 55528894308389) (lf 1153027619828400288) (lf 15504007331) (lf 10470227992))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 129204227498147) (lf 14027432133) (lf 7449960551)) (node (lf 12147990661) (lf 1466419) (lf 9076798002144061472918) (lf 3178765)) (node (lf 8191210140627843104918) (lf 499757) (lf 1008927827197329564) (lf 3293535)) (node (lf 99517145063557) (lf 55531042021381) (lf 1062975421309026468) (lf 11275567144)))) (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (lf 100616656707747) (lf 7896134315035445444742) (lf 7047274569)) (node (node (lf 1433745) (lf 15033172035) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 53331750395921) (lf 1153052362061512880)) (node (lf 100615985488019) (lf 12416622757) (lf 53332287234073) (lf 3178789)) (node (lf 123705863938201) (lf 4228309039) (lf 53332555735073) (lf 11274616839))) (node (node (node (lf 13221601413) (lf 13892943916) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 128107668971721) (lf 15638012073)) (node (node (lf 10805715085) (lf 14362992726) (lf 10805715085) (lf 10805715085)) (lf 16040583343) (lf 5839151123) (lf 16577781975)) (node (lf 119307280507017) (lf 9076653868811560468630) (lf 1008925627771322520) (lf 3326257)) (node (lf 15235080355) (lf 106115691389105) (lf 1859683) (lf 1105999))) (node (node (node (lf 40134925950981) (lf 125356405981236) (lf 40134925950981) (lf 40134925950981)) (lf 6789194545579406164104) (lf 1794243) (lf 7315693613)) (node (node (lf 10537345171) (lf 126459138850916) (lf 10537345171) (lf 10537345171)) (lf 12953460911) (lf 990910679573217476) (lf 17248813248)) (node (lf 6375596059) (lf 4228358171) (lf 6510321755) (lf 3293515)) (node (lf 55528894275589) (lf 680003) (lf 59930162520101) (lf 100065759117336))) (node (node (node (lf 1207006482650996740) (lf 12885549120) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1417261) (lf 15906480325) (lf 16040943847)) (node (lf 954848893111255172) (lf 3557187603) (lf 48934106603593) (lf 3260687)) (node (lf 53330676293663) (lf 4094074925) (lf 6510338139) (lf 3342691)) (node (lf 125906229502117) (lf 117111747322053) (lf 61029808136231) (lf 12886179904)))) (node (node (node (node (lf 1335443) (lf 116559507521576) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 44535120453701) (lf 7047258153)) (node (node (lf 1433759) (lf 15435874371) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 14027432137) (lf 679987)) (node (lf 7895918115861830975622) (lf 34638307581975) (lf 119311441764553) (lf 3211559)) (node (lf 106113677861009) (lf 105565935550638) (lf 436899747296051232) (lf 12080021511))) (node (node (node (lf 1105927) (lf 125355869110316) (lf 1105927) (lf 1105927)) (lf 468396903785332744) (lf 8560262142083443769480) (lf 7315742763)) (node (node (lf 14026940553) (lf 15302516836) (lf 14026940553) (lf 14026940553)) (lf 35737416622121) (lf 14698586323) (lf 7315628093)) (node (lf 6107127827) (lf 106115288719529) (lf 6241869851) (lf 3227973)) (node (lf 1351717) (lf 141300197744801) (lf 7181492323) (lf 14362001415))) (node (node (node (lf 40134926082057) (lf 13087719478) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 1679437) (lf 15906726061)) (node (lf 14295474323) (lf 106114751766673) (lf 423386749323591702) (lf 3219847)) (node (lf 3468267126628559306774) (lf 34088887336986) (lf 6241820749) (lf 3227987)) (node (lf 99517145063587) (lf 1728707) (lf 486445941139456068) (lf 109961363914776))) (node (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (lf 59926672416805) (lf 15906480269) (lf 17248936173)) (node (lf 47830433718291) (lf 417827) (lf 6510288983) (lf 3227927)) (node (lf 53330676293649) (lf 4362592287) (lf 6376054815) (lf 3244399)) (node (lf 1368103) (lf 125907571875973) (lf 495453140528185382) (lf 1278031)))) (node (node (node (node (lf 2483101701) (lf 126455112319016) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 3837319124235667931144) (lf 128108608659657)) (node (node (lf 1187857) (lf 116561655005256) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 14027399313) (lf 2023635)) (node (lf 48380189523976) (lf 34088551759894) (lf 119311441666201) (lf 3326247)) (node (lf 1335331) (lf 1581121) (lf 141302345474257) (lf 12885426183))) (node (node (node (lf 581639) (lf 12080144436) (lf 581639) (lf 581639)) (lf 92919941079177) (lf 876611) (lf 495455339820105770)) (node (node (lf 1812127763) (lf 123159530176596) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 1744981) (lf 7248511036)) (node (lf 10805813389) (lf 106115288703129) (lf 14967087323) (lf 3227975)) (node (lf 55528894275619) (lf 1153027620231119024) (lf 15504023779) (lf 15301640199))) (node (node (node (lf 110511187370117) (lf 116560447045686) (lf 110511187370117) (lf 110511187370117)) (lf 3020251171) (lf 6241755205) (lf 15906480301)) (node (lf 14295474329) (lf 12953460905) (lf 9076798002144061571270) (lf 3293443)) (node (lf 12819095707) (lf 4362575917) (lf 123709890928845) (lf 3277149)) (node (lf 125906229436579) (lf 55531042054213) (lf 1062977070778040516) (lf 117657945423896))) (node (node (node (lf 139271) (lf 13423370312) (lf 139271) (lf 139271)) (lf 3984766962290204688420) (lf 778319) (lf 17248919729)) (node (lf 84022336846697872777953286) (lf 12148170899) (lf 5973401625) (lf 3195163)) (node (lf 88521357631641) (lf 4362592311) (lf 123710025162911) (lf 3342703)) (node (lf 30239724216359) (lf 8412634141899923931268) (lf 8781695141208057757862) (lf 15033663584))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88858040197222780681601030) (lf 98531217785703672605851654) (lf 7047274597)) (node (node (lf 9961593105864873607174) (lf 14228676692) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062944631225090188) (lf 1958095) (lf 1153052362330144944)) (node (lf 100615985504407) (lf 4026966066) (lf 48933972287513) (lf 3211553)) (node (lf 123708011454623) (lf 516151) (lf 53332690051153) (lf 10201653272))) (node (node (node (lf 13221568645) (lf 13087637548) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 110514274869385) (lf 15638241481)) (node (node (lf 5436088337) (lf 14227767375) (lf 5436088337) (lf 5436088337)) (lf 16040452267) (lf 6107603027) (lf 1859763)) (node (lf 14563877015) (lf 9076653869361651925142) (lf 1008925627905638600) (lf 3211569)) (node (lf 11476967587) (lf 35738289143840) (lf 9445746397716005126304) (lf 1597575))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 1925325) (lf 7315742821)) (node (node (lf 1237139) (lf 126458199326806) (lf 1237139) (lf 1237139)) (lf 11879702701) (lf 50583441154116) (lf 770110)) (node (lf 4228128799) (lf 864792845361676440) (lf 16846119067) (lf 3195211)) (node (lf 55528088969221) (lf 1597507) (lf 8634112179769926238370) (lf 92369177608216))) (node (node (node (lf 110512261243017) (lf 12885450816) (lf 110512261243017) (lf 110512261243017)) (lf 95669055742114) (lf 14832771277) (lf 7449960495)) (node (lf 14295474309) (lf 3691421747) (lf 9076798001593970114710) (lf 3162383)) (node (lf 1318945) (lf 35738221977645) (lf 995415378645057692) (lf 3318163)) (node (lf 125906229469349) (lf 97926090784102505085681668) (lf 1062977070777794724) (lf 11544002604)))) (node (node (node (node (lf 1597573) (lf 109962437656616) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 8486430125394151096454) (lf 7047274537)) (node (node (lf 1695889) (lf 15033983072) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 53331750363153) (lf 1153051262549885104)) (node (lf 118209782145171) (lf 101167217918116) (lf 6510288921) (lf 3309861)) (node (lf 106113677893777) (lf 4228309023) (lf 436900847076180048) (lf 11275395112))) (node (node (node (lf 1351813) (lf 116559775957036) (lf 1351813) (lf 1351813)) (lf 57727649128487) (lf 8560262142083443769540) (lf 1049465172316979368)) (node (node (lf 14026940557) (lf 15033172047) (lf 14026940557) (lf 14026940557)) (lf 1450033) (lf 6107586579) (lf 16577781943)) (node (lf 10805780617) (lf 106115288719541) (lf 1794139) (lf 3350935)) (node (lf 12013887651) (lf 106115691389089) (lf 6913040483) (lf 1695879))) (node (node (node (lf 22541666230281) (lf 126455917625396) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123428) (lf 1925315) (lf 7315497005)) (node (lf 12147957907) (lf 106114751766697) (lf 1761367) (lf 3162371)) (node (lf 4228112407) (lf 4094058539) (lf 6241869909) (lf 3342667)) (node (lf 88253503491431971867082756) (lf 811075) (lf 55531981545509) (lf 105563317338136))) (node (node (node (lf 1207006484530044932) (lf 13893107776) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 33538124898341) (lf 13758931085) (lf 16040943791)) (node (lf 954862087250788484) (lf 450611) (lf 5973401685) (lf 3293455)) (node (lf 35736342700049) (lf 1564735) (lf 6510338135) (lf 3178861)) (node (lf 125905692565637) (lf 125907840344261) (lf 495453140528414790) (lf 1278019)))) (node (node (node (node (lf 1597587) (lf 117659019165736) (lf 1597587) (lf 1597587)) (lf 100617059360931) (lf 44535120437257) (lf 57731139051561)) (node (node (lf 1695903) (lf 15436636262) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 15101206733) (lf 6577340466)) (node (lf 1253401) (lf 34088551858214) (lf 119311441764505) (lf 3227943)) (node (lf 123705863905425) (lf 105565935550622) (lf 123710025212113) (lf 12080701492))) (node (node (node (lf 73735) (lf 126455380754476) (lf 73735) (lf 73735)) (lf 468400752277372936) (lf 8560262142083443753096) (lf 7449960547)) (node (node (lf 14027071633) (lf 15435874383) (lf 14027071633) (lf 14027071633)) (lf 35737416605737) (lf 14295916691) (lf 884828)) (node (lf 1270064574955216914) (lf 106115288719513) (lf 6376087579) (lf 3293509)) (node (lf 24741763391523) (lf 141300197695649) (lf 6913024035) (lf 14362402902))) (node (node (node (lf 79791760605864921497911300) (lf 109963377180726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034107016) (lf 5436448837) (lf 130307900350637)) (node (lf 14295670931) (lf 12953460909) (lf 396364601467912214) (lf 3227907)) (node (lf 10805829783) (lf 32988704620570) (lf 12839366271999406669900) (lf 3342675)) (node (lf 125905424130211) (lf 1859779) (lf 486445941139456036) (lf 10201194520))) (node (node (node (lf 918820095555379332) (lf 125357211287616) (lf 918820095555379332) (lf 918820095555379332)) (lf 59927477755949) (lf 1695823) (lf 16040730801)) (node (lf 30238650343447) (lf 417811) (lf 53332287348761) (lf 3277079)) (node (lf 10625612834976808763408) (lf 532543) (lf 105784551419033653416149022) (lf 3260783)) (node (lf 25841275035683) (lf 125908377247941) (lf 495452590436827174) (lf 1695900)))) (node (node (node (node (lf 4630585349) (lf 98967589650476) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 3837319128084159971336) (lf 128108608659625)) (node (node (lf 2214731785) (lf 117661166649416) (lf 2214731785) (lf 2214731785)) (lf 11879702695) (lf 15101206673) (lf 2023603)) (node (lf 396334361072549896) (lf 105015642841255) (lf 123709622493385) (lf 3195179)) (node (lf 2617548835) (lf 35738356260913) (lf 123709622460577) (lf 12886007872))) (node (node (node (lf 1122439) (lf 13087703092) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 876635) (lf 16040960235)) (node (node (lf 3422740499) (lf 125358553464916) (lf 3422740499) (lf 3422740499)) (lf 11215841098488869093392) (lf 51132995625029) (lf 7248511036)) (node (lf 14832345229) (lf 101716973658265) (lf 14832853203) (lf 3260743)) (node (lf 29140078370853) (lf 1153027620231119008) (lf 15772459235) (lf 15301927012))) (node (node (node (lf 110512261111941) (lf 117659958689846) (lf 110512261111941) (lf 110512261111941)) (lf 3154468899) (lf 7315497029) (lf 130307497500845)) (node (lf 12147957893) (lf 11879653521) (lf 8191327264458147414166) (lf 3326211)) (node (lf 12819095703) (lf 532541) (lf 123709890928797) (lf 3211615)) (node (lf 99517413531813) (lf 46734143692805) (lf 1062977070778040484) (lf 123155503644696))) (node (node (node (lf 253969) (lf 1695811) (lf 253969) (lf 253969)) (lf 130304007577771) (lf 909391) (lf 17248886993)) (node (lf 84023517438318590189256710) (lf 12282388643) (lf 53332287332425) (lf 3244315)) (node (lf 106113677910173) (lf 4362592303) (lf 122610245099679) (lf 3252619)) (node (lf 56628003282983) (lf 8412670172895966150788) (lf 9076843046387410583718) (lf 15302099044))))) (node (node (node (node (node (lf 1106053) (lf 105564391079976) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 98531217821735768159698950) (lf 57731273498697)) (node (node (lf 1187975) (lf 14362001475) (lf 1187975) (lf 1187975)) (lf 1062946280693858444) (lf 1712209) (lf 1071986469257216176)) (node (lf 118208171548823) (lf 3557179428) (lf 5973385241) (lf 3277089)) (node (lf 88521223381137) (lf 516143) (lf 53332690051105) (lf 1277959))) (node (node (node (lf 1155205) (lf 109962706092076) (lf 1155205) (lf 1155205)) (lf 22542605918217) (lf 119310502125705) (lf 15638241449)) (node (node (lf 5436219409) (lf 14228774996) (lf 5436219409) (lf 5436219409)) (lf 12819226791) (lf 5704933395) (lf 1728691)) (node (lf 88520954929289) (lf 9076626847213796245654) (lf 1008925627905638552) (lf 3260721)) (node (lf 12013838499) (lf 35738289045536) (lf 9445746397715736690848) (lf 13422878792))) (node (node (node (lf 22541666164741) (lf 117659824472116) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289445) (lf 1794255) (lf 7315742765)) (node (node (lf 1269907) (lf 125359358771296) (lf 1269907) (lf 1269907)) (lf 106114751783081) (lf 14564368581) (lf 7382745150)) (node (lf 6375612447) (lf 4228358195) (lf 1810525) (lf 3244363)) (node (lf 29140078338053) (lf 565315) (lf 1876069) (lf 94568200896536))) (node (node (node (lf 6198790635083801870468) (lf 13087801408) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128654538801323) (lf 14027432077) (lf 7449927727)) (node (lf 14295670941) (lf 434227) (lf 1777753) (lf 3211535)) (node (lf 35736342749209) (lf 4362575925) (lf 1008927826794610844) (lf 3342687)) (node (lf 125905424130181) (lf 97926681079912863791333380) (lf 1892455) (lf 12080873524)))) (node (node (node (node (lf 1204359) (lf 11274936360) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 8486466157489704943750) (lf 57731273269289)) (node (node (lf 1302663) (lf 15301640259) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 12396576851988690042896) (lf 811091)) (node (lf 118209782210711) (lf 1499191) (lf 5973286937) (lf 3326245)) (node (lf 123705863938193) (lf 106115691372719) (lf 436900847076180000) (lf 11543085063))) (node (node (node (lf 1613957) (lf 117659287601196) (lf 1613957) (lf 1613957)) (lf 57727112241161) (lf 8560226109437932765320) (lf 7449976939)) (node (node (lf 10805715081) (lf 15034081376) (lf 10805715081) (lf 10805715081)) (lf 26941189365801) (lf 102157552558725185994768402) (lf 16577650871)) (node (lf 7969822190145161576584) (lf 101717107974313) (lf 6376104027) (lf 3178821)) (node (lf 15235113123) (lf 141300197744825) (lf 7181475939) (lf 14227767303))) (node (node (node (lf 40133852274697) (lf 105565330604086) (lf 40133852274697) (lf 40133852274697)) (lf 8560081976655523119240) (lf 1925339) (lf 13429720636300764741676)) (node (lf 14295441555) (lf 97318390276241) (lf 52232641372183) (lf 3187075)) (node (lf 6375596055) (lf 34088887402538) (lf 6510321749) (lf 3178833)) (node (lf 88255274414894044026257412) (lf 1614019) (lf 59930430971973) (lf 10201096216))) (node (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (lf 59926403964965) (lf 15906611405) (lf 16040911023)) (node (lf 1237015) (lf 3691405347) (lf 48934106603545) (lf 3326223)) (node (lf 53328528744465) (lf 4362592311) (lf 6510338079) (lf 3309933)) (node (lf 125906229436549) (lf 125908377215173) (lf 495453140528414758) (lf 1597596)))) (node (node (node (node (lf 1597603) (lf 123156577386536) (lf 1597603) (lf 1597603)) (lf 127005338427555) (lf 3837319128084159971396) (lf 7047028777)) (node (node (lf 1695919) (lf 13422420040) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 15101206729) (lf 2056439)) (node (lf 18143619768329) (lf 34088551858198) (lf 123709622509769) (lf 3260711)) (node (lf 123708011454617) (lf 105565935485086) (lf 141302345490653) (lf 12214255623))) (node (node (node (lf 188423) (lf 100067638165556) (lf 188423) (lf 188423)) (lf 468400752277356552) (lf 876621) (lf 7449960491)) (node (node (lf 7674638256168252833928) (lf 15436734566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 14698602707) (lf 884796)) (node (lf 119857371898002) (lf 101717107875993) (lf 6107586587) (lf 3342661)) (node (lf 55528088969251) (lf 141300197630113) (lf 7181459491) (lf 15033171975))) (node (node (node (lf 92918464454789) (lf 12214460470) (lf 92918464454789) (lf 92918464454789)) (lf 1400875) (lf 6241787981) (lf 15906676941)) (node (lf 10537345157) (lf 11879686289) (lf 423386749323493398) (lf 3252619)) (node (lf 12819112095) (lf 34088216248346) (lf 123709890978005) (lf 3178845)) (node (lf 99517413499043) (lf 1613893) (lf 468429893160960036) (lf 13892780056))) (node (node (node (lf 918828891648401540) (lf 126456722931776) (lf 918828891648401540) (lf 918828891648401540)) (lf 59927477723173) (lf 663631) (lf 17248919785)) (node (lf 47830836387863) (lf 12282405043) (lf 5973401673) (lf 3326231)) (node (lf 10625756950164884619280) (lf 35738356211759) (lf 123710025195735) (lf 3285391)) (node (lf 30239321546787) (lf 125908377182341) (lf 9076870068535266394310) (lf 14228357204)))) (node (node (node (node (lf 4630814725) (lf 100067101294636) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 3837319128084159954952) (lf 15638257865)) (node (node (lf 3288473609) (lf 123158724870216) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 8265082710607389065360) (lf 2056403)) (node (lf 48380659310600) (lf 135802505322663) (lf 123709622493337) (lf 3309867)) (node (lf 2886000675) (lf 35738356260897) (lf 9445746397716005191888) (lf 548871))) (node (node (node (lf 1237127) (lf 109963242962996) (lf 1237127) (lf 1237127)) (lf 101716705222823) (lf 12175328519692063703106) (lf 16040943787)) (node (node (lf 5570224147) (lf 126458065109076) (lf 5570224147) (lf 5570224147)) (lf 11215908654132681342992) (lf 414379549934633028) (lf 7449862207)) (node (lf 990879889489084556) (lf 106115288604825) (lf 16846135515) (lf 3293511)) (node (lf 24741763391493) (lf 1153027620231053472) (lf 15369789603) (lf 15435874311))) (node (node (node (lf 92919001391241) (lf 123157516910646) (lf 92919001391241) (lf 92919001391241)) (lf 10994736874783114616866) (lf 7315628109) (lf 1067481769849749676)) (node (lf 14295441541) (lf 12953460881) (lf 9076798002144061571222) (lf 3350935)) (node (lf 14966579351) (lf 4094074925) (lf 123709890863261) (lf 3244383)) (node (lf 95119098552453) (lf 55530236715013) (lf 8707908163813707907236) (lf 125354526933016))) (node (node (node (lf 385041) (lf 1597519) (lf 385041) (lf 385041)) (lf 792728653582860428) (lf 1712335) (lf 17248886961)) (node (lf 84023517546408279781031942) (lf 12282388627) (lf 6510288981) (lf 3277083)) (node (lf 123705863954589) (lf 4362592287) (lf 1008928926708908190) (lf 3187075)) (node (lf 56628540153895) (lf 1630279) (lf 9076870068535266164902) (lf 15436316774))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ea466c3ef0995 0xc5a467c8b909e6 0xc52468c4d30d26 0x7fc2f788d38d22) (w 0x1136226801891ab 0x235e310821304a5 0xc3246cc191077d 0x36c3f848db83ba)) (q (w 0x1b943bf872291bb 0x28c46fc085057a 0x238e1ae86b691c3 0x1b72472c33f0785) (w 0x1ada473c0050dbe 0x1df43a348e98c86 0x23ae002843f0daa 0xc0a476c2e50609))) (q (q (w 0x1b5c36a48ef85ce 0x1b9a36bc0050dab 0x1404286d10f02 0x23ce0e085d491e3) (w 0x169247ac3390775 0x5c41d248f7893a 0xa0c0d2826891f3 0xb9c18248fb850e)) (q (w 0x19640f585dc91fb 0x24061eb84c291ff 0xc52481c4b109c9 0xb541df490583fe) (w 0x24260d48220920f 0x7261b581c90605 0xc0a485c06f016d 0x1b7c377490d837a)))) (q (q (q (w 0x151c35a46df810a 0x243e30688a28ddf 0x2272488c4b109b5 0x7fc2f7491389f6) (w 0x245e25884de922b 0x163a48cc5690d81 0x12c4270491b8ada 0x247e1bd83a2923b)) (q (w 0xc8c193815d0225 0x1b9c3c087449243 0x1b12491c085087e 0x1a942f04925870a) (w 0x1c5e3bb8716924f 0x942494c2db0d15 0x24ae314833d03ca 0x24b619d833d100d))) (q (q (w 0x1a12497c6251095 0x65c097493185b6 0x125c2d449338a46 0x1ec44538098926b) (w 0x22164428018926f 0x24e619e833f1071 0x1c7249dc1dd1065 0xb6c410471d8f02)) (q (w 0xce4125493d85a2 0x1bea49fc2cd03ba 0x1b2434646fb8f02 0x250632c82d5092e) (w 0x250e27684a30985 0x10cc218846307f9 0x251e17c830c928b 0x2624a4c1d30619))))) (q (q (q (q (w 0x1204219494b858e 0x83c129494d88fe 0xe3c190494f858e 0x254e0ab809892a3) (w 0x255610582fd0641 0xe3c4abc69d0651 0x2566107895192a2 0x9fc140847300e9)) (q (w 0x256e172830688e7 0x25761e783d10861 0x18142eb495f8032 0xbf419349618b5a) (w 0xfbc2f049638416 0xb340ee825492cb 0x25a632586b692cf 0x25ae20486ab09c1))) (q (q (w 0x94239ec7770e79 0xb4412a496d8426 0x75c186496f83ba 0x25ce2dd85da92e3) (w 0x9524bac1d504a1 0x2624bbc2d103c2 0x68c12a4979841e 0x148c2d4497b84a6)) (q (w 0x15b4362497d892e 0x26062a784c492ff 0xd5a4c1c2db0771 0xd7c40f46398c72) (w 0x261e3158252930b 0x17724c4c745087d 0x1024272498b8b7e 0x263e3578324931b)))) (q (q (q (w 0x17924c8c2e7060d 0x26560f089938cb2 0xfbc2ed499787de 0x259e19c89669333) (w 0xc5a4cdc2a704a5 0x1a4c261499d870a 0x105a4cfc505060a 0x134a4d0c41b0142)) (q (w 0x18d42e949a38946 0x67410249a58c5e 0x1a8c2fe49a7844e 0x102a4d4c40912d6) (w 0x1b424d5c40f0c46 0x16b42ea49ad8f02 0xb9c1ac8302935f 0x42420484e09363))) (q (q (w 0x1b3c3a1843e9367 0xb7c16580988d9f 0x16c1f88430936b 0x19442de85da936f) (w 0xb2616480989373 0xe924ddc3690d6d 0x41404c49bd82ca 0x19ac2e085f6937f)) (q (w 0x79c1fb85e09383 0xfbc30d85e09387 0xfd426549c58b76 0x27260f38250938f) (w 0x8ca4e5c36b0605 0x17f24e6c1ff0c1e 0x16ec35584090c36 0x27460848326939f)))))) (q (q (q (q (q (w 0x1784235802507f1 0x270c0f382510bba 0x2436173890c93a7 0xfcc2f049d586be) (w 0x14c287811a93af 0x7ec1c0831493b3 0x1b4c373808513b7 0x3c407a80050da2)) (q (w 0x1cc14346d385da 0x277e0f985f093bb 0x1b6621f86d90e91 0xd6c1d147498eb6) (w 0x27860df82368eb7 0x92a4f1c62b0d19 0x95c1aa49e5824e 0x1772098c2850262))) (q (q (w 0x14c08f49e78c3a 0x13124f5c50513d3 0xdb419149ed87ae 0x27c6084832493df) (w 0x13f44f9c3db0989 0x175c34784c293eb 0x27e60f9823093ef 0x13824fdc5870231)) (q (w 0x16b42e949fd8212 0x1d1e3a3843e93ff 0x1772500c10d064d 0xce41864a038c32) (w 0x1a863508a0583ca 0x281e1f686250bb5 0x1b4a504c4a30981 0x1b4e08f8119009a)))) (q (q (q (w 0x1a32505c2130645 0x70c4d84a0d8926 0x28462d685ec941f 0x262373c6e70109) (w 0x17c2169c2d30586 0x3e418b4a138802 0x285e0fc85f0942b 0xc1e18386930981)) (q (w 0x23f24ffc3db13fd 0x3c44784a1986c2 0xb944e54a1b81ea 0x287e2a784c0943b) (w 0x1802510c0650861 0xd8435c4a238d46 0x137c21384e4944b 0xc941538952884f))) (q (q (w 0x123420e4953864e 0x28a61ac8304944f 0x1d3421f4a2b85ce 0x8409680688e9b) (w 0x12dc2bf40af815e 0x2562096c4e109c6 0x3c408d49598666 0x28be0328252945b)) (q (w 0x12399c77d0e65 0x94a366c77f0d9a 0x28ce16e8a3180c6 0x28d62dd85bd0ce1) (w 0x158a02ec05d1391 0xf0a2b1c5670886 0xdac35c456785b2 0x28de22785609393))))) (q (q (q (q (w 0x289251cc4a309a9 0x11fc3454a3b8a8e 0x16f42ee4a3d890a 0x29063138a3f8ca2) (w 0x4ba521c05f016d 0xb644a54a458212 0x243e487880c9297 0x291e1e783d10859)) (q (w 0x243c30b860b1035 0x29261b68904921f 0x292e1c8838f0131 0x10b2526c6611231) (w 0x136a232c46908ca 0x1b0a29ec53d0a76 0x29461b68a4f8cc2 0x1a34237863d08a1))) (q (q (w 0x83c191463d8d16 0xc8c082897894a7 0x151c35c4979864a 0x7842dd85de94ab) (w 0x17262e486948bbf 0x295e25184ed097d 0xff252cc36d077d 0x291c31e43fd879e)) (q (w 0x291e36483c28c7b 0xb9418a4a5b85aa 0x242e24d890a94bb 0x297e22084470ac1) (w 0x298627f84ed1181 0x1f72531c2e51209 0x242a532c4ff0a0e 0x17c2485c2d5031a)))) (q (q (q (w 0x1ddc37544cf899e 0x7fc4e788348dd7 0x10242714a6783e6 0x1a6c2714a698d56) (w 0xf449944dd89ba 0x2241cc44e3807e 0x1dfc38149338116 0x2140ba87038dca)) (q (w 0x16ec355860094d7 0x1ed42b484dc94db 0x1c0e381808494df 0x29c62b985711245) (w 0x1372539c3410785 0x141c1834a758212 0x1abc087832494ef 0x13b428387da94f3))) (q (q (w 0x11c4013807894f7 0x1ddc3834a7d9486 0x1e043b847078e4e 0x1c9e21f86690e8a) (w 0xe4e1ca80930725 0x1bf21cac5690d89 0x1b5609a80050daa 0x9a23a2c54f1449)) (q (w 0x1cb43b54a7f8c7e 0x1b7600285b90dba 0x262540c13506a9 0x23b2162c2d7058a) (w 0x153c35a42d786c2 0x1dfc3b6864e9507 0xc923a1c43f0e86 0x16fc0d8476d821a))))))) (q (q (q (q (q (q (w 0x4c6098813e950b 0xc1e2a784ff060d 0x1ada543c3db0bb1 0x2a2e3218a8986c2) (w 0x106a546c2630501 0x190c5414a8f87b6 0x2a4e134827e9523 0x1254ac6c9077d)) (q (w 0x113c54946d18da2 0x3b409b800b005a 0x292c037813f018e 0x25f2063c38f0722) (w 0x26b437840ed8d92 0x25f607e8137800a 0x2882375c6eb0109 0x3e426949ad8812))) (q (q (w 0x10242fb4a218946 0x16b42f74a938d56 0x7ec31a8726952f 0xdb448283150d86) (w 0x2ba46cc6c911b2 0xf4420640af807a 0x19c62428670881b 0x103a205c3d10815)) (q (w 0x120c2c0440f87a2 0x17161ea85c48b03 0x15fa1fdc3cf07f5 0x2984467457f8906) (w 0x8860208220919f 0x87a10ec0410439 0xa84484421f8082 0x44601f81109213)))) (q (q (q (w 0x127a089c03f0225 0xf4034449f88fe 0x19e01e806680d3 0x25c21fcc3cf07f1) (w 0x121451a4a6185f2 0x3f601b80fc946b 0x124207fc03701fd 0xec201449188ee)) (q (w 0x101601d84048807 0x152203c03b080d 0xf1c1f24055806a 0xfa61e383e887cb) (w 0x19a22bac47b0ae9 0xf1c1f3466988fa 0x123e23b848e87cf 0x12ba2dcc3cd0b71))) (q (q (w 0xe410344af8796 0x3ee01b80fa840f 0x822102c0390409 0x19449542098072) (w 0x250631289409257 0x25da4a7c333129d 0xbb44ce49778c4e 0x26ae1e889aa933b)) (q (w 0x269a4d7c605135d 0x14844db49a7806a 0x3b60cb80ec936f 0x28ca2efc61d0bbd) (w 0x1aac4d44a338c56 0x28862778a209353 0x28224a2c95d1289 0x11f4393495d89da))))) (q (q (q (q (w 0x274e00689d28e4f 0x18f250dc0371435 0xcdc4bc463d947a 0x1636d800492f3) (w 0x21236dc6e90109 0x1bb404246e58dca 0x10fe3a5843e810b 0x12ba374c755095d)) (q (w 0x1da42dc44af8ea6 0x16e63b585b88ddb 0x1c4237cc77f0df1 0x1dfc37247118efe) (w 0x1cc63c087308dcb 0x2622368c7810da1 0x1e04376474b8f02 0x1cee3be873a8ddb))) (q (q (w 0x1c52379c77d0de5 0x1df425747158efa 0x1d4e3bb8774895f 0x1d8a39fc7650e7d) (w 0x1d9439a47558eca 0x163b280048e6b 0x10fa042c7650109 0x1cb4370443f8eca)) (q (w 0x1bde39686f68dc3 0x1c22380c72d0e01 0x1cb438747098e5a 0x1c6e396871a8e1f) (w 0x1caa390c72d0e41 0xf5400c472b8e5a 0xf3e1e7801887ab 0x621e9c3d30031)))) (q (q (q (w 0xf4400c43c5878a 0x112e225801887a3 0x62396c7a10031 0x220400c476390fe) (w 0x1da643d80188ecb 0x623b5c8250031 0x224400c47759016 0x1df63f780188eef)) (q (w 0x623bfc8950031 0x20f400c47819112 0x1fbe43380188f43 0x62405c8530031) (w 0x223400c47d18fa2 0x5600a84508033 0x1142006c00d08a1 0x1e942284017802e))) (q (q (w 0x100e1e4840288a3 0x101a202c3c90809 0x11e420144078792 0x101623c84048807) (w 0x1d92203c479080d 0x120420647658f5a 0x102e240840a881b 0x2422207c481081d)) (q (w 0x1e8c1e247a58082 0xf4602183d0878b 0x1d8a396c0330e59 0x1eb422847638f56) (w 0x209624089aa88a3 0x1daa3b4c7a70ed1 0x1e343ba476b8f22 0x1dde3de87768eeb)))))) (q (q (q (q (q (w 0x1dfa3bec7890ef9 0x1ed43c0477f8f82 0x1e263d888848f03 0x1fba3d0c7950f41) (w 0x1e6440547ef8f3a 0x1f463c287d09017 0x1d200cc7b90031 0x543c4483d8056)) (q (w 0x17ec34c85fe90a7 0x17fe17283168bf7 0x219e3f181c30ff9 0x1a5243dc5b10d29) (w 0xbac36b487f8b5e 0x126c05b42e985d2 0x1aac206488180c2 0x1f6a442c4dd09be))) (q (q (w 0x1f4a444c4f70a1e 0x22aa444c8891226 0x13ec3c0488d89e6 0x223445748918fa2) (w 0x225616a8a94911b 0xf161e2876311e1 0x15d405186df0ecd 0xe8c35c81470a5e)) (q (w 0x205a484c6c5074a 0xd3a489c8c70c26 0xfe24c4c2ed04b2 0x26ae2f085dd08d6) (w 0x2a560fb81b50465 0x286a1eec3dd0989 0x1bf409a4a9983ee 0x26261c089888dfb)))) (q (q (q (w 0x214a54cc1fb1531 0x543be4853802e 0x2a6418a4a9b802e 0xe141768a9d933a) (w 0x2a8615a875a953f 0x1372551c6a309b5 0x3bc4ce4aa587fe 0x2143bc8668954f)) (q (w 0xd5c14886371553 0x343f74aab8d86 0x1e82556c017002a 0x2abe00b8015001a) (w 0x30a558c4a70981 0x11c1194ab381e2 0x288e51184e4956b 0x2ade026816f023d))) (q (q (w 0x2ae62b5856f1245 0x27da55dc13506ad 0x2afe30a8abd87b6 0x1824560c5ad0be1) (w 0x1cec2024ac383fe 0x122455c4ac58db6 0xf6c2eb4489891a 0x2b2617b830c958f)) (q (w 0xc9c0ae80c50225 0x3bc08d4acb8646 0x2abe4218aae959b 0x1d3a567c37512fd) (w 0x1752568c48f0d9e 0x1b6a569c5ad0c12 0x17da56ac37d06fe 0x46a56bc3ff0cc2))))) (q (q (q (q (w 0x2a6a56cc037006a 0x21b45564a9b801a 0x7cc077832a955b 0xef41c882d295b7) (w 0x344294add8786 0x2b7e1c486c490a7 0x2b8619383af0655 0x2b8e25285490981)) (q (w 0x26d2572c36d0d85 0xdd43624ae78722 0x2bae33085f895d3 0x173634a85cd0985) (w 0x6dc0e286d1094e 0x2bbe2b78ade95db 0x2bc61e583cd0d29 0x2bce23e847b0d81))) (q (q (w 0x5e257ac0bb0da9 0x51c3624af78e06 0x116c1f34af9828a 0x1b4425384c10986) (w 0x2bee37286e70e5e 0x2bd256fc14f15bd 0x4dc07f4af58a6a 0x2bf625184a7026f)) (q (w 0x12942a4856b0a71 0x129429784c08a73 0xaec0b683a695ff 0x2be456f81189603) (w 0x2c163ae85749607 0xdc615983710745 0x402380ff0235 0x1bac39786f507ce)))) (q (q (q (w 0xe92583cad90dca 0x130a584c16706e6 0x15d2585c3cb078e 0x28543628b0d95fe) (w 0x24145554b0f870a 0x4d2588caf3070a 0x2c3c1044b138df6 0x130a58ac7130eba)) (q (w 0x2c5e3a584c108b6 0x2c66023801f046d 0xf9a58dc45d0989 0x239c39782f310f6) (w 0x1a5258ec74d0d9e 0xf5435446398c72 0x11c08f4b1f87a6 0x115c22a84c49643))) (q (q (w 0x2c9624785929647 0x2aac593c5b50be1 0x163a555caf305e6 0xbb44284b298a92) (w 0x14c1194af195e2 0x2cb614786c29657 0x231a597c3751541 0x1f42598c83103d6)) (q (w 0x8d2599c0d101c6 0x5a59ac2310036 0x47a59bc1d713ba 0x46259cc04d02da) (w 0xcb41864b3b829a 0x6dc2ea4b3d85ee 0xe341c586e6967f 0x2d0e0b883a89683)))))))) (q (q (q (q (q (q (q (w 0x8c25a2c4970b49 0xe1c15786c3052a 0x2d2615b8236968f 0x216a429c8a710a5) (w 0xdb41c283b9065a 0x226c49a88ba9697 0xbd436b49358a1a 0x2d3e05d8354969b)) (q (w 0x2bb25a8c383062d 0x8d2576c1b7169a 0x8da5a9c237033a 0x1aa5aac047038a) (w 0x96c13d827908c2 0x16fc2f1406b836a 0x17c213dc3f904f3 0x7dc11844618806))) (q (q (w 0x11c4f04b57836a 0x2d665ab86d713c3 0xcb41e18ae70779 0x2c4458986e695cf) (w 0x1b1457f899d01e2 0xbb41c2831503f6 0x1b142b488f695ff 0x3fa47bc36d1496)) (q (w 0x1aac4c64b5b9286 0x223c3dd8922931b 0x24042f14b5d9162 0x2b6458589229203) (w 0x16ec30d85dc96bf 0x1acc4f685e296c3 0x16c459f4b638c86 0x2d961768b0e967f)))) (q (q (q (w 0x2d9e1e583c7097d 0x16325b4c2fb1015 0x1f925b5c47708f6 0x76c5b6c76b01a2) (w 0xc345b7c1ef03d6 0x2dce19682f716e3 0x625bac0530839 0x2dde3fd80d101c6)) (q (w 0x2a741c183811245 0xd425bcc04d008e 0x3fc0a68b7b8292 0x250c34984a716f2) (w 0x1bdc39783e70986 0x141c585874d0d9e 0xc4c1a84b79808e 0x22e41b6898e96fb))) (q (q (w 0xbd405d80f306ae 0x1b4419682f704be 0x1b4c373885b0e3a 0x47c0778047009a) (w 0x229444187af0232 0x1d263a485548da7 0xbdc1dc8a7905a5 0xdb41c2885b065a)) (q (w 0x226a4c7c7b1114e 0x14c20d4b7f8a1e 0x2e0e1ba86c29703 0x19fc31289dd07f1) (w 0x2e162df85e30bba 0x2e0a5c3c62f1705 0x5b41d44b8988fa 0x222c4914b8b8576))))) (q (q (q (q (w 0x2e2c5af4b8d8f6e 0x15345c38b091712 0xdc435b86b908be 0x17525c7c50706ba) (w 0x2d6a576c5af15da 0x2bb457d83e70006 0x47c39886f3008e 0x1b9c36d89eb0232)) (q (w 0x1b0a001c50715ee 0xa332c3870cca 0x141c581866515fe 0x1c4c33182088007) (w 0xbd41a686d10c76 0x174c25e869505da 0x21a21a6c5af16aa 0x177425e8625083e))) (q (q (w 0x38c3f785bf1202 0xd3443a865901a2 0x2d4c11a82370366 0x13408f80a3014a) (w 0x1e6c432886b0006 0x2bb628386650fd6 0x128c4a180f31639 0x47c36280470aea)) (q (w 0x5e41c389eb0232 0x1c242838b0316be 0x2d6e3a5875d0e9a 0x129c34a85ad1629) (w 0x2e465aa86d705ea 0x250c3498b0f01fd 0x73c0008b190986 0x2d4c11a82371722)))) (q (q (q (w 0x13408f811b0146 0x1c3c3ae8b5b00fe 0x1d343a587470dee 0x154c387cb0315da) (w 0xc0435a854f0a9a 0x1e6c432886b0a0e 0x1fba576c3631042 0x3440718b630b7e)) (q (w 0x129425f4b9383d6 0x1b2e2c186ca972b 0x1345a980a3023d 0xf8c3a68b5b11ce) (w 0x130426284a5094e 0x191432486cb0a0e 0x2bb43598b9310ea 0x141c1b188210fd6))) (q (q (w 0x2bb63cd886510d6 0x3440718b850fdd 0x1914410887503d6 0x2d3a5c2c6430c8e) (w 0x9bc0df88e705ea 0x8d411b8b910c9e 0x47c08d80a316a6 0x2c0c5ad807f009a)) (q (w 0x1d1c3a5874d0a0e 0x2e145a7c43f0ede 0x153c22f854d0fd6 0x1e6c57686b70d72) (w 0x2bb65c7886b10ca 0x7fc1ab8b131629 0x95c176838501e2 0x19645b9828110be)))))) (q (q (q (q (q (w 0x8dc1a681b3118e 0x46c0518b53046a 0xc332804d023e 0xe6c41882d51606) (w 0x141c56c843b0872 0x18dc37d8aba962b 0x2c563648b149577 0x231c5b98b6510bd)) (q (w 0x28c5a982351722 0x2d6c03f804d023e 0x1d2c3a3875d1606 0x2c2c56c839b115a) (w 0x2c545b2c6c90a0e 0xd8c2a7854d0aa6 0x276258ac6b70d6a 0x1b6c58386f301fe))) (q (q (w 0x2bbc3328aff160f 0x13144ae8ab7094e 0x10e42838ad90982 0x16fc5b14aff886e) (w 0x1b244638b3116ee 0xd8c283864515fe 0xd5a57fcb150d66 0x248c09a838704ba)) (q (w 0x193c1f18aef11ce 0x1d3421f87010ede 0x11745b28b6b156e 0x131434984a5094e) (w 0x141c5b38ad90982 0x2e1617685c896cb 0x15ac29c834b0d89 0x20c15f82348697)))) (q (q (q (w 0x239c01a803900f6 0xafa29cc74d0e56 0x2e46042872b8e52 0x2d925cbc38506ad) (w 0x2c541b186b315fe 0x2d961c286c295ff 0x2dcc361838510bd 0x18bc32286c9118e)) (q (w 0x222c5a74b998c8e 0xe6c36487b7115a 0x153c22f854d1732 0x2bb458a8aff0d72) (w 0xd745c386b695db 0x14bc5744aff90de 0x117c57f874d162b 0x2e2c35b86b90dbe))) (q (q (w 0x21bc1ae83711612 0x2bfe45288830f5e 0xbd44ec80bf0d29 0x174c5aa86d107ca) (w 0x2c425cccb3f0b5e 0xbb44ce80f1026a 0x2e6445e8b7310b6 0x1ca437f872f057e)) (q (w 0x21437586e50dce 0x229444187af156e 0x1994577850d0736 0x2e6652583b89623) (w 0x226c42d890b065a 0x2cd40228053153e 0x161c14a828f023e 0x1b7c1c386c50d86))))) (q (q (q (q (w 0x229c44187af156e 0xb5457788a50f62 0x1fdc588874d1217 0xd8c2a8854b105a) (w 0x229444186b70d6a 0x263c45c4b118a1a 0x263e36086c30ada 0xa1c196806f1731)) (q (w 0x8c454f81b310b6 0x220c14a828f166a 0x2e6645287b1114e 0x2dcc42d82ed1209) (w 0x19a455c8649117a 0x1ebc5cc80850ef2 0x1fdc32188a51106 0x20b416a8b4b0c5e))) (q (q (w 0x263c5a586c5156e 0x2bbc1b1882d05aa 0x18bc4c7882c9697 0x2d341a7498f8c8e) (w 0x2d1c12c81b5037e 0x2adc36f41b5870e 0x1d1c485882d036a 0x152c3fb898f0e9a)) (q (w 0x2c445a586b908be 0x1b2445d850d15de 0x1ebc44188a515fe 0xd8441c41b595da) (w 0x3fc08e490b86ba 0x131455b8b06931f 0xd1c34a84a70a0e 0x1b04361856d070a)))) (q (q (q (w 0x18bc31886450cca 0xd844208793086e 0x2aaa576caef0a9e 0x4d4473838703ea) (w 0x129c1f18b5f0806 0x13144ae8ab713ea 0x1c042838aef0982 0x1d0c3a587390e9a)) (q (w 0x1ca415f8b529557 0x1ca637380850da2 0xd2c5768b1b1555 0x1b24424854f0d6a) (w 0x242c3c9883b1082 0x2aae283836306c2 0x2e2c5c1862f1245 0x20e457fc3711612))) (q (q (w 0x117c2a688490d92 0x1e4c41d88410a9e 0x2aac47e86b70d72 0x2c1e50c88449557) (w 0x248a0dac1b51556 0xe8c3178af90576 0x15341ba8b83074a 0xdc435b86b908be)) (q (w 0xd743ea87830f9e 0x2e5a588c7cd1557 0x16fc5994b4785da 0xe145b987ca969b) (w 0x18bc32286c30fbe 0x239c0cd8b329707 0x129c3a1874d07c6 0x1f3c26284c108ba))))))) (q (q (q (q (q (q (w 0x2e0c599c7d50f06 0x1ad41b1834b0f86 0x29943ee854f0d72 0x7144fb4b998d92) (w 0x7ac1864b9b87c6 0x2c465cc8b10973b 0x2c445ccca190f91 0x17e20dac1b50fb2)) (q (w 0x2c4635685c30432 0x2c244914b9f8c3e 0x153c35c4ba186e2 0x1e6c38788209747) (w 0x15342a9886b10ca 0x1ad41ae83630a9e 0x1c3e28383010d6e 0x2a0634984a71501))) (q (q (w 0xd4c5d2c3a1023d 0x1b5c09a80471632 0x130c34a82f305ea 0x1b6c37586ff1502) (w 0x18c4319850715b2 0x1acc21c843b174f 0x16c436b4ba98a9a 0x15345af4bab8e8e)) (q (w 0x2c241b88b8b0aa6 0xdc45848ba90a0e 0x2e265c486b31716 0x125c24a827b0fdd) (w 0x7ac2d280d101c6 0x191436088750ad2 0x20845a786430c5e 0x21943cd87eb10e6)))) (q (q (q (w 0x1acc0da8b8910d6 0x154c2a6854f0e1e 0x189420b889684f7 0x16fc2f185dd07ae) (w 0x225e23c847703b6 0x225c06880e30ec5 0x225e5af87f30ec7 0x16ac2dd85ed1169)) (q (w 0x2d725c4c47d08f2 0x2e2c1b88b09112e 0x27ac5bc48978a0e 0x2d76283811f0232) (w 0x5e63a6870902f2 0x11c12d82f511cd 0x50408d835306a2 0x141c5ae8143028a))) (q (q (w 0x2ec08d425b8e9a 0x6fc47382f506aa 0xadc5a9823704de 0x1d3412d8179009a) (w 0x21ac432879b02f3 0x9ec3258647112e 0x1acc2a7854d0aa6 0x96e38786430a0e)) (q (w 0x1b5c0fa825d0341 0x1a4c34784a70ba2 0x2d9c26084c51736 0x9762838b0283eb) (w 0x2d9c435879b1246 0x28c11b427b8a0e 0x134262811f0ba2 0x1d1c0fa827b112f))))) (q (q (q (q (w 0x1e6c435850716ce 0x2d7625284c084f7 0x21d4322864904f6 0xd8c3f588211726) (w 0x1c3c12d86b906ba 0x16dc34a425b8a0e 0x10ec37386d105e6 0xe0e1c18a9c84f7)) (q (w 0x8d22dbc68f0be1 0x13408f80a3069a 0xe6c59f80030cca 0x141c56c843b0872) (w 0x10e41768382869b 0x50c4f543838876 0x3d45a8470f93b2 0xe0454e4b5185da))) (q (q (w 0xe0621d843905da 0xa4edc2ed13b5 0x2b6421d84390736 0x1cd41f340038a0e) (w 0x73c57e870d0986 0x82433185ec8873 0x1bd439e87170806 0x130c4a1868f01fe)) (q (w 0x141c21c80011632 0x16cc34a44398876 0x1c44366820905ea 0x12f458c81cf0e16) (w 0x10ec2838439083e 0x10e611a823716a6 0x3c43ae8abb0d85 0x10e41768b0f0626)))) (q (q (q (w 0x47c05280a3046a 0x1fc03e804d0236 0xc0456c834d0006 0x16bc2e940038a0e) (w 0xe6c5798b5a869b 0x10ee2838b0b15b2 0xbd425385cd046d 0x1d1c08f86d70146)) (q (w 0x2e6c21d8081009a 0x141c5858ad9167e 0x3fc18983568b9b 0x4d426189430d26) (w 0x97c0e780011632 0x28c5a98237046a 0x1bc438f870d0dfe 0x10fc36c811b023e))) (q (q (w 0x1fc03e804d0e96 0x2c2c2e6843b0102 0x1c9a03ec5070602 0xc03e41cf851e) (w 0xd8c2a7854d0aa6 0xd42001c6b70d6a 0x7ac2f1407d8282 0x173641488b11712)) (q (w 0x2c2c56c839b169d 0x20421d470b8a0e 0x1acc2a7854d0e16 0x20600186490c8a) (w 0x1d1c0fa8b0316bd 0x129444b8b0b15b2 0x20457985070982 0x20600186490c8a)))))) (q (q (q (q (q (w 0x7d614a828f0461 0xbd421dc4a70d29 0x1b9c37d8a808e17 0x2bda13dc66504f6) (w 0x9ec023811f0cca 0x9ee2838ad90736 0x2940518b650871 0x1fc026811b023e)) (q (w 0x18c4319870b04f6 0x2b6418087430c5e 0x2bcc283825d1616 0x2c2c56c817880ff) (w 0x1d8c45841798a0e 0x1fc32381790fe6 0x1acc2a7854d0aa6 0x141c00186430736))) (q (q (w 0x16fc405407f8102 0x7ac07180d116c6 0x976430881f0fd2 0x1b7c029873707cd) (w 0x9ee1c183810e52 0xe061968ae50779 0x8cc07a828b1721 0x11c58c801f0236)) (q (w 0x1b0a13dcad904f6 0x47c05182350626 0x97413d804d0236 0x17343a1862f0702) (w 0x129425383d708ba 0x1ae426084c506c6 0x190c1cd8b0b00fe 0x96c04085070006)))) (q (q (q (w 0x2e945aa4003836a 0xd5417a86d7008e 0x21ea03fc25f06a6 0x14c4299807f05e6) (w 0x220c322864b1246 0x1c7c36d845f06ba 0x1fe3d788a5010a 0x1dbc22f8b870c9d)) (q (w 0x22945c58371010a 0x2064378b090f5e 0x96e07180d10f11 0xd5408b826f046d) (w 0x1b42061c2f50186 0x14cc4f080c300d6 0xad449183a90a62 0x220c03f80810c8e))) (q (q (w 0x1adc35c845f0dce 0x2e2c1b886e50dc6 0xd7458487af114a 0x143c49a406b90de) (w 0x6d4035807f89ce 0xcb456e406b8006 0x30e09a86388103 0x1b6c37584af0dfe)) (q (w 0xe06023811a84f7 0x220c08f8047153d 0x9ec4914383914a 0x9ee2a58ab70aa2) (w 0x1d5c25786f90185 0x10f421b85550eb2 0x19a43a987608187 0x1b14361852f0aea))))) (q (q (q (q (w 0x220c3d7827b0186 0x3c40fd836d114a 0x285418b8315120a 0xbb45a883bf06da) (w 0x2b9c416885b05aa 0x229c35b86b506c6 0xdb448340c38f62 0x18cc323834f105a)) (q (w 0x117c2a5892304f7 0x229444187af0d66 0x10e61858286886f 0x276c21b8b4b0d71) (w 0x2b9c42d82ed16a2 0x2adc06187b1114e 0x1ebc57b8382886f 0xe0e4ed8b51114a))) (q (q (w 0x28c2998b7d0469 0x13408d811f0e92 0x1acc22f827b0706 0xbb41cd88a51106) (w 0xe0e31786c284f7 0xd5c3b885351625 0x1b1436182570cd2 0x45c11b81b30502)) (q (w 0xe0c3698af70146 0xc5448280f103ee 0xb5444a836d062e 0x9ec35c8363105a) (w 0x216c1768b5113b6 0x1ec445387af15ce 0x22ec321839b114a 0x19a2061c0c3086e)))) (q (q (q (w 0x30a13dc71d0ee2 0x6d4001806b00fe 0xfe403981308007 0x38c48086250d26) (w 0x7ac5a685dd0bc6 0x191432387df0f8e 0x190c3e6835d0fb2 0xdcc03e83a480d7)) (q (w 0x1fe1ba83a280fb 0xdc43c189230576 0xd4a061c7d50f9e 0xe94179825f0282) (w 0x30c1b9807d1542 0x1f543e7874d0e42 0x1f0c35b806b06e2 0xd7435c85530a9a))) (q (q (w 0x2ba2035c7d90f9a 0x139c2d180c38ad2 0x1ae42a787dd00d6 0x1ae3ec87cd06ba) (w 0x3f42ba86f70ecd 0x2b7c34a870b0946 0x154c3ee86c511b2 0x1f3c35a8a830a9a)) (q (w 0xefc1b683170faa 0x2043e582ed05aa 0x163a098c7d70f0a 0x2cca0a0c143029e) (w 0xf6c4d0414f95c6 0x1b7c26687df080e 0x1f4c29486190e76 0x168c34287730ef6))))))))) (q (q (q (q (q (q (q (q (w 0x15a43308669168a 0x1f7436286c315be 0x190c3598b83029e 0xc5c48287e10262) (w 0x276c16a83bf06da 0x1f0c04087cb05da 0x1f643c283630f8e 0x2063eb87d50f06)) (q (w 0xd3c3e3836d1129 0x4d2098c6330c8e 0xd4418b80bb0292 0x4c43a68701070a) (w 0x1f7457387cb05da 0x1adc2a7854d0aa6 0x1f643c280810d72 0x2063eb87d50f9e))) (q (q (w 0x292c191829d0781 0x1f2c19682f70d5e 0x15ec24c8099124a 0x16a42d187d30ad2) (w 0x139c2818a6514f6 0x1f643eb806b0102 0xe0da80030f0a 0xdc45848ba71245)) (q (w 0x20e42a685531716 0x1adc3c9883b1082 0x2c1c48588fd0d72 0xf0c063834080d7) (w 0x210c3f382d5077e 0xd8c1b0881d0f2a 0x2060da800300d6 0x22541e188f70681)))) (q (q (q (w 0x31e421879505aa 0x1adc325864702f1 0x1ae42a9854d0a9e 0x4c4063881c8263) (w 0x1ae4420854f1092 0x1ac1cd808111fa 0xc58381b50006 0x1072001c0031732)) (q (w 0x2e82035c05307fe 0x7ac5b040819716 0x21a443b88210cb2 0x31e1ae836310ea) (w 0x1dfa098c5bb11fd 0x1ada0a7c7ff01a2 0x184c30b860d018e 0x5e65c78874818f))) (q (q (w 0x7bc0ed80d1079d 0x1fac2dd8b610bb6 0x2e3c3ce886910ee 0x31c0bc86430c06) (w 0xc30986170c1a 0x5e64568b8c818f 0x1a0a0dac6610d81 0x125c5a282f3949a)) (q (w 0xdce5d187dc86a7 0x16ec47f8b2f0f8d 0x31c3ef87e10f9a 0xc30686130c06) (w 0x97419683b8818f 0x976361836d070a 0x18bc1c1cb1b0e85 0x1ae435a834b04ba))))) (q (q (q (q (w 0x9ac28388b1111e 0x53a12ec54f05aa 0xa1c2dd85bf0056 0x7ac47f86591326) (w 0x2d8212ec2d504ba 0x227c4648b310cb2 0x180c135825d1226 0xd8c35c425d8d92)) (q (w 0x20ba2aac833086f 0xe1450a831514ce 0x209c5b9881f05da 0x155435c85cd86c6) (w 0x76c5bb45558a9e 0xd8c35b864316c2 0x20c4489889f1192 0x1834364825d0aaa))) (q (q (w 0x1a1212ec6130c2e 0x193e3218639949e 0xa8c13446659506 0x196414085bf0b7a) (w 0x1a2a369c1eb11fe 0x244c24b8b45149a 0xdb436988a10cca 0x199630182d5077e)) (q (w 0x15a428b8a211185 0x125c5a288610b52 0x1ef4450891315ce 0xd4c5bb46d39166) (w 0x1da21a9c5dd03b6 0x76c1a987f101a2 0x19c21a9c5dd03de 0x125c34686830596)))) (q (q (q (w 0x16ec2de890f1192 0x173435b864306a6 0x97433285550da6 0x183430b86130c06) (w 0xd4e364837284bb 0x2d141b9c3850729 0x2b9c3e58ba30fba 0x23fc3e3836306a6)) (q (w 0x1f7c3e987e10b76 0x31c12e87850fae 0x183430b86130c06 0x76c12d40c78006) (w 0x1fdc35b864316c2 0x16ec47f882d06c6 0x31c45e88bf1136 0x183430b86130c06))) (q (q (w 0x242c5d140c78006 0xd4e47e884a84bb 0x20e422f854d15fd 0x1ae43c9883b1082) (w 0xe5648588fd0d6e 0xd8c576834b0705 0x2a0c420883b0a9e 0xd2e5d185070e8a)) (q (w 0xd4e425836106a5 0x207441f89411091 0x16921c1c36306c2 0x125c3648683149a) (w 0x1adc41f88490c86 0xd2c1a9838311fa 0x185c3098603072a 0xc0638b071732)))))) (q (q (q (q (q (w 0x31e2808a1e8007 0x287a1a5c38512fd 0x18d434a43838946 0x15562778a08872b) (w 0x16f63f480e31015 0x53e3ff80e3029d 0x2e722e6c1ef0ed5 0x1ae2332c1eb124e)) (q (w 0x1c043a646d38a9a 0xd3c1a88633026a 0x1bde1a880bb0c67 0x264a37cc5bf11fd) (w 0xaa410e46ff83d6 0x1c5e32588f28e23 0x286a394c2d50785 0xc6411a81bf056e))) (q (q (w 0x183c0ff89cd152a 0x2b5c36041bf80a6 0x15b4360473589a2 0x1d4e1bd86c48e7b) (w 0x1b423abc1ff0469 0xf3a3acc2ef05e2 0x23aa3b1c2fd05fe 0xc9a3b3c4a90956)) (q (w 0x26fa3b7c2f70662 0x292c19183250436 0xbc1fd4773866a 0x10d624b84348f63) (w 0x1fce201873b0e8d 0xe92164c2dd0591 0x15a4442482982d6 0x16ec2fe487b81de)))) (q (q (q (w 0x159e0c68566912b 0xfe244bc4010bd9 0x70c56948d98062 0x1a0c14f867091e7) (w 0x1a3c2f6429f8d1a 0x240625884ca91ef 0x176a483c4a309a1 0x58453c48d991b2)) (q (w 0x1374270812d0d4e 0x57c0628110825b 0xeea088c4e109b6 0x1bcc07d491385a6) (w 0x24d62508a1e924f 0x2506010802d04a1 0x26fe1be837f1245 0x6340be8a4b1225))) (q (q (w 0x282617483049227 0x299e15d81730751 0x29ee1b681650771 0x89618a82250605) (w 0x1adc22f854b0e8d 0x152c35c4a818d72 0xb9411283a2952b 0x2aee1bd8a5c844b)) (q (w 0x286c37387590631 0x8d40e281b70576 0x2b4e1bc83770466 0x2b5e07c84011471) (w 0x2bb632281b711d5 0x1b9a57fc69309a9 0x153c2c74b0f8eb2 0x89c08d4b138a02))))) (q (q (q (q (w 0x7ec0fb88f09663 0x2cce20084d691e3 0xaf45a5c6470d6d 0x1ae42a585510e9a) (w 0xde436f86e50e46 0x59408f437786ee 0x1c8e1ed899e86f3 0x17724cfc40109a1)) (q (w 0x2d362dd865903c2 0x16ec4e787111525 0x2d6e0be8098969f 0x17e24eec2d113b9) (w 0x9325bcc66b0b82 0x2a4a5bec2db0672 0x2d6a5c1c66b0b82 0x18640984b5b831a))) (q (q (w 0x6ee0dd86d68263 0x107c20c84f7080d 0xcdc082812e8833 0x25b619b896c970f) (w 0x1b36366872f07c9 0x24723b9c6ad0ee5 0x2e2608486af0a2a 0x292c04c81050651)) (q (w 0xca619f82d9058e 0x92a5c6c5af1755 0x1a3c2e94b8f8352 0x191435b4b918986) (w 0x2cc659883189727 0x251a5ccc6531519 0x25c1cc494783b6 0x2d8c5d14095812a)))) (q (q (q (w 0x47a5b1c54f0d6a 0xc825d0c0530a16 0x1fd454d432192ae 0x7541e885fc8feb) (w 0x28024abc5bb03ce 0x2c41284a0185fe 0xd641d240b1849a 0x2e9617e83d09537)) (q (w 0x4ba012c02507f9 0x8641934ba78042 0x19ac3004ba985fa 0x12408f45c18b82) (w 0x2eae0b88ba08093 0x9525d6c06304a9 0x42c1924baf80ca 0x1204012842c8217))) (q (q (w 0x1b125d8c44108fe 0x2d043738bb38ade 0x132c06a83ce976b 0x2ee61b48968976f) (w 0x2eee3bb80d10ff9 0x25225dec0e30fdd 0x79c12a494985f2 0x2f0633386c2977f)) (q (w 0x67c1024bc386fa 0x198c31d87150bea 0x16b449186db0c8a 0x2a4c52684da833f) (w 0xd8c40e45f58812 0x16dc26a4a4d86c2 0x2f160ef82548b6f 0x2f1e126802304a5))))))) (q (q (q (q (q (q (w 0x2f2601f8041064d 0x2eee3fe80e31775 0x576193815d0645 0x2f2e1ec83df11d5) (w 0x284a5e6cb931501 0x2f3e3038a138b5a 0x2f4625c810d09c9 0x882560c6071581)) (q (w 0x9542f0829d0b76 0x2c0108941005e 0xef41638b5a97a7 0x15c12a4bd58776) (w 0x3141ea405785b2 0x9425ebc4cb005e 0x262058c0b100d2 0x253a53cca4b14f2))) (q (q (w 0x102a5ecc08b00d2 0x2f24490440b8086 0x2f64011824c9243 0x8e4a7820f058e) (w 0x292a44ac61d1129 0x1e822b3cbd50ace 0x1e825eac0e501a6 0x1725ecc2fd05fe)) (q (w 0x15ac3f9405d8c52 0xf6c26147f38ada 0x2f7616c8bac97b7 0x2f7e10986ad1129) (w 0x13525f0c6990bb9 0xd9c35c48f791ee 0x2cc0334be38a9e 0x16b43038ac68167)))) (q (q (q (w 0x1340238b0e958f 0x2f960d4821e961f 0x1032546c1d91519 0x10c207440d8086) (w 0x20960218824881f 0x96a41ec46d1079 0x187c5c1425b81ce 0x2f463578bd09707)) (q (w 0x268a500c6af1401 0x195c5034be789da 0x280e2dd8a02940f 0x25324fec6af13f9) (w 0x181c4ff4bb19762 0x2a3632a8a8c93ff 0x27725a7c61b169d 0x13ac56b49dd8cb6))) (q (q (w 0x8e199802295af 0x26ca4abc61d12ad 0x1744e949b38a36 0x254e5e4895280bb) (w 0x1d9a4e9c03715f9 0xf1c36647678796 0x2bf630c8b4c8d9b 0x2f5a2b3c3330acd)) (q (w 0x11ec3f94b4d8d46 0x2ae623d8ab88fe7 0x29c21e2c72d0789 0xe4478472d88f6) (w 0x122623d848891e3 0x2c3a538c3c71795 0x13a41c14b0f806a 0x17d635585f48707))))) (q (q (q (q (w 0x2bea1bbc39d06ed 0xf1c58e439d9616 0x120424285fa95f7 0x10402185fa9617) (w 0x26ce35789b2963b 0x1fca4e9c3cb13a5 0x7cc57547f38792 0xaec1598a1a95d7)) (q (w 0x273411a82ef038a 0x7fc02989050636 0xace0ff805315a6 0xc92381c70302ed) (w 0x112c35849cd866a 0xe5a569cb1f089a 0x57419181b10546 0x2f2e029811c8363))) (q (q (w 0x1ae4324854b1245 0x1af25ebcb930d6e 0x1c5a5f4c6490aa2 0xdec4304beb8c12) (w 0xd842de883697db 0x20da5f7c00b0012 0x29da5f8c0e31476 0x20dc3e581b30a8e)) (q (w 0x32c06880d310b6 0xa0c14381a51016 0x29de5f882d5027a 0x202a5f8c6430ddd) (w 0x29da5f9c0d103ae 0x151c21b4a7797e2 0x295253bca77103e 0x18ac24f4bf586d6)))) (q (q (q (w 0x7225fbc6890d0a 0x13408e41c985ce 0xa5c3604bf982de 0xbe45b44bfb8d8a) (w 0x2ff61b18ba296d3 0x39c5ffc8fd106d 0xd8c600cba310b6 0x30163648c0390be)) (q (w 0x300a600cc0110bd 0x9c03b84670b4a 0xef40ad8161027e 0x207c53b89b5180a) (w 0xf0a03bc8590f32 0x207c03b8c03980a 0x32c068834080ef 0x16f406b8340980f))) (q (q (w 0x20da405cc071016 0x30260738c079432 0x36419c80031009 0x29dc6048a19106e) (w 0x2e4203bc0771813 0x1b12605c3db0a06 0x300a606c56906da 0x1dc16f881f1812)) (q (w 0x300e3258a8280ef 0xd54181826f0d6d 0xa604c2e706d6 0x201419d8a7701ce) (w 0x2e8c42d4c0f8672 0x1b2442f80e71823 0x304e03b8c0f0e52 0x2da45f98c0f0619)))))) (q (q (q (q (q (w 0x1dc53b813f004e 0x2fcc151827e827f 0x24cc0ad80990272 0x304c5f78c0f0772) (w 0xb543cc8859027e 0x10e203bcc0700ee 0xdac35b41398272 0x1dc0c88c00827f)) (q (w 0x2fcc09d827e82b7 0x56c1b18bef103e 0x5f44da8a19106e 0x10e603b879910b2) (w 0x207a0adc36302b5 0x3442de8261180a 0xeec50c88370872 0x1e640be89b516b6))) (q (q (w 0x9fa2dec07710b2 0x207c09d880b04c2 0x26d42de833902b6 0x1e6442c8b5b02fa) (w 0xa945fb415b80ee 0xd044ee88e90502 0x26d40c68b5b06c2 0x62442c879902fa)) (q (w 0x1dc2de83b50322 0x2ffa405c15b106e 0x56c41b880b130a 0x202e1858bfe82b7) (w 0x202c1b0830b106d 0x10e20adc5bd02b6 0x1dc5ad815b0546 0x82203bc79910b2)))) (q (q (q (w 0xa0adc6d10e26 0x18a41fc4209876a 0xed62228a368617 0x134221cc3850629) (w 0x17c42f9868f0d7e 0x7fc20084f7120a 0x14451345bd8c1e 0x197632e80168e27)) (q (w 0x1f22405c0f91795 0x24ce0b883a306ce 0x19724c2c2e51429 0x24cc1d346558caa) (w 0x76432a82848cbb 0x190c0d985d49267 0x213a51bc28304fe 0x184c45e4a7786ce))) (q (q (w 0x184c4014bcb9026 0x190c4714bef9096 0x19dc057872897e7 0x2df419c893f0c56) (w 0x10e6176843897ef 0x300642c8bff83fe 0x2fdc408830d065a 0x22ba602ca191086)) (q (w 0x28544bf87d7032e 0x2541768385077e 0x1ab435588591156 0x22dc58586010cee) (w 0x9f45f9886d180a 0x6b40d281a9035e 0x1124242826904ce 0x1fd204ac481012e))))) (q (q (q (q (w 0x111c22484410312 0x6b63558a22834b 0x139c2818bb11131 0x1aac48141af914e) (w 0x3c418c427d9156 0x3a43b2490385e2 0x1fd40c885a49447 0x110435a85471763)) (q (w 0x111c224847f0906 0x30163108b0a97e7 0x2b22603c9af116d 0x7945be4c0f865e) (w 0xda44744c138c4e 0x90c11f8a3c982b 0x90e321813e847f 0x190c51ec3630d6d))) (q (q (w 0x248a60cc82b182f 0x1944a64c1b8572 0x307e1b386b6983b 0x22bc073854f114d) (w 0xd743fa886d0d92 0x112422086b50d6e 0x2a2c4218643088e 0x308635789109517)) (q (w 0x882611c8ab114e 0x8fc04b8ac91292 0x11fc3458621047a 0x210a11fc2d1090a) (w 0x190c545823f1512 0x210a11fcc191022 0xd744368bf706c2 0x22dc32189af0366)))) (q (q (q (w 0x8fc32c88b3180a 0x8fe47488111832 0x251c01680d10ec9 0x210c3fa832d167a) (w 0x111c224844106d6 0x223653a888c9517 0x29d632c8a3d1055 0x27e45854ac98c86)) (q (w 0x190c471886c93f3 0x22cc30989f897ef 0xb5441581c1180e 0x22ca4fcc68b055a) (w 0x12144fc4c07935e 0x27e6459864308fe 0x70c4218b3d1801 0x30064598c070366))) (q (q (w 0x87400580e708e5 0x6cc0e18843167a 0x11ce1118097011a 0x2c2c0f9843910b1) (w 0x17dc2d585d49833 0x2c2c2398c190d5a 0x2a0c4538c01116e 0x19ec36488af0cbe)) (q (w 0x22cc3098bf713f2 0x112422084851592 0x8fc04a86430902 0x2e407287648cf7) (w 0x16bc2a58a710fea 0x2cfc2ea85d90d6a 0x22bc54188a708e6 0x11d422384490882)))))))) (q (q (q (q (q (q (q (w 0x8645f988990f52 0x27e659e884288e7 0x16ac2ea81b30386 0x187c35684730c02) (w 0x11ce3018481090a 0x26bc42181b31679 0x11ce23988b711e6 0x2164479cbff116d)) (q (w 0x2a0c5d888ae9593 0x112423f84830882 0x1f5a585c547088e 0x139c0b288ab1016) (w 0x167c2d285110a3e 0x9f2405c47f0906 0xe144ce897f01de 0x2c2c453880b115e))) (q (q (w 0x120424186b50a8e 0x19e433b847310b2 0x22643218095047e 0x11cc564867b0c3e) (w 0x22cc22484410cbe 0x8fc33d86790cee 0x29d45fb8643012a 0x139c44640958c86)) (q (w 0x163a11fc4810906 0x15b44bf827d94f6 0x229c49a84e488e7 0x120c3578b890212) (w 0x8fe11f88af0902 0x25fc1b681a50771 0xcd433f823f1156 0x6941de465f915e)))) (q (q (q (w 0x22bc19a897f06da 0x69411f88aa834b 0x10dc41541a58cbe 0x1a242d282d50a8e) (w 0x12140d286c9032e 0x69604a847f0906 0x8dc0d981bd13f1 0x22cc312889900a6)) (q (w 0x20ac1568bf30c96 0x1f5c30186c905aa 0x12143648689034a 0x308a11fc47f012a) (w 0x120c27384fb0a0e 0x276444c465f8902 0x2444272851301de 0x1abc24084830962))) (q (q (w 0x19dc3a288a68cef 0x192c54588b28cf3 0x229c2a786b50d72 0x100c50b88b68cf7) (w 0x226434787390c3e 0x27d406385390e96 0x180c43e847515c6 0x1d92063c54f1562)) (q (w 0x31a29cc1d703d2 0x2e6c54186490c8a 0x19ec4158b9d1166 0x19e4421832d05ee) (w 0x22bc2668677114e 0x6943eb865f047e 0x1fd2063c60310da 0xe0c45341a581ce))))) (q (q (q (q (w 0x112422087f501ce 0x2864421465f888e 0x31c455865f0cef 0x31e436823f115e) (w 0x3bc45581ad116d 0x26744bf890503e6 0x120c24283850872 0x8fe42c82ed0902)) (q (w 0x8fa32fc0d90fe9 0x1864479423f818e 0x192c5f9467990b2 0x20ac36486791166) (w 0x22bc364868905aa 0x11fc24280c7047e 0x27d2063c86d012a 0x2524511423f8a9e))) (q (q (w 0xa1a33cc33901aa 0x19da0efc1df004e 0x21b411f88a70cf2 0x1a2436488af1022) (w 0x18ac16d88b31132 0x21b406388110c4e 0x31e04a847f090a 0x2e8c3fa80e7114d)) (q (w 0x111c224844106ba 0x19e60ff831a8cef 0xe8a33bc677018d 0x11040d2467b86ba) (w 0x1b7a0d2c4470892 0x225c45b467f82e6 0x22cc31286191132 0x180c318862f0c8a)))) (q (q (q (w 0x11d41ba89089017 0x1f5a446c3710f52 0x2234405808101b2 0x117c43e87a908ea) (w 0x229c2a687f50d72 0x110435b86b9034a 0x20aa040c4470892 0x189c45982d112d2)) (q (w 0x1d945c78280834b 0x36406880e300d2 0x20ac3fa81dd011a 0xcbc45981a512d2) (w 0x20440886270c56 0x25422384490882 0x38c4b887648103 0xd7404041a581a2))) (q (q (w 0x248a040c677018e 0x117c2978af90146 0x1ae41d2862f051e 0x247c36286c30d6e) (w 0x21f43d4847506f6 0x202e55186008cef 0x20442c835d0ced 0x70c1844081818e)) (q (w 0x20451588428cef 0x7643b24081818e 0x1abc4f840c783da 0x22cc3258c06911b) (w 0x20ac5888947116e 0x3740d985390eca 0xbdc198830d019a 0x14e650c8843090a)))))) (q (q (q (q (q (w 0xb5443682ad0cf5 0x216416a886d06de 0x11fc24286870a72 0x210a29cc081012a) (w 0x11042a789c90cbe 0x1fd232fc4470892 0x197c453867b81b6 0x20ac22384490882)) (q (w 0x19ea29cc8af0a72 0x197e22384490882 0xf3c17080c71315 0x16c60e84dd0206) (w 0x2264455894d085a 0x229c0d7850309da 0x23424184e70cbe 0x1a1c3d68481012e))) (q (q (w 0x11fc04a86830d92 0x5942d040c7890a 0x120c35c83a90a8e 0x21b4156835d08fe) (w 0x12061098c04835f 0x22dc200860b0839 0x248c04e80a50902 0x247c5a5837d10b2)) (q (w 0x154c2a68af90eb6 0x1ea423a86b90752 0xb44415836910fa 0x11fc04a8687055a) (w 0x11d644c88a7090a 0x1fd417b83310349 0x112422083671086 0xb84156807f088e)))) (q (q (q (w 0x21b40468687012e 0x11fc04a86830d92 0xd7448f408d890a 0x11d40468859012f) (w 0x147c28c85231156 0x1b2443680c7035e 0x1a0c34382ad0a72 0x121423f80950102)) (q (w 0x1b241ae886c811b 0x11fc24280810d06 0x21b4156807f012a 0x20434386830d92) (w 0x31e04a847f090a 0xab40b883690751 0x297c00141a59056 0x275442187f501ce))) (q (q (w 0x21b416d83b71022 0x1124220882b034a 0x69645787d7088e 0xb54436835d1685) (w 0x69445787d7055a 0x2043418687018e 0x234242847f012a 0x23607784d68103)) (q (w 0x8c204ac5b10341 0x1a412540c78526 0x1438681cc8343 0x6be1ba8a9a834b) (w 0x1aa20e6c5131199 0x17405843b78a86 0x132a058c5bb12ae 0x18740584441805e))))) (q (q (q (q (w 0x111e1b387ea8163 0x11262dd86591331 0x26d204cc0810131 0x2044a944758102) (w 0xb1604082c488ff 0x292a240c08112f1 0x20400b44838102 0xb4e04082d2802f)) (q (w 0x3200ac0810029 0x20456e400d8102 0x14e60408ae6890b 0xb222a1c081166d) (w 0x2043b942c98102 0x19ee0408b5a8cbf 0x244a096c0810259 0x2042b3470d8102))) (q (q (w 0x1d960408a788acf 0x24ca194c0810651 0x20432a47738102 0x206040894a8cab) (w 0x8720e6c4b10399 0xdb419047a98346 0x4723ebc1f30f5b 0x10419047f5829a)) (q (w 0x3bc08c4811807e 0x210e00b87689057 0x248242cc0ef0239 0x126c31e486d8432) (w 0x16fc354487d85be 0x5400b83ce9133 0xfdc1fa8451114f 0x22be247858c9157)))) (q (q (q (w 0x2282459c00d03e1 0x1e0245bc6170c26 0x23ce0068015002e 0x1aa2489c2ff1749) (w 0x22ac2f0491f8972 0x24ce10780989243 0x252e10989131129 0x244a4a6c45b082d)) (q (w 0x1a9410985fd178e 0x25c603b87e892a7 0x242a4bcc35910dd 0x20942fc49b58602) (w 0x141c5bf48258c02 0x27e64da830493e3 0x1720e7c62f039d 0x84c4a0405d8c3a))) (q (q (w 0x18404c4941866e 0x22e4278889a942f 0x13a427e889c89e3 0x82c4ba44f189e2) (w 0x25d610c85fc89fb 0x1dda511c2c911ad 0x292e0068015002e 0x107a52fc0150fa1)) (q (w 0x60404c4a75890e 0x84c1944a798326 0x2a2e489832694f7 0x2a2c44a4a9b825a) (w 0x225619b82131282 0x2a2e31089411535 0x105a54dc0510839 0x2a8e1eb8687090e))))))) (q (q (q (q (q (q (w 0x106a564c9b51745 0x5c52f4add880e 0x1744a54a5f801a 0xf4202ec6a50426) (w 0x2b9e5c4894b81be 0x1fbc4a0c6211281 0x2cde06d87e89617 0x25d2009c01310d9)) (q (w 0x74c0d8486d8b86 0xcbc10982f70b86 0x1bde5bd86f68363 0x25d606580d70f11) (w 0x2d6e06580d70f01 0x2dee5fd87270d81 0xc9c0ae812b1445 0x1ab431085fd0d4a))) (q (q (w 0x2afa095c3370426 0xd643d04abf8386 0xd641ad881c96ff 0x2e761b38802971f) (w 0x2ea25d2c35d1745 0x2dfc47e4ba98d5a 0x15fc2724b7f8f42 0x2f1e06d89749763)) (q (w 0x14545f9cacf108d 0x161c3624bf7908a 0x1ae41ba81af1803 0x2fde5d2835d17ee) (w 0x1eca602cacf0ff1 0x301e01b803b1472 0x2b1260cc97f105d 0x15b4483447988f2)))) (q (q (q (w 0x3ec05e8304958b 0x20a61bf882881f7 0x1c0a60ec3591091 0x6bc03e83a30146) (w 0x22b408a82e706ea 0xd6440b83710f6e 0x2fdc612c8491847 0x21d42dd860097ef)) (q (w 0x8dc11a81c303e6 0x21ca613c0a300a2 0x25fa12ecbf704ba 0x6d46134c29829a) (w 0x2be45fd8a6a984f 0x1e6c4358c271857 0xc12613c6170ada 0x2fec3754c2d8d26))) (q (q (w 0x134c61480fb0dea 0x309c2c8848d185a 0x102c43888690ada 0x97443785150a42) (w 0x21ac356830f022a 0x201c41c84e70f36 0x9764858bf710e6 0xc0c1d182e313dd)) (q (w 0x25b412981b3055a 0x84c35680650c46 0x1a9441242e3866e 0x1b041b686610646) (w 0x15b410986ad12fe 0x4ae205812a93df 0x28045d489410f41 0x250619b82130212))))) (q (q (q (q (w 0x2fca5fbc0d70f41 0x250612e8a2b1282 0x28045d480d70031 0x4ac19b82130212) (w 0x1ee412e8c1d05c6 0x25043fd89411092 0x28045d48b0a8257 0xb8e19b82130212)) (q (w 0xb8c4a0c9ef10e1 0x4ac439825d066e 0x1df212ec0d90257 0x1fda171c0cd01ba) (w 0x2ea417149ef9746 0x97409583311617 0x9762b68be68257 0x4aa5f9c7f70ff2))) (q (q (w 0xaac4124125824a 0xb14143412b87aa 0x209651587e68557 0x211a50bc03d142d) (w 0x309e5678c1d9456 0x30a601b803b09ad 0x1ffc617c4010fe1 0xdd405183a29863)) (q (w 0x6bc1b8807d0e06 0x20ba0d7c2e706b2 0x30b44cf4c3384ba 0x1bcc07d4c358ada) (w 0xe7c2c740fb9502 0x2e944224c378d8a 0x249c56a4c398a2a 0x134438984d70956)))) (q (q (q (w 0x2114290883f0802 0x15b44bf837f0706 0x200c3068c39108e 0x28ac3c98841109a) (w 0x494273830f022a 0xe9415d870286ff 0xdfc61243838746 0x2be40528a6a86ff)) (q (w 0x249e5fd858f0b1a 0x14844388c3510d1 0x26d45d1886f0a2a 0xdfc41c887310ee) (w 0x2f921bfc12509ce 0x19641554be58542 0x2e8c2a78c368557 0x87c0d1830c984b))) (q (q (w 0x4243b78325054e 0x3643fc833105ee 0x30d435787f8986b 0x68c3d64c3581b2) (w 0x33406e877d12fe 0x36419882f7061a 0x30d42b68be701de 0x1fda3d6c37f024a)) (q (w 0x3843fb4c358a2a 0x161c1d24c3781b2 0xdfc3d68c369873 0x30de06c87fa8f5b) (w 0x621bfc7ad06fe 0x1faa3d6c1ef03b6 0x82c5bf4c3b81b2 0x2dfa61ec6af064e)))))) (q (q (q (q (q (w 0x32c06b8c3d05fa 0x12ec2928109066e 0xc825bfc37f104a 0x309a499c8111266) (w 0x27ba5bfcb7f0a36 0x2f8c3f349ef888e 0x14544b18974987b 0xdfc60e83370d5e)) (q (w 0x25d6574856d16fe 0x25d42b68c350ff1 0x309a4bacb7f15d2 0x1faa4bac9750212) (w 0x30d63f78b7f81ae 0x1b141b6832505fe 0xdfc19b86af12c6 0x35c06587ee987f))) (q (q (w 0x25fc1b689551883 0xdfc19b8c3f10e2 0x1f5c2f84c3f92ea 0x1f5e268868f0d8a) (w 0x30fe4ba8c3f0fd5 0x21a2621cbe710e1 0x310c43785211666 0x30fc077810910e2)) (q (w 0x25d4092887709ce 0x2f445bf83d29667 0x146c4b1840d09ca 0x15b443886af0212) (w 0x25d43ce8b330ad2 0x4961bf8337024a 0xcdc4bac94905c5 0x3643fc4b3381b2)))) (q (q (q (w 0x494599837e96ff 0x74c0f18780824b 0x74c0f1878886ff 0x28c15887029667) (w 0x212261fc3a50746 0x494621c8731456 0x311e06e8018988b 0x31260e981e30031)) (q (w 0x4960928c371889 0x1f9a622c20f0495 0x15b46124c4b86b2 0xb041678098984b) (w 0x17c2167c1d10496 0x244c4fe4c4d833a 0x15ac59449138d4e 0x313e1ae83a49653))) (q (q (w 0x313a061c0c309bd 0x2b2441c4c4f86ea 0x314e5c78ba298a3 0x15a4357893509bd) (w 0xdd456786c5108e 0xcc409284ff1456 0x48e1988c510246 0x1f9a2c8c0a70b21)) (q (w 0x28ac49ac84501b6 0x1faa628c1230662 0x31444378c5581b6 0x10942f041238246) (w 0x16b4097892f1096 0x18341cb85f102f6 0xa9c0f981ab0346 0x28ac19283271006))))) (q (q (q (q (w 0x35c06583d11226 0xffc08486af104a 0x1f920d5c5e7081a 0xf4453087e3165e) (w 0x6ac06c80cd01ba 0x49408486af025a 0x309c06c8c048357 0x10b2091c1230356)) (q (w 0x2faa0d5c3ef0c4a 0xb9c4fc42a78b5a 0x48c61d84259072 0x27e661b88488247) (w 0x45445687b7035e 0x48c5f5c873102e 0x18bc07d84d28247 0x307c3608829185a))) (q (q (w 0x3016515884481f7 0x2e8c60284b10185 0x494357810906ba 0x28ac42640c3984e) (w 0x4b45d483d0984f 0x2c2a616c6ad0212 0x1ffc6168bf301de 0x33406c80dd01c2)) (q (w 0x48c09280c30662 0xf42585c4250247 0x30b60668bf381ba 0x1ab4084812d1752) (w 0x153c4934c518662 0x48c61d8b0a924f 0x212461188728247 0x48e0918c370246)))) (q (q (w 0x10ca096c1090259 0x2343eb4b0b8936 0x1f5e3058401011b 0x23c04883971021) (w 0x258c06b83d09847 0x30ee19b8109025a 0x40409780b508fd 0x10c41f9895f0ec6)) (w 0xcdc31484fd0866 0xb580ca 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8117522247922920652841),(2,14942159955973048942596),(6,128657491853445),(9,609136322690525066581593317528),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(17,70125077104573321095487640),(18,1026937276964839561),(36,396356901530705925),(42,9740205152083120300036),(43,70124818809616195195641989),(46,74357461333487230077264041),(51,756688309946753156),(52,900803498022609028),(53,60147896844955885601366041),(59,106115087179830),(62,35738154844191),(63,4362567728),(64,869292046204256390),(66,14942214005766452543494),(70,455617246650654000223779217478),(74,3726467505962992566307),(75,4362526768),(76,95668115996806),(87,13423091849),(88,4990044760014843469300282594361490),(89,941344691298836612),(90,4990039804325714370577877165088902),(97,67706930272401236375117889),(99,3837206520499544596516),(118,1013430875927879833),(125,132045178579342066849967366361638240690200),(126,10256777031044749778962),(127,10256777044239291965458),(133,74355948497810652570837139),(136,74356907868128918665347224),(137,963857191877664914),(145,1008911881929556121),(146,1008925626429005977),(149,334876234849490338666995552454997361868932),(150,609134207144267337110564298905),(152,127008962420909),(155,1744450650320982405170890815881220),(156,71333449467818695030186139),(159,7248191533),(160,436899747295649815),(167,126455985225830),(173,2068969203979851894350259825983492),(174,9076626847213796245663),(188,554629177676250378731163729936),(207,9409543100464826938538079873254896122959501590534),(208,4056937535863762914958918949142660),(210,1338767792904755849467804898082820),(213,8449581680390435315910),(214,71939609662749817773015190),(215,29017097655589714471878662),(216,74357461166853493974442147),(218,1957982),(221,982954919004746136508650536964),(223,17115392654439071734985798684571410457),(228,6778429485),(230,1031445275377049801),(231,33551713343930673396203569),(239,1062946280693899397),(250,499956736397221924),(258,10846928735012546469922),(259,10847144907794660253730),(260,636367678935053049599792185385),(270,819750800968704162),(271,1035923583082487970),(272,1035927981531652258),(274,2398355985748178935849),(287,55531847458889),(289,15905234989),(301,99516675235924),(302,53332153114646),(316,1062975419295498403),(317,1346637318593495086),(318,477900472245549873845936783423),(335,9445795943909781455056),(339,56631627194409),(341,8449387998665067561094),(345,141574580498272642272906176298000528384006),(354,97318390186118),(356,97318121750662),(359,455614226734465457947457683590),(361,869292046472691846),(363,450613),(369,99516675227801),(372,14647012061241271173124),(377,1153051262550008016),(387,53332018634788),(389,70428378556213192811683972),(400,855785096552431766),(404,609124836751509062139663032454),(421,6510272567),(422,486447590608248900),(425,15302295652),(440,35738154819625),(441,1826871),(443,16118471640268922344028140709901107206),(444,88516591820808),(447,7896021708000048857174),(448,396339308874874885),(449,15952318138319020976258692068065607686),(457,12886466742),(458,61030076661810),(462,136127570000526976178834296865758493327364),(474,129207650459860),(475,9076816020391130185906),(482,3286111874179291240596150509764612),(487,887298196832829572),(488,109412279795844),(489,950348591616016516),(490,1022406185653944452),(494,414379549934559237),(498,11953868503918762827780),(499,11953940561512800755716),(500,11953940565911115702276),(508,954875284611965060),(509,1026932878649892996),(510,1026937276964839556),(513,179226167279687),(514,179227241021511),(515,179227241136199),(517,14362935495),(518,15436677319),(519,15436792007),(524,98531291680770756681695240),(530,12886376512),(531,74357129229057803381031049),(538,8560302678878136598664),(539,753709),(540,450598),(541,53881774424083),(543,14942340130748496445506),(544,990910679573217413),(547,105563585749045),(548,8560329707623531749549),(549,986377388634980484),(550,1058434982672908420),(552,128657491853447),(560,98531291685284252786163750),(562,8560284664479895593158),(569,58337459990911849700458583),(570,106114751643782),(572,30830265051100522454581254),(575,74355727132375418508853392),(576,609123930057148854766536884358),(577,869299743725060230),(578,77378373727311667429376134),(580,262472608284872478747336753158),(583,1513254010118275088),(584,1513262256791060496),(591,1008921229187940496),(599,14647120165776485146642),(615,31435871780664538833403927),(622,999917878962077846),(625,8301940162809621061767),(632,963886881912397913),(638,70126146975197199200444552),(668,9445602261084834889862),(670,9076793500193768792262),(673,584378428746742609997659922589),(682,50583374045209),(689,123160135106716),(691,9445602261084029558918),(698,12913153249393756520478),(703,123160269373598),(704,122610177982622),(712,3579091737046426058769),(731,31435871735624143372337174),(732,15053020601789300105250),(734,3800421132487614677033),(736,1108014716453175462),(738,1053968771944571042),(740,490947890224078898),(742,69217681669002059599462444),(751,8707903660212067082409),(762,70126220951342823417462985),(765,1071984270166769830),(767,34088551882774),(793,18112557052575425572994001182780538898),(796,1153051262549622846),(798,633895425966095133300089233584),(807,1153049059767722046),(810,1067479020399337635),(814,6641512467009475428400),(815,69822587350213885338714246),(818,8560320682280388829357),(820,1648378493627318318),(824,131407344877742),(827,55529364168745),(828,463904850170945558),(829,869290396399935622),(831,1012664271464551554390421651462),(848,1130529413504868521),(869,17248551009),(870,207996898847158477818741964804),(871,14352044320389790793794),(872,14499438098204019703812),(873,6107603004),(874,222849155601905810708910620676),(875,14647012050793696116740),(876,14794766178158820032578),(877,14610172612439680614406),(878,2150187987981889525463080228667396),(879,15089787958356128956422),(880,3350793),(882,14351918195407746891782),(883,14462598659850004201478),(884,15052948535398095282194),(885,14794640053176776130566),(886,14499618279578013556770),(887,1810540),(889,3252503),(891,2211005499581961129515869285007383),(892,1044961019779457187),(893,3219739),(894,1783474932475453458),(895,1044961020786155693),(896,3350811),(897,237708063293524588112805756934),(899,2498849),(900,3350817),(901,6577365011),(902,633883637574137179581516587142),(903,382846103252623385),(904,1076460377775333538),(905,31435650374687562276347921),(906,3252519),(907,468429893160771625),(909,3350823),(910,3219755),(912,3350827),(913,3726625148993857298457),(915,33551602663466231138893870),(916,1153027619828375712),(917,14905257468874591666192),(918,262472003526792244405626601478),(920,3219781),(921,3252549),(922,609136625549358370995053453394),(925,3252551),(926,7382769751),(927,3318087),(929,269902968788186869195566759980),(930,6510256181),(931,14610298737421724516418),(932,262472305979671137239970709570),(933,14499618272979467206722),(934,15053020595190753755202),(937,6308765751),(938,3318111),(939,3837386668332997222408),(940,14499438109751106387972),(941,35738289045549),(945,887309743919513732),(946,532372554352735999789439778950),(947,262469585527588075253608267780),(948,900808995714924616),(949,774708206148550700),(950,74356870862036485904154771),(951,9076622342513851834518),(953,8449590665596907053196),(954,756693807639068712),(955,1026909785281298532),(958,89070912028804),(959,1035916984536039526),(960,963859390498111574),(964,954852191243370580),(976,810737003167514676),(978,126456052408487),(980,819750800968704165),(982,8449617691592382103648),(984,125358017413317),(1000,729666712316706840),(1003,55617339674526364304334921),(1015,864780198695960640),(1017,3911146645022183063623),(1018,3246910701343672049672),(1029,609138438938069845619039060134),(1032,104465954168967),(1042,12080873537),(1044,53330676514847),(1045,83019033739289),(1054,108312365498509),(1057,70730204146716229030150216),(1065,1053962173800874068),(1068,680091924392255496),(1075,1026913084486623269),(1078,9076843046385531412643),(1085,65289927305007552445276183),(1086,633895425966095133299619405969),(1087,58830650753074),(1088,7416383839136856023180),(1090,67103352950441143751065734),(1092,117661167190105),(1094,7932955736791659724953),(1096,7895936130260004798553),(1098,609136625549371930727639359638),(1099,4058752127208774099017),(1100,9224480048271284650147),(1107,8634058123378244501636),(1109,1053968221517553861),(1111,831925026319303464896424378384),(1113,579421832369809290518511001762),(1115,125357748199465),(1126,8449599696438547857609),(1127,123159665344601),(1128,3468384250457521315862),(1129,54429986775078),(1130,4058752127206357917737),(1131,8523224525002375504008),(1132,584377824689863854081204355237),(1133,828761849185280169),(1134,117111411384392),(1135,193133457167108237248782532614),(1136,193133457167108237248983973894),(1137,884801),(1138,9445602257235738886297),(1139,15089733908562725355524),(1140,1941564),(1141,2150158270771006118228631549427716),(1142,4026982453),(1143,4026966052),(1144,1582191373794258791636246970105860),(1145,1053962173935091798),(1146,9445602264933125718185),(1147,33249297426088779860983830),(1148,436884902144081945),(1149,8707917141872414662796),(1150,491573),(1151,1044961022799421613),(1152,990910679707459780),(1153,30239120105491),(1154,463904850171019305),(1155,423386749323616326),(1156,237710482325899570871244537862),(1157,12886376509),(1158,32988905971753),(1159,126457260343401),(1160,9076798002144061595846),(1161,7969961814379738636420),(1162,4058752127208773836841),(1163,9076798002144061595798),(1164,1826926),(1165,436899747296108576),(1166,9076770979996407218326),(1167,9224480046622352752787),(1168,70730720768154582065520804),(1169,2150158270771006118235229424582662),(1170,770103),(1171,240188780625134522942491918342),(1172,9445804950007913652393),(1173,8449514108801221181593),(1174,833265447134036008),(1175,1049449226176331828),(1176,9445804952208547520681),(1177,57430765657765662059315344),(1178,98966314844212),(1179,954858789118541908),(1180,833258850064269364),(1181,8412530542063915925548),(1182,97318120980524),(1183,7121258459103539544200),(1184,571992982765573556916802297920),(1185,5839167556),(1186,574473094970082794893887996036),(1187,125906430894243),(1188,101167217844387),(1189,959376132909768850),(1190,31435502800738821360656454),(1191,8560158545546373832840),(1192,7121271975400382447766),(1193,609136625549169268745078964393),(1194,7010591510957722460310),(1195,74357461333478982599090322),(1196,869295345141883030),(1197,3691421732),(1198,6174728277),(1199,574469467638996418572978274436),(1200,56631627382820),(1201,9076626847213192241302),(1202,8560320698775009566884),(1203,8560158544446727987336),(1204,6778486829),(1205,8523368657784919367830),(1206,70126220757662197494259848),(1207,8560118012050081652872),(1208,12953501750),(1209,1062977070912282820),(1210,828761848581161113),(1211,1031425481348817032),(1212,954868679756455989),(1213,8560118009301034098824),(1214,1744450644276205706123557501714436),(1215,6510272574),(1216,53332220223556),(1217,869299194036560032),(1218,391847256133115929),(1219,7416419876731041923208),(1220,32989040205869),(1221,1062977070777532579),(1222,8523395679382683590806),(1223,5638727773255976118991888419274760),(1224,434212),(1225,1044961020786090148),(1226,1044961020786090153),(1227,8560320691627378450601),(1228,8707908163813708046537),(1229,70124745022643749386526856),(1230,450582),(1231,3800452665933491224649),(1232,3837319124235667931153),(1233,423386749323616278),(1234,499958389490360388),(1235,10846928735012479344649),(1236,70126220906306276448059542),(1237,70126147164364328548991108),(1238,574474001664461016664517189785),(1239,59380540940324),(1240,4362510372),(1241,8523364151435908800665),(1242,12885401653),(1243,8560248627436069265541),(1244,129208187396292),(1245,7248289837),(1246,88515048620092),(1247,2150158270771006118245676999639046),(1248,1108014716520554694),(1249,8560320698775009304709),(1250,1040457422299799716),(1251,8449599696438547857613),(1252,6174449709),(1253,29140413947940),(1254,74356059205296692592320662),(1255,1040457422434017446),(1256,74356870835014338048475289),(1257,25692736069540179337207812),(1258,3557138473),(1259,8560320698774203957381),(1260,40134926082070),(1261,3691372585),(1262,923333042709495965),(1263,752158319288533062),(1264,3837138964855463813125),(1265,9445795929614049476777),(1266,455615133428830169469295992983),(1267,8707903660214080315556),(1268,396356902134743065),(1269,382846103252631577),(1270,108308070072405),(1271,954868684588589109),(1272,116561655046169),(1273,454914145805574217),(1274,454916894853079113),(1275,3837377679278167588900),(1276,123155570753588),(1277,3579096243397449687062),(1278,7969961829224420925593),(1279,486445391383535689),(1280,968375087236694163),(1281,129757876101284),(1282,1031430429688086697),(1283,125909249663177),(1284,14647012065089696088068),(1285,74357461157846844609806505),(1286,9445795942808457650352),(1287,55529699713065),(1288,495453140528439366),(1289,3837386693624382169126),(1290,391847256133091353),(1291,905319193217540233),(1292,53),(1293,1582191373794443236556237485244420),(1294,30240126902308),(1295,53332220223570),(1296,423386199433338905),(1297,69822255308815611099938950),(1298,753717),(1299,31435650374687562276151304),(1300,4362510386),(1301,532533),(1302,396347005456244744),(1303,70125113957525223174881433),(1304,70125113957525223174881425),(1305,905324691513983121),(1306,131407009308846),(1307,53199119402182096639008866),(1308,396364601669238806),(1309,1810485),(1310,884781),(1311,129208187396260),(1312,129207985578148),(1313,62870636635070971071570060),(1314,65289927187904618030112904),(1315,1013416031379914912),(1316,860244157367992361),(1317,1053967671761666148),(1318,12081004605),(1319,1957950),(1320,1958079),(1321,74355948497810652570968233),(1322,1810492),(1323,50583374045252),(1324,1153027619291398207),(1325,1013416031379890336),(1326,34088551882790),(1327,1053962173263577112),(1328,101167217877155),(1329,463904850171043881),(1330,123155503587413),(1331,436884902009708561),(1332,8523395679932774949014),(1333,193137990638882247014325813254),(1334,8781690636508180562086),(1335,7969885235041178214486),(1336,2150185509078721673959301611405318),(1337,633883637500336694137533497496),(1338,7711207445555250233352),(1339,864791188107345973),(1340,869290396399902854),(1341,609136321915757308587025834118),(1342,4482927558662444386088048768786577),(1343,131403317862562),(1344,14610298741270015131708),(1345,7248552021),(1346,8449410519962276364451),(1347,3984965149813551734820),(1348,884789),(1349,334876235052376343795288200741761162879126),(1350,1058471818326024355),(1351,31435797948646749224091656),(1352,15905595477),(1353,8781695141208057897161),(1354,6510305340),(1355,495453140528439334),(1356,1582191373794258791633498526580740),(1357,31435318297265438485454865),(1358,1582191375910395534341555578077188),(1359,23576488700423519739183108),(1360,35738289020969),(1361,4827797863492606607893446817030214),(1362,999917878961684551),(1363,1237047),(1364,274854729019061305799199555590),(1365,684593876966907928),(1366,1053962173263904832),(1367,1053962173263806516),(1368,50583441154067),(1369,3025513753557407571987),(1370,3837107435809445978117),(1371,436897545118228497),(1372,262472608284849956899566780422),(1373,35737819324454),(1374,3837377679278167629860),(1375,3726638666390681591849),(1376,463926291855884326),(1377,463926291654434857),(1378,436897548205727814),(1379,463926292661215268),(1380,105559626522677),(1381,74356833941526190629372056),(1382,83019033681928),(1383,6510272577),(1384,262470492148165809933201719312),(1385,9076599814069012185220),(1386,14610172622887255670790),(1387,3800421139085892444185),(1388,5905784839),(1389,9076653868811559428119),(1390,807168341448910074680627986440),(1391,253975),(1392,77682560577619534917451926),(1393,53332421574741),(1394,1564782),(1395,7933059319031923941522),(1396,770113),(1397,9076843046387409870887),(1398,148379895306585960579731324446134734209028),(1399,794655),(1400,1491011),(1401,79),(1402,235228555994759613458237407236),(1403,237708063957665923211175526406),(1404,270367),(1405,17614096564060207266827845465075138564),(1406,127008962355369),(1407,396364600662450198),(1408,292768063391211537),(1409,5905834009),(1410,14462679751585358856222),(1411,14228553812),(1412,35738154688537),(1413,8560262138234951311496),(1414,105784551419032553904578590),(1415,1582191373794627758048966672064521),(1416,1071984270166646947),(1417,436900846605959193),(1418,6241869889),(1419,973052910733338980513516994626),(1420,3837233542096906035205),(1421,490942942824538189),(1422,130857454854279),(1423,75566940325728392431321220),(1424,396339309344661509),(1425,48384216539213),(1426,831925026245498467605738160144),(1427,468430990793293859),(1428,436899197540278304),(1429,3837251552646923583513),(1430,4161151023),(1431,4362444841),(1432,26598397398572473734340630),(1433,7822234731705210650708),(1434,468400752277372933),(1435,117110203424822),(1436,396352504088174609),(1437,396351403972616217),(1438,106115154485412),(1439,486445941138989091),(1440,14462598669197530759174),(1441,436884902009765913),(1442,9445746397716005068960),(1443,3691331610),(1444,3837125451857222836232),(1445,7181140013),(1446,68614657803417266240544902),(1447,69823915659915026832359586),(1448,3691241497),(1449,468400752277348360),(1450,3837377657284981891077),(1451,3837170491702391414819),(1452,65965048824849939653355528919397318662),(1453,963859391236481110),(1454,50583642505301),(1455,17614096578917603432241712414689796112),(1456,1062976521022021796),(1457,8449626689441224130645),(1458,901175),(1459,50583441154115),(1460,819754649997312054),(1461,53332488683599),(1462,815246101426765868),(1463,125906229436460),(1464,1031425481885761580),(1465,1031430429822328876),(1466,31435318297265438485454873),(1467,123157450342496),(1468,1108014716520554662),(1469,3911169162471503659074),(1470,8560158544446459527332),(1471,117659892129878),(1472,31435318265738591692202009),(1473,129208120172745),(1474,490947890224078903),(1475,65288746528717261757423752),(1476,968391031162069145),(1477,292766963879583761),(1478,2048768509300306193827614299308036),(1479,98967589756989),(1480,3984965149813753159748),(1481,7181475900),(1482,414381199403425860),(1483,30239925551130),(1484,1058442681066487971),(1485,3837377679278167367685),(1486,810740296265998376),(1487,1071983718397567139),(1488,436889298781077529),(1489,6510256188),(1490,6510256193),(1491,7969822190145161576581),(1492,1040432681274597526),(1493,436889300391763993),(1494,70125113957525223174865041),(1495,70125113957525223174865049),(1496,609134207218054320003411591318),(1497,6510067743),(1498,118478309341894969366020102),(1499,544758907139085341769740632196),(1500,6778527789),(1501,125356473598052),(1502,7084364964908001017920),(1503,70126146975193350909526149),(1504,6912720943),(1505,6912745519),(1506,70124486732196270763475077),(1507,89070979194964),(1508,1107986675685277831),(1509,1026937274548166740),(1510,14610276223271878279228),(1511,463926292795432998),(1512,999917328065290387),(1513,70126146975196649444638853),(1514,959365687549337652),(1515,2048763553912928799536269800636422),(1516,824257699868868660),(1517,454911946580967497),(1518,70125113998062017867710609),(1519,1040457421293019305),(1520,1112518865903722660),(1521,53332018733109),(1522,126455314186407),(1523,51682885672982),(1524,55531847393340),(1525,1008911880922800224),(1526,1026920777310019647),(1527,1026919682362122292),(1528,1941725),(1529,896315842521931922),(1530,14831493165),(1531,6641557535997004234804),(1532,3579064689608527888401),(1533,770095),(1534,6510256173),(1535,6912663593),(1536,53332555579425),(1537,55531847458861),(1538,116560312827969),(1539,117653650448391),(1540,3557138458),(1541,486445941139349577),(1542,1827007),(1543,100617462030500),(1544,954863183070724150),(1545,1031430429688012966),(1546,15905333293),(1547,1941549),(1548,963864884767342636),(1549,144294678971646624732516993322805295824902),(1550,117659824472129),(1551,7248289845),(1552,8191327264458348740791),(1553,105565465796743),(1554,436897548205727809),(1555,126455917625409),(1556,51682952798215),(1557,28412634741267803999961094),(1558,109413554995353),(1559,900805694293991495),(1560,1035937875927687239),(1561,7895981136015614378006),(1562,864780199165837376),(1563,123157450268768),(1564,3579096243395906486332),(1565,4990027424925837958047500244033682),(1566,810733701343912001),(1567,1947304460244021115265403127529478),(1568,864780199434330176),(1569,123158188687456),(1570,55617340003333672759754888),(1571,8264956585625143885920),(1572,8264956589474239889504),(1573,98966516015165),(1574,3837386691973973581859),(1575,532512),(1576,69823731196985586012823705),(1577,810742497436934209),(1578,117110874513472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x315e200856d0119 0x25ec4af4c598c0a 0x315e3058c5698b7 0x1fc4618860b0119) (w 0xb244db8c5a811b 0x30ea618c0650c56 0x4245454c3b8196 0x2a2e10986ad066e)) (q (w 0x1ab430e895712d9 0xdb44bf49578426 0x61c0bd893312db 0x1f5c4348065025e) (w 0x5ee19b856d09e6 0x252a0c3ca8b1281 0x1abc61d4941819e 0x13cc2b689269297))) (q (q (w 0x249c618886e924f 0x1f5c080810510d2 0x21c42b684f302f6 0x49408a894b081e) (w 0x1e6c4358123066e 0x61c3f588770f3a 0x48c19b81250186 0x315c45040c39886)) (q (w 0x2cca0bdc4f11186 0x7cc12581b3158e 0x1dbc0f98a12830f 0x2f3c1648186924f) (w 0xcdc0668927020a 0x5ec5bf80d90fe2 0x5ee3138603066e 0x228c0c3c3db1285)))) (q (q (q (w 0x232c46288a3917e 0x2e1a0bdc62702f6 0xb2416e810508fe 0x31643b442dd866e) (w 0x7941bf877f0eee 0xb7412a897b03c6 0xcdc06682f702f6 0x4b461180c309e2)) (q (w 0x4940918337081a 0x3bc4b18c4682f7 0x230446784011472 0x5ec46488bb113e) (w 0xcdc06180cd025a 0x5ee20681250246 0x26aa493c6af16fd 0x252e0f2862701ba))) (q (q (w 0x2362b680d90119 0x232a4d5c4f1066e 0x249c4a589ab1146 0x5ec61b86af0d32) (w 0x2fca0bdc1230186 0xcdc084812d12c6 0x25140f182549147 0xbdc19b862b05ba)) (q (w 0x308c451840f016a 0x48c19b80c3019a 0xf3a05ac17b024a 0x24ac27e83f30082) (w 0x3342188945066e 0x103c06e862b05bb 0x30c0bd80b50d5e 0x288a05ac1250246))))) (q (q (q (q (w 0x1ab41098c2302ba 0x48c19b80e1016a 0xc3205ac0c305ee 0x5ee17b833703ca) (w 0xcdc3c0812112c5 0x25b424044fd80b2 0x17c01e84fd05ee 0x18142008a8e89fb)) (q (w 0x227c46088c7119e 0x13f4451c8c91176 0x4b402280c302f6 0xcdc05a8065081a) (w 0x30c06681250246 0x1a64032894a825b 0x2344a4877e82f7 0x228c19b84f116fe))) (q (q (w 0x19402c804502f6 0x30c09680cd0d5e 0x4aa046c123016a 0x57408080990362) (w 0x314410984810ede 0x17c070808d0d5a 0x49405a803d00b2 0x30c17b8123066e)) (q (w 0x1bac15d8b34811b 0x3f437886f50eb2 0x11f433383c90ade 0x17c417886c5006e) (w 0x241433c88d511a6 0x76c3ba40b583fe 0x243c05a40c383de 0x48e42a880d06f6)))) (q (q (q (w 0x496306837b0169 0x48c28d885d102a 0xf6c4134123822a 0xf8c2eb412b9066) (w 0x5ee23e8aa8825b 0x17ea240c56d0ea5 0x1642278c66103e6 0xd2c43844fd8146)) (q (w 0x19e446984ce8b23 0x133e0ff860d0d8a 0x1c4234cc0a50e05 0x1c462fe85f70346) (w 0x309a451ca2b106d 0x7b41fc48cf816a 0x133408a88ce91a7 0x243c04688a30a4a))) (q (q (w 0x25fc09188c4919f 0x23446784110a36 0x233e4da82248247 0x280c22988d312e5) (w 0x18bc42587430c32 0x1b0c4fa86430ad6 0x9ac2a78a830d8a 0x20ec4208c53107e)) (q (w 0x23409188a3119e 0x25fc60e4123980a 0x29aa091c1230a36 0x29b42c983ff0e26) (w 0x50431786610912 0x153c54186c50d86 0x21a430b8abf10ea 0x1e6c432886b0a4a)))))) (q (q (q (q (q (w 0x298c43b85ff10de 0x139c52e81fb03e6 0x146c4bf88708283 0x48c42788390282) (w 0x48e06c808d022a 0xe14091414186ea 0x48e0468141109e 0x48c4038ba51025)) (q (w 0x3640d788488247 0x205c3db88ad022a 0x892091c12310e6 0x2b3c42e414186ce) (w 0x89601583fa835f 0x20dc2b68a7701f5 0x454428885710ba 0x50442340fb89ce))) (q (q (w 0x3ec240837b0a2a 0x14540d740fb8a2a 0x276c5338bd6835f 0x230c3a9856f06ba) (w 0x2314550882f0262 0x221c44e8617016a 0x145408a88a90f66 0x6bc240837b0a42)) (q (w 0x120440a40fb81f6 0x145404680fb100a 0x213a0d7c12301f7 0x2340d783fb8b22) (w 0xe0a0d7c1230a2a 0x1b142b9835d13b6 0x205c43988c106f6 0x6bc45687b710be)))) (q (q (q (w 0x23408a81230a2a 0xdc01c831a8247 0x120609887fc835f 0x185c05a89f50ffe) (w 0x1fe43f2851b0fe2 0xdec2a78c251542 0x4543f487e70fee 0x48c04689ef09ce)) (q (w 0x5ae0b5867e816b 0x1fac09180b50fc5 0x3ec09187fb0246 0x48c3fd81230fd6) (w 0x3ee0fa8726816b 0x48e046835d1821 0x1b0c2b486611015 0x1aac18d81f30d8a))) (q (q (w 0x2e940a088448b23 0x200a33fc12306f6 0x19fe33f881317c6 0x1c4e0ed81ef0efd) (w 0x102453480ef0b21 0x19fe06c867e8b23 0x10c2096c1c50259 0x17c23d9c9450062)) (q (w 0x27d4240480b87fe 0x1f943ff85910fe2 0x2a843fc81250ad2 0x30f42a7897f0d8a) (w 0xdec33f87e30fee 0x2d605a81150246 0x21bc56480d91071 0x7fc54b41238fd6))))) (q (q (q (q (w 0x2d605a8122824b 0x1792091c37b0281 0x48c59b414187e6 0x1ae461c87528247) (w 0x20145ce848186f6 0x23418080b50246 0x164607088368247 0x164433fc35d0901)) (q (w 0x217643d86c49083 0x2d4091808d1081 0x1dec24586de8247 0x2d2245c6690e4e) (w 0x2fac09187eb01b6 0x48e0f08be0816b 0x11ee23e847b0d8d 0x252406680dd0fdd))) (q (q (w 0x210649c88390d8f 0x5cc1d380a70b25 0x22a63028a1090f7 0x2d45d28ac91081) (w 0x210606c8844816b 0x21bc3fb848106ce 0x2d604680b510b6 0x12023d8c7b11201)) (q (w 0x2d40468b37136a 0x120433f88368903 0x120605a80e1011a 0x269233fc8e70dd1) (w 0x315405a48cf8c22 0xcf436340b58902 0x28c0a187028903 0xd641d183a50516)))) (q (q (q (w 0x22b408a85ff1576 0x217c439837b0f6e 0x2d44fc808d016a 0x2d602888f0811b) (w 0x50e2868a650fb1 0x81a2ffc56b0d89 0x11412742078cc6 0x15340bc46c783e6)) (q (w 0x306a0bcc45f0c5e 0x1b843a848d39696 0x2c8c20a848f00aa 0x13142c9811f0142) (w 0x198434340558a02 0x2ae43a888ae8143 0xcbc46d44158dbe 0xa9447d448f85ee))) (q (q (w 0x1b8632486b48a03 0x8da3a8c6450d69 0x1a32457c0530c2e 0x7b415548d58cb2) (w 0x236e01583f88557 0x1b0a493c1db1315 0x1ada495c43915d6 0x2c241b88b8b02f2)) (q (w 0xdd4361835d0d72 0xe6c0468ba50fba 0x28c14788de82f3 0xd7458483a3074a) (w 0xdd43db88ad0d86 0xe6c0bc808d0fba 0x59c4694179974a 0x15343ad83a50562))))))) (q (q (q (q (q (q (w 0x22b41b486b90aa6 0x2343ee888b0f6e 0xdd40bc8ba50736 0x7a40eb877482f3) (w 0x78c3b5475b9002 0x78e3ad81dd03a6 0x10d6010802f0869 0x30a3adc6ad1415)) (q (w 0x13ac4cf40c383ca 0xffc4ef44eb8946 0x19244d0819e9273 0x27fc20085710ae6) (w 0x1ff43f687f907b6 0x1df42df894a833f 0x252e06c87f0928b 0x258c06e80cd07a5))) (q (q (w 0x1abc08489fd1846 0x258c616496d8a32 0x25b6357810912da 0x148c032862905b9) (w 0x26ae0658bf69317 0x2624efc0d90fd1 0x27be31582c9175a 0xb244f7820f0499)) (q (w 0x51c1c14a0b8c56 0x8d21c1c371074a 0x51c3814a1180a6 0x288e14a87269427) (w 0x210e00a800d1085 0x1b824e8c6af13a1 0x2b6c08e46e18aa6 0xe0e1c186c494bb)))) (q (q (q (w 0x15cc14788d311c1 0x1b1436183a3074a 0x238635c854d0aa6 0x23841d1828f1211) (w 0x238636181790b06 0x262484c759062d 0xc12531c03f021e 0xbdc5b442eb85d6)) (q (w 0x896236822494d3 0x50a436c6ad10d9 0x3644d541438b06 0x2a2e01f8b4c94db) (w 0x172224c6190891 0xec23c405d8d3a 0x26b628d89ac88f3 0x4a4a9c69d12a5))) (q (q (w 0x1ab453d401385fa 0xb3e00882ce94f7 0xaaa092c6090249 0x88c00142ab800e) (w 0x18260f38bd28007 0x6c230ec61d1129 0xf345c641b18d5a 0x25b6198896c912b)) (q (w 0x82223bc4770d31 0x38416e42098446 0x11f623e848a85bb 0xaca245c4ff16c5) (w 0xda446942b38c2a 0x10565b584148d33 0x4a469c6231359 0x1ab430e40138d5a))))) (q (q (q (q (w 0x26b63088a868c3b 0x1a6216ec06505b9 0x28c50946998562 0x1b14509c3a50746) (w 0x1b12543c47b0f0e 0x84c195414b8296 0x19242e94a8f8d5a 0x2aa61ba88e0952f)) (q (w 0xd743e787d50f06 0xe42f84abb9556 0x364543403b8076 0xdc40bc858306ea) (w 0x10d416e4a8786ba 0x13aa16ec5230c56 0x23820cfc7f9033e 0x20241ba843586ba))) (q (q (w 0x67a275c80f0f16 0x252c2818c0701b2 0x22820cfcaf31786 0xb740cf860b0c0a) (w 0x179c275896d081e 0x67e543839b02f2 0x203c3c588091551 0x364066894485bb)) (q (w 0x25b406e840f1316 0x12ec0cf835d05ba 0x2a1c1cd81790bce 0xd741c1419f9576) (w 0x7741b487c685bb 0xdb4164824d11c2 0x1884109875b02ba 0x1ab46118aab0f8a)))) (q (q (q (w 0x1e0c3ea87cf0fc2 0x13ae54382f70736 0x1df2407c0d90ffd 0x33406e87e30362) (w 0x117c319494581b2 0x3a406a87d08c67 0x12e02580b49297 0x21b405ac031079d)) (q (w 0x16ec30c8a030bb6 0x1b0c278831a92db 0x174420d44f181f2 0x14bc25484d09317) (w 0x110406983ce89a3 0x3a43be4a878996 0x2aae2208bb69553 0x267255fcaff1429))) (q (q (w 0x3e455f485d90ba 0x4d438086e8957f 0x18bc2d985ec8dd3 0x2b6e32b85da958f) (w 0x1246372874f0921 0x1b9632686470e99 0x1ae45a5845f0e91 0x152c3724aeb8d6e)) (q (w 0x117c29781ce95ff 0x1d0a0e7c6b70d72 0x13d448d4b098c5e 0x1d2c5828b7a89eb) (w 0x1944b7491b95e6 0xcc40cf84ea92df 0x2340bc87d889d7 0x1c3e841798736)))))) (q (q (q (q (q (w 0xe0c4704b05801e 0x160c599c35d1647 0x1f3c3c1837502f2 0xd9c5914b378faa) (w 0xaf438381769647 0xe9414780a315f2 0x25a415ec6c30746 0x20ec599436786ce)) (q (w 0x203a383c47b0f26 0x13ac0cf839b128a 0xc3c0bc85830e0e 0x1c1e1478a12833f) (w 0x160c0cf8a0f06cd 0x67e59b837502f2 0xdd442584eb0869 0x223c3dd8b37061e))) (q (q (w 0x22c4591819f1162 0x160c0cf87bb111e 0xb720cfc37502f2 0x1e0c0bc82dd8b06) (w 0x1f5421a43678faa 0xd9e1b387830f9e 0x160c3cb88511665 0x11ec1c1443588f6)) (q (w 0x15345ca44eb835e 0x160c1ae84ea8fab 0x20da21ac179086a 0xe6c4708a7713be) (w 0xd9c428879710ae 0x67e1ba819f086a 0x1b1436187070745 0xd742c181af08f6)))) (q (q (q (w 0x67e0cf837502f2 0x6be4268409108d 0xd9e19e862b12dd 0x1ebc452837505b9) (w 0x22f216ec19f02f2 0x160c15e819f12d2 0xb7616e837502f2 0xe6c16e89791081)) (q (w 0x67e0cf87f70fb2 0x1b5c17481b91395 0x28605086c085bb 0xb74174c1c70611) (w 0x1c143cf874a8613 0xac457c81770e06 0xe8c1d28b4b0572 0x160c35c854d0aa6))) (q (q (w 0x5de1ba8af302f2 0x1e7c3618b090d6d 0x171c0bc85830706 0x1ae42a9854d033e) (w 0xdd415e42b195e6 0x5e60bb81790b06 0x5dc0bc83750561 0x5e646c85dc82ef)) (q (w 0x264c158c46d11b5 0x19640f082d1050e 0xaf65ce8b8f0c4e 0xf6c60586b30989) (w 0x2bb42e943838c22 0x10d63ea88950bae 0x2da23dc32f1415 0x18bc5af44eb80c6))))) (q (q (q (q (w 0x1b0c2a68553051e 0x28c57986b90d6e 0xdd41d281670746 0x28822ebc35d0a0e) (w 0x193435e47038ad2 0xb2427546bd8aa6 0x1c1604f811e89d7 0xc92383c1451675)) (q (w 0x14a42d1479f868a 0x29540014841968a 0x229624787e490af 0x10ba458c92716ed) (w 0x101451c48d980c6 0x157c2ac845091b7 0x2386203898a88a3 0x1f9a4a2c249124d))) (q (q (w 0x1f8a1b2c7e506ca 0x38c5b648a5914a 0x23ec037809892df 0x6ee0e581ba92f3) (w 0x2b6a0e5c1d50499 0x18ac4cb48ab9156 0xbfe17f876c9317 0x78a054c04f0151)) (q (w 0xddc47c476d81aa 0xda40b883a90572 0x265e12d87f686ef 0x13524efc6570d19) (w 0x26c21e5c3c90796 0x174a4d8ca09038e 0x5143fa4a0988b6 0xbdc19683228feb)))) (q (q (q (w 0x100430585f09417 0x65453c808c94ab 0xe7e1cf8a6a832b 0x29de0d181a70645) (w 0x2b6e0f2862704a9 0x44a576c36312d1 0x7bc1e8411382aa 0x2082584c9c503b6)) (q (w 0xf4a591c35d06c6 0x2cf2599c1ef03b6 0x189c46a476d8eda 0xb3e10582ce91ab) (w 0x264259bc0e70fd5 0x2cdc41c8b3b8366 0xd3c14886c2966f 0x6f450e4291870e))) (q (q (w 0x117c5638742968b 0x135a563c6b70d72 0x73c1d14b4d8ada 0xd740e7c6c50d86) (w 0xa5c5874b5f86ea 0x7fc33c81250632 0x183e3078a1096c7 0x54423c804d0235)) (q (w 0xc6450a81ff03f6 0x3e425184d51442 0x23be4da88ee82a3 0x1f9a42ec38510b9) (w 0xfac4534a1186c2 0x53407e43eb87e2 0x2a5a07ec319062a 0x12ac254876714e2)))))))) (q (q (q (q (q (q (q (w 0x12e408184e0829b 0x18844a9875a8207 0x15e0f3805687e3 0xae015846d07f9) (w 0x1d1a0a0c6290281 0x79e5a586bd0da6 0x4245c489631281 0x279a1fec3370d5e)) (q (w 0x14c434a446d8b76 0x229e32586b48ecf 0x20e24a0c6251331 0x10d24f3ca1901ce) (w 0x2ef25b4c6e107b6 0x7ac068848b0b7e 0x164c053823696d7 0x2c4a5b6c16f009a))) (q (q (w 0x153c20a8ab902d2 0x1b0c14680c69717 0x2db45c580c783ea 0x1d445b484350ba2) (w 0x21d43098b9b0dc2 0x2343e68ab116d6 0x20e43cd886b10ca 0x153c27f85831432)) (q (w 0x22ba046c9e710de 0x21ba435c27504ee 0x23459189e71746 0x279c541886e811b) (w 0x2bfc35b408d811a 0x195c00649e78d72 0x175c0bb4aff8ca2 0x272a5b4c4bb02ef)))) (q (q (q (w 0x9ec12f4b6b8366 0x7dc1ab86c30c6e 0x9ee1c282ed0872 0x1dfa5c5ca61029d) (w 0x53a5c6c1e903ae 0x18ca0a7c30d05f2 0x1adc35c80bb0a66 0xbb418b835100fa)) (q (w 0x232a03ec35d06de 0x2e3441a89690e26 0x18ce07387fe86df 0x1f842eb8b95917e) (w 0x1dfa43bc877101e 0x3bc4ec477f81d2 0xdbc06887fe973b 0x1ffc0688b8c86df))) (q (q (w 0x2cf41b78363106a 0xe44040436f90ee 0x1b5a5c6c3c3077a 0x300c41a4bad87c6) (w 0x1b244644bb785aa 0xef41dc88bf176e 0x53c0688712976f 0x2edc0a7c8cb0ffe)) (q (w 0x300c45f47138c66 0x6443ff46338c66 0x18ce38986331192 0x53c3198b8b1069) (w 0x1c4e40787e08c67 0x173e54185cf0989 0x203e36187511445 0x1a4c25283e1062a))))) (q (q (q (q (w 0xdb444984c1098a 0x218c38986330a0e 0xf8c26143e186de 0x16c42d780f111d6) (w 0x1efc1768695062e 0x141c1b688b51126 0x20d22d8c54d0aa6 0x12f45c8864b14b6)) (q (w 0x153c46481910b62 0xdbc431863307c2 0xf863ff87130a0e 0x173a2d8c191148d) (w 0xb6c2d888c90a9e 0x1ffc1f086131036 0x1dfa1f0c7130a0e 0x20d22e7c0d514c2))) (q (q (w 0xf8445f85cf15da 0x2d2c48d414f829e 0x1c1c0a388d087c3 0x2e522e7c0f50232) (w 0x53c19d87e10a0e 0x1de43aa8b0c8c67 0x151c35a862f0cd2 0x64407388bf0006)) (q (w 0x276c36286c30ffe 0x206c19d87e116a2 0x160c1b788630672 0xe142668633029e) (w 0x2672319c36f10c6 0x18cc462871381f2 0xdbc431833b0fc2 0x5bc36f4633829e)))) (q (q (q (w 0x11f439385510b26 0x19a43bd856b0ade 0x1dee2a586b48eab 0x2a0c34a86e906ad) (w 0x1d5431786350c6e 0x249436180f10ad6 0x276c1c2899d12fe 0x232428682ed16a2)) (q (w 0xce43f0881b0c66 0x224c3df814f0676 0x21dc1b78863116a 0x53c50c884c829f) (w 0x72e10581ca829f 0x29121b7c059177d 0xcfc12a46338a36 0x4a44ac463580ca))) (q (q (w 0xdb44e6412994f2 0x15b4269897f01de 0x1dfe04e841c8dd3 0x424319895914f1) (w 0xe0c39147bf80ca 0x5c13443838a0e 0x1c007877c84d3 0x39c3be47238022)) (q (w 0x1fbc3f0c5d7126e 0x1dbc5e48b05065a 0x1c01f800f14d2 0x23c04380410022) (w 0x1e523b7c7990122 0x1dbe3b787ff9432 0x1ffa40dcbc70ef9 0xa41ac799065a)))))) (q (q (q (q (q (w 0x12ec2a38a1914da 0x1e441b18aeb0d72 0x16c416d82d50f1a 0x15c43d187ab0022) (w 0x1ed44bf87b90322 0xdb439186c50d5e 0xfc02088350642 0x1fba2d8c7990ede)) (q (w 0x3c00385b11456 0x1f8458247238022 0x21c39187950662 0x4400780070fde) (w 0x23c2d883971022 0x1372198c7990122 0x28ec076437386e6 0x1e74271833b0f2a))) (q (q (w 0x13742b486c506f6 0x1ed43dc87a70f0a 0x13b427f85030a0e 0x1c01f800f0f12) (w 0x139c19880430022 0x1c007881a81db 0x3b4271c4bb0022 0x3b41b9889081db)) (q (w 0x44003803f001e 0x3b627383310086 0xfc4ae8a6f0b1d 0x30aa2d8c0ed0086) (w 0x15a42c680a5174a 0x16c44ae87b509ba 0x6402187ab0066 0x3b40088789022a)))) (q (q (q (w 0x1c271800f007e 0x6427187890a9e 0x138e0088007001e 0x16c651080f913f5) (w 0x256c00d819d0789 0xc64149825b0f2a 0x134c46886930956 0x4643be809d0b0e)) (q (w 0x3e42e785b10236 0xcc40088007001e 0x15a44928330813b 0x10c01f83c589ba) (w 0x12ac04e87b48957 0x2c14003800f0032 0x276076801109c6 0x233c2d8c6190f79))) (q (q (w 0x11f423c8b1d0826 0x1cf433085eb0f82 0x1634269816f0952 0x15b45a6838d09ea) (w 0xc6414987a30066 0x3b44c280f905ca 0x5bc2c944138662 0x104c25587b488f3)) (q (w 0x2c14003800f0032 0x1e5404e801109c6 0x11f612d877c8827 0x44003800f0aaa) (w 0x12ac1e287b48957 0x2c14021803f0826 0x27604e801109c6 0xf164d7801f0ba5))))) (q (q (q (q (w 0x96c209c2d70f29 0x133429384bb0efa 0x4404e8007001e 0xe0447844ab8662) (w 0x1e543b5893f0f1a 0x2ac45d18a2506c6 0x44003800f0a9e 0x3b4020803d0f46)) (q (w 0x5a40b8879d0662 0x144c3c4816f0f56 0x2c1425587b5013a 0x44003800f0032) (w 0x3c008847c8703 0x104c269c4bb000e 0x27418c83810a56 0xb5c19843818662))) (q (q (w 0x1ef44e787c08827 0xce416d898689c7 0x1ef227ac041007a 0x2a643e08b9b139e) (w 0x1e8c3d5823303fe 0x138a293c3310082 0x138e02086130c1a 0x17c434785b3162d)) (q (w 0x1b7c37387410806 0x24140ff8235051a 0xcc43d187ab0066 0x286c14682348067) (w 0x2e6c0db88f1153a 0xcc3e089cf0f7a 0x13d43c684e30a4e 0x1044289878915c6)))) (q (q (q (w 0x27402087a30f56 0x5bc25587b501da 0x640b8879d02d2 0xcc40788007001e) (w 0x445828381022e 0x14aa019c4130f2a 0x104c3ca803301ce 0x274003800f0efa)) (q (w 0x134c3ff40338022 0x241435f8124822f 0x18ac312878d0f7a 0x27b4217428d8662) (w 0x12844c6814f051a 0x10c01e803f0982 0x121c2b4854f01da 0x1ed42a78b130b26))) (q (q (w 0x27429580330956 0x2c1407681170f12 0x44003800f0032 0x384019c33105da) (w 0x1e8c3d5807c813b 0x2744768794822f 0x2743ca83610662 0x8c404f8232813b)) (q (w 0xa360088a6c813f 0x643be854f144a 0x1c04e87890066 0x17ea019c011001e) (w 0x10ba04ec7c10cd6 0xe06021803d092e 0xe043d38ad70139 0x27619880430082))))))) (q (q (q (q (q (q (w 0x2b5c1ed85b10f81 0xbb40a843818662 0x18ac3c644138662 0x2741c087a70826) (w 0x151c2288a5707ae 0x3c3be828d160a 0xcc1808011000e 0x2104019409d81da)) (q (w 0x28842b484cd0976 0x1b241988011160a 0xc04146809d0322 0x1c00780110efa) (w 0x45c198409d8066 0x1c007809d0fde 0xcec097409d8022 0xf401f8519032e))) (q (q (w 0x1e340ff860e807b 0x1b241df82ad05b6 0xfc0d640ed8662 0x53a020c0430082) (w 0x145c3d3804101da 0x2d942b4866109ba 0x10c01f8399124a 0xcc41878091011e)) (q (w 0x1c007877d0322 0x1e74008803d160a 0x1e019809d0f6a 0x175c3c2851906e5) (w 0xfc04e87b5000e 0x1e01983310086 0x23c00384d3126d 0x1e3ff80870122)))) (q (q (q (w 0x1a0a007c54d16b9 0x18640a740118ca2 0xf646b814e8067 0x19c201fc5e70819) (w 0x179c20740418bce 0x21e2dd814e8087 0x53a047c5e70b89 0x17f40a740918bee)) (q (w 0x3b62fc814e813b 0x53a08bc5fb029d 0x179c11041ad8c02 0x87e2f3821e8443) (w 0x53a146c5e70f49 0x186c0a742ad8c3e 0xdce356814e8663 0x53a1c0c5e70c59))) (q (q (w 0x18840a743998c46 0x103e355814e881b 0x53a109c213029d 0x19ac0a744138b86) (w 0x12ae337814e88a3 0x53a204c409029d 0x8340a742198432 0x846108814e841b)) (q (w 0x53a10dc21b029d 0x25ac0a74217842e 0x138e4e7814e89a7 0x53a27ac9a9029d) (w 0x177c0a74527938a 0x16c62f3890e8aab 0x53a2ddcb11029d 0x2d840a745c3973e))))) (q (q (q (q (w 0x177e32f814e8b8b 0x53a2fbc735029d 0x2de40a745f99406 0x17f65c1814e8bf7) (w 0x53a300cb4f029d 0x2a4c0a7461992e6 0x187e57e814e8c37 0x53a14fc5e7053d)) (q (w 0x17040a741318262 0x18864d9814e8b83 0x53a2fac5f5029d 0x2c40a74623931a) (w 0x1126224814e8163 0x53a2f3c5e717c9 0x234c0a7461d8c3a 0x197e436814e8c5b))) (q (q (w 0x53a335c953029d 0x4c0a7405d80ba 0x19be53d814e8027 0x53a0d8c1b1029d) (w 0x1c440a746719752 0x1ab64ab814e8d57 0x53a388cbdf029d 0x25b40a747238eb6)) (q (w 0x1d06547814e8e6b 0x53a278c4f1029d 0x24ac0a7475b9382 0x1e16584814e8edf) (w 0x53a1f8c3f1029d 0x84c04e414f88da 0x2362236c40d06e6 0x2ec23c6c62b0936)))) (q (q (q (w 0x1abc4fe81090a32 0x1e842eb847c8f23 0x144c26d447d9456 0x15bc57c858e8f2b) (w 0x1e764b8884e8f33 0x23aa01bc037026d 0x4de5cd800f1562 0x1b92182c35f0609)) (q (w 0x1adc5128c090a66 0x100c593435f86be 0x54439d8a1b0a67 0xabc58786db0632) (w 0x18340ff82310466 0x42419a8ba68dcb 0xa7410e47a39226 0x2660038098843b))) (q (q (w 0xb1214ec00708e9 0x1c24142c5800e 0x120e003888488eb 0x11321e9c00707a5) (w 0x1c4af444d800e 0x112e003844a8f4b 0xf3a1eac00707a9 0x1c16943cf800e)) (q (w 0x1216003848485a7 0x2c7a29cc0070a71 0x1c16447a7800e 0x177e00385de8593) (w 0x19ea3b1c0070ec5 0x1c386467b800e 0x159e00385668e1b 0xca23b2c0070ec9)))))) (q (q (q (q (q (w 0x1c5694329800e 0x20600380808f57 0x19ba3dac00714f1 0x1c555466f800e) (w 0x1cd600387348f73 0x11ea3dec00713dd 0x1c275447b800e 0x1f060038a8689d7)) (q (w 0x2d23f0c00712f1 0x1c42e40b5800e 0xfae00383ea8fff 0x652408c0071665) (w 0x1c0944195800e 0x1efe00387be8253 0x1aa2003c0071719 0x8d240dc4b1081e))) (q (q (w 0x290a138c23304e2 0x13c51342d985b2 0x16ec5288322906b 0x41419048418432) (w 0xcfc1d88081109b 0xf0c16f847490bb 0xcd4436c3bd10c7 0x221623a83c090ef)) (q (w 0x22461f8805f08e9 0x21dc1dd838f0f69 0x22d60228acc9127 0xdcc335803d064e) (w 0x1ed4097466b8426 0x231607387fa917f 0x45a464c51309a5 0x102408148cb881a)))) (q (q (q (w 0x2316462884891a3 0xa72104c33b0411 0x1e120c0c8930302 0xbec00c478581aa) (w 0x26240df401985f2 0xcfc51741bf85da 0x234e2df83d49127 0x235e0d986430bf1)) (q (w 0xb6c519847507e1 0xd521f8c2130666 0x25a4463426f84de 0x1b4c35e86f691b3) (w 0xd8c1c2899d0d6e 0x236441846bd85da 0x1adc1b188308da7 0x243e176869491b3))) (q (q (w 0x27e246cc64b11b1 0x19840d649139432 0x8342068b7c9257 0x18944b2493783a6) (w 0x8cc139860e92a7 0x1834418889f00a6 0x255e0ff89130fba 0x1f72462ca191189)) (q (w 0x1b6a4afc91316a2 0x25ae5ac8235009a 0xe2c333826d0531 0x14c1ce86e5055e) (w 0x1adc138804d008e 0x2cf442f81ff12be 0x1edc5bb819b03b6 0xa9c46388ad1116))))) (q (q (q (q (w 0x231445d85070c1a 0x212441889130fba 0x1894458426d9432 0x190c15388c712ae) (w 0x2864424883104da 0x28041c7821e873b 0x1abc4a387ad05fe 0xe7442f832d167a)) (q (w 0x20c440b82a7118e 0x9e21ceca191092 0x250c5bb83d703b6 0x286442488c51176) (w 0x1b941ce88c08dcb 0xa9c463826d0c86 0x20c2136c8171062 0x621cec8c711b2))) (q (q (w 0xb6c56d8a050042 0x2864424826d0672 0x8645bb4019873a 0x9b600c8a191092) (w 0x9b41cec6bd10bd 0x22ec41888ad1116 0x222c1ce426d918a 0x231445d8831115a)) (q (w 0x10346248b7c8dcb 0x212417b8327018a 0x1b9400c83731432 0x138c44f47ad84da) (w 0x1eb440b89d90da6 0xdcc1938acb01de 0xd8c13686e505ee 0x1f7450c88491062)))) (q (q (q (w 0xe7200cc0191226 0x231445d8019065a 0x212441888ad1116 0x231445d40199432) (w 0x64439826d8bae 0x250200cc9130fba 0x2864424439d810e 0x1b963158bae8da7)) (q (w 0x9b613689130fb9 0x212419c8a6116ed 0x6413688731432 0xa04152868484db) (w 0xa960f086590c4e 0x44620784090221 0xf23d6c2cd11e9 0x27944ac403d9122))) (q (q (w 0x11823dbc7b5041e 0x4dc3a581f90e72 0x3c262875107b6 0x1f82230c4c10d1e) (w 0xcb41dc838f0722 0xed442486b50c86 0x205c0018a190a8e 0x21cc16a87fb04da)) (q (w 0x22ec3ee85d70032 0x28dc1308b76876b 0x1fec33d813b0032 0x641358b73118e) (w 0xb545b988c70b5a 0xed4306801904d6 0x175c5ff885f10e6 0x9b440b88bb0fba))))))))) (q (q (q (q (q (q (q (q (w 0x14d413d44c18da6 0x276c4638649101e 0x4c435a86c50872 0x217c4248547070a) (w 0x222c1da8a190006 0x9b440b801904d6 0xcb44a840198982 0x3bc54f885f0436)) (q (w 0x47c08c8849009a 0x205c456888b1432 0x59433d8b2104da 0x9b440b8a650032) (w 0x1f742eb88730ff6 0x6648984c11176 0x2642136c3ff0139 0x115c35a41c38386))) (q (q (w 0x664628018876b 0x152c2a888290d31 0x1c1c5d944c18d72 0x2a624680a88a6b) (w 0x267a34cc3850edd 0x143c5ba46d389ee 0x1dbe16d88928e0f 0x1c1a3eec0f909ad)) (q (w 0x7840a747078c2e 0x103c204809c8fc3 0x147628e80188ff7 0x620c8c1910031) (w 0x1b2400c451f8a3e 0x63e0c780188d93 0x620c5c18b0031 0x157c00c455d8aba)))) (q (q (q (w 0x156e2ad80188abf 0x6224ac4950031 0x15e400c45978b2e 0x15ee2bd80188af3) (w 0x622cac5950031 0x126400c4497892e 0x16662cc80188933 0x6224ec49d0031)) (q (w 0x166c00c459d8b3a 0x148e29180188b37 0x6228bc5170031 0x144400c45198a32) (w 0x65e0cb80188a23 0x622abc5570031 0x15dc00c45598ab2 0x6160c280188aef))) (q (q (w 0x620c1c1830031 0x66400c417f82fe 0x16a62d480188333 0x622cfc59f0031) (w 0x169400c45a38b46 0x16862d080188b4b 0x158a00cc5a70031 0x160c2bf45638b06)) (q (w 0x127e2c1849e8aff 0x14aa2b0c5830ac1 0x160c292452b8b06 0x160e31389948a4b) (w 0x1a0cac08b0329 0xcd43df40078666 0x64e0c982d88b4f 0x1dba16cc51b11a1))))) (q (q (q (q (w 0x224275476f8c56 0x142e285883489d7 0xf20c0c3350301 0xcfc3db403d867e) (w 0x1efe22188aa8f6f 0x19aa0a2c145073d 0x65c2d4439f881a 0x12ac345466b8a46)) (q (w 0x5da407c099053a 0x125c346481786b6 0x20d620487949063 0x7940f780e10165) (w 0xfbc2938431085a 0x2ce198851d0f0a 0x10242fe83eb0859 0xfae24b851d0aee))) (q (q (w 0x26450b84990865 0x10b2218c51b0af6 0x24ea3c2c4090a2e 0x175c410484983ca) (w 0x175c55d485f8f8e 0x81c3a5487381b2 0x2c343af875d0e2a 0x28545b28925052a)) (q (w 0x1ad42a98b510872 0x2bcc28382ed070a 0x181437c8874840f 0x189c37c47158c06) (w 0x1c2c00f81a48df3 0x1c542d689af1722 0x66c432879b0602 0x213c5418206834b)))) (q (q (q (w 0x1be443a81a50362 0x2e644ee8aad0a5a 0x75c0cd8865127a 0x150a0d2c5070446) (w 0x6c64a38655128a 0x6c449382491519 0x1fba0d8c9470caa 0x217c06880e3034a)) (q (w 0x69606c88730f9a 0x249c13c84430615 0x130a0d8c1d70362 0xbb425185070b92) (w 0xcbc42781b110ea 0x34407187ef0976 0x36443987cd10be 0x21c44a481a50c86))) (q (q (w 0x21cc06880e30fde 0x38c4a487ee8363 0x2a9c0b1420781a2 0x98404c857d0726) (w 0xa1c140813b00de 0x24f45cc85430272 0x1fbc197884f03ae 0x6c410380d101c6)) (q (w 0x36442f81a50c86 0x2342af413990e6 0x6c60bf8002834b 0xa103c541076d) (w 0x23440380d90ab2 0x201a124c8070976 0xb1413f430b811a 0x5fc0c7809904c2)))))) (q (q (q (q (q (w 0x92409d830b04ff 0x34407187ef03ae 0x1fbc0eb827e8493 0x23409d80d101c6) (w 0x6940d8427f900e 0x24c142826304d2 0x75c5cc8542834b 0x69409e80028363)) (q (w 0x75c06c81b1058a 0x4f606880e30fde 0x4f432d86531559 0x92413f8807011a) (w 0x217c43981390976 0x1c34242413981b2 0x1d443708136827b 0x2bcc30985070a9e))) (q (q (w 0x173c5b1811a826f 0x10d20d2caf301f2 0x130c5c884a708be 0x2bcc30988230f1e) (w 0x9262bc85a08363 0x9a634883110be1 0x22ca0c0c18110ed 0x2f543f3427f802e)) (q (w 0xc2e0f98a0a850b 0x11d21c9cbff10b5 0x11d44e643b78332 0x84c500840a8a87) (w 0x12542d445798e22 0x17262bd85a48afb 0x25f210fc1a3043d 0x10e44ce834b03ee)))) (q (q (q (w 0x5dc0f08b8e8b9f 0x1c365798a1a8cab 0x1b6a38acaf3153d 0x2bcc3a346db95e6) (w 0x21657980848e8f 0x1baa373caf30dcd 0x2bcc36f46eb95e6 0x1d36579874c8dbf)) (q (w 0x1b623a5caf30e95 0x2bcc36746d995e6 0x10fe579843e8d9f 0x1d0a3a4caf30e91) (w 0x2bcc57d474395e6 0x21ce57989228ebf 0x2b5243bcaf31681 0x2bcc54e488b95e6))) (q (q (w 0x224e5798af69123 0x23c237bcaf30ded 0x2bcc540489f95e6 0x22b65798bb49157) (w 0x2f32458caf314e1 0x2bcc5eb48b395e6 0xace57982b29177 0x29aa460caf3161d)) (q (w 0x2bcc0b548c595e6 0x2256579889482d7 0x237a463caf3187d 0x2bcc50948d195e6) (w 0x12e579804a91b3 0x124246fcaf3137d 0x2bcc575449195e6 0x23ae57988ea91e3))))) (q (q (q (q (w 0xdda21acaf30869 0x2bcc568437795e6 0x516579814491eb 0x79a489caf3158d) (w 0x2bcc0a641e795e6 0xd7e579835e829b 0x1d5203ecaf300f9 0x2bcc4f3475595e6)) (q (w 0x6fe57981be9247 0x25aa35ecaf30d79 0x2bcc230493b95e6 0x130657984c088c3) (w 0x7ac40988171001 0x1954401494383ca 0xf9232ac943108a 0xaec43947318e62))) (q (q (w 0xe8c1d2852f028e 0x1ccc3a341478d8a 0x20d24a2c3e51287 0x4241ac40f0962) (w 0xab41f5401188a2 0x12c420784090f2a 0x12cc2ab88cc87d7 0x281c4dc827f0f2b)) (q (w 0xfbc05985270892 0x28fc490427f810e 0x6640c2880e9243 0x1194012480f8d92) (w 0x203c3c285a90866 0x125c15685170812 0x11960c88538804b 0x285c29e81830491)))) (q (q (q (w 0x10cc1f68217002e 0x10243c284e30c02 0x148c24b85fd081e 0x11d44464217855a) (w 0x4bc3d1824980c2 0x1e160848335032e 0x102426e821b0861 0x85c291810909c6)) (q (w 0x6429d88f2842f 0x2d7a218c0110b52 0x2236306886f1106 0x1d0a4a8c1b30bf1) (w 0x257e22f89578c5e 0x6ea4b5c35d10dd 0x18ac418496d85d6 0xa8e15180989063))) (q (q (w 0x25ce32d865310a5 0x167624e859d1109 0x10ca442c49d0031 0xa3c4394979892e) (w 0x28c3618af90c5e 0x1ebc44183a50746 0x21bc35b86b908be 0x66404c428f86ea)) (q (w 0xb14344497d830a 0x18ac05783c2930b 0x25ac5be893f0672 0x77421c86b703e6) (w 0x102429e493f85a2 0x3643fb453d881e 0x7c05f86d492d7 0x269434a85d5172e))))))) (q (q (q (q (q (q (w 0x7e17685af0c6e 0x15440c880d90005 0x2b7c2a3801f0e4e 0x1fdc4ce8b650d6a) (w 0x2ffc21c81fb03ee 0x204c309807d10de 0x22f43d78883127e 0x4f249fc9730a5a)) (q (w 0xd74147413d865a 0xa3e3fb813d10de 0xa3a4c3c8e310dd 0x24fc42d89730a5a) (w 0xb44506428f8cb2 0x171c3088bcb1136 0x182c1f6889a927f 0x22f40f585f90dfe))) (q (q (w 0xb544c343ed927e 0xa0e28082828dff 0x1bfc342868d08ce 0x1fda280c445051e) (w 0x1114147828300e6 0x1dec1ef889480e7 0x1e2405c85d50bb2 0x7a40f581d7117a)) (q (w 0x125444d82870366 0x1cc344849308ce 0x1ebc28086030dfe 0xa8a039c453051e) (w 0xcec00141eb82ae 0x1d2151c3c30507 0x1ca401380ab0276 0xb540ee8339050e)))) (q (q (q (w 0xa0405581ea80eb 0x2f2c00f40ab850e 0x4c439381f7117a 0x2ffc4ce8b650872) (w 0x154440987af1106 0x1f645a886b50ef6 0x6440c4885b0512 0x1d43fb813d0cf6)) (q (w 0xa8a00fc28f00e6 0x204c16a801f0dde 0x261c147807300ea 0xfb403a8bca803f) (w 0x7c32186030262 0x8dc053841880e7 0x21400281c507be 0x19a436140058e7e))) (q (q (w 0x12c002877900eb 0x191418b81490176 0xab444d8131117a 0x103440981f713b6) (w 0xc5432182d50c72 0x7c03e886f00e6 0x1617688830f5e 0x97c38e877100e9)) (q (w 0x276c0fb800506ae 0x18e4322840d1026 0x9ac09882d5117a 0x1f443783150c86) (w 0xe141768883003e 0x12e5ff8812800b 0x204a039c00503ba 0x2ac3948339120a))))) (q (q (q (q (w 0x14176801f0c86 0x12a039c2d500e6 0x1ca002c0050f5a 0x21ba002c00506da) (w 0x216c441800500fa 0x12e16889e2800b 0x93404981a914fd 0x18ac23d82810d0a)) (q (w 0x190c0ee832f05a2 0xe92039c005003e 0xc0b2807586ea 0x1ae406c854706ba) (w 0x1fdc039881306ba 0x27c4029837880e7 0x226c06c87d90006 0xd7435c85470fee))) (q (q (w 0x82c0d040ab80e6 0xcbc0ee825b00de 0x77c039896b0fee 0x77400282d1050e) (w 0x7c32180ab1026 0x1034168824c803f 0x1ce0ee832f0426 0x21ba055c4690ac9)) (q (w 0x4f43fb401f803e 0x1a002c005003e 0x315a00fc4750332 0xb6c31e40bb89ee) (w 0x11d41dd413b8c56 0x6142bd8018827b 0x22f44b4882c8293 0x666002882d06c6)))) (q (q (q (w 0x265a0d4cbb91179 0xcc35b8643124e 0x1441683630332 0x1e2406887f683bf) (w 0x20b20f5c1ef03b6 0x8de4378005182a 0xa7c231802f07f1 0x79431385e5147e)) (q (w 0xa3e0ef8199046e 0x20b41478b2f1025 0x1f62147c86f000a 0xa7c24b88f9019a) (w 0x19540a08a3f0f12 0x249c0ef83011026 0x8dc0cc828f0c4a 0x14416835b06ea))) (q (q (w 0x144168aa110de 0x28d20a0c86f06ea 0x23a42ee86850552 0x7943138c1305b6) (w 0x504002882d06c6 0x2cf41c940058332 0x5040ef80051026 0x1692002c19903d6)) (q (w 0xd8c42b41418a8e 0xcb44a3825a8333 0x63e0c7809883bf 0x1ab20f5c60b112d) (w 0xc2211bc61d0202 0x84c2fd428f85d6 0x65423f429f881a 0x1ca20cac6330212)))))) (q (q (q (q (q (w 0x79451f42a38d92 0xde6364859c8613 0x1abc23a8a530ec9 0xfb631489648727) (w 0x2e8a20cc1c51569 0x7dc368445386d6 0x1d64484831501e2 0x1c3439d8532862b)) (q (w 0x119e07c80f50db6 0x24c223fc2fb123d 0x35455444938d92 0x14ce36c87608a03) (w 0xeea00fc6c9003d 0xccc16d801f0d92 0x159615d8756803f 0x13f22ceca610a01))) (q (q (w 0x65c1e045d98ada 0x9c415f46398d92 0x2942c64655846a 0x1ab631786688cf7) (w 0x2312377c0870bb9 0x1bfe2c7858d014a 0x233233dc67b0b1d 0x192420a470d8a42)) (q (w 0x1c763a886b50cf6 0x1d1a163c2c70f69 0x2343f5473f8e76 0x1d5e19f8982811b) (w 0x45c04887a917c1 0x1b2400c47a9810e 0x24942b886f68f5b 0x117c1c282ed133a)))) (q (q (q (w 0x225e3f686b90d6e 0x1b2439483630fc9 0x1f9c1a5833b032e 0x1faa466c8971432) (w 0x225e44b88cd06ba 0x472466c2b71125 0x14c15782b71126 0xe2c18d48f9915e)) (q (w 0x46c59888c1044e 0x1c4c3e1422791f2 0x5842c0431b912e 0x225e22184950b4a) (w 0x230628e84970b51 0x836209820d0ff5 0x16820f3c28f03cd 0x12d41e9428f8a8e))) (q (q (w 0x117422c841691f3 0xf6337803c9213 0x11d419b87b70771 0x904194466f80be) (w 0xee2120c69d0cde 0xb6c12587b7063a 0x1da2120c3370482 0xca606787810176)) (q (w 0x19be19b82db0dc9 0x1e44227808f040d 0x14943d580c917a2 0x2e24194408f807e) (w 0x9c04780c9807e 0xc7c313867d1486 0x17c12582550416 0xb6c3ab84750722))))) (q (q (q (q (w 0xf40948241066e 0x2f42047c6c90cde 0x2ec36441298ad2 0x17c23a83b88653) (w 0x21743db824b0cdf 0x2d6c3fc467d866e 0x19f410581090d3b 0x17c1c9869c8f23)) (q (w 0x90419b8791025e 0x19f410787b50416 0xca401e4241811e 0x1fc2194c3370482) (w 0x19419487690196 0x82c19b812f174e 0x23c33e820f0f6a 0x1da406b8c2e8653))) (q (q (w 0x15a42a385a10932 0x16dc4d1825d12ba 0x126608080ef09da 0x7cc24c86e51135) (w 0x26401e82410416 0x20412a86030f6a 0xca40908337020a 0x23e047867d041e)) (q (w 0x10c1e7878d0ed1 0x37c0474499899a 0x904105803d0932 0xca408280990202) (w 0x16da047c67d041e 0x180c047840109ee 0x414090808104aa 0xcdc120832901de)))) (q (q (q (w 0x23e01e867d03e6 0x13dc200860b0b6d 0x1c16387b68483 0x189c425408f811e) (w 0x1e4238889684ab 0x17c23a832080f3 0x17e04783370476 0x226a11dc959117d)) (q (w 0x72441742c791ba 0xb404741c99186 0xf419b80ba8653 0x127453e85a88933) (w 0x74431c86c908ea 0x65c0478247066e 0x1b2444284748b6f 0x160433ec1970c72))) (q (q (w 0x2e1c06d85b70896 0xcdc24c81970a3e 0xfc5c4808f048e 0x72224cc0cf007a) (w 0xdfc42381d103aa 0xb1c04784990f02 0x33c01e803f1712 0x2ec00f41c98652)) (q (w 0xf419b8a011172 0x127403c819286ff 0x18e436484750ace 0x274445c80bb032e) (w 0xcdc3c481a703a2 0x23c11e8247007a 0xb1c0e4837f005a 0x8ea03cc08f047a)))))))) (q (q (q (q (q (q (q (w 0x18ac03c4193866e 0x1e94040897a80f3 0xcdc29089b7170e 0x10c067894f0f6a) (w 0x9020d3c03d07fa 0x94c3b4878103e6 0x2e1c077808112f6 0x253c3da83370326)) (q (w 0x69c067803d07fa 0xf419b80c88393 0x3260d381c90a3e 0x2040d3c3911099) (w 0x23c19b81a312f6 0x23c01680c88393 0x32c3fb40c98392 0x72406483290f12))) (q (q (w 0x8e41dc407980f2 0xcdc10787b5011e 0x7c5088ba28193 0x72406687aa8393) (w 0x23c016820b14da 0x7a0e4c31f063a 0x1e406481c90e8a 0x1dbc292801e8193)) (q (w 0x72606480790976 0x14ec23a849d0b51 0x19f431c86c90b02 0xcdc0d38081032e) (w 0x22720e8c1c90192 0x6cc12e88c3157a 0x69c04082530c06 0x64c07780c9066e)))) (q (q (q (w 0x1e40e884ff0392 0x94c315808f03aa 0x32419b81a70102 0xb412e87808473) (w 0x3bc08081d10472 0x1e404781c90326 0x1464225857e80f3 0x258c35384e5005a)) (q (w 0x2744500803f0326 0x1e42d381090d5e 0xf419b80c9034e 0x49c337403d811e) (w 0xf4122833700be 0x28fc133403d811e 0x2a140e5829b05a2 0xcdc17e820b03aa))) (q (q (w 0x1e602c8bc480bf 0x23e10581d304a1 0x3072064c2c11889 0x49e01e887116fe) (w 0x64e11180d91149 0xd6c0c989ab1895 0x1abc084896306b2 0x31042234193866e)) (q (w 0x1abc0848963007a 0xf441c8193066e 0xf40c984810326 0xf406587ea8327) (w 0x4244b1803d186a 0x209409383370d5e 0x35e06e80d70393 0x35c3be88fd14d9))))) (q (q (q (q (w 0x1abc0c9833712c6 0x72206bc1270212 0x35e06b80cd0196 0x35a093c1771089) (w 0xdbc3d04193959e 0x72619b82c900be 0x746032852312f1 0x33c42282bd02ed)) (q (w 0x95402f87a103a2 0x10c2e381930446 0x17e06b84cd0c3a 0x40408282550391) (w 0x49a02fc5c700be 0x60c5d38b8f0a3e 0x9544bb81c9020a 0x242e38193066e))) (q (q (w 0x25a2004c05f00b2 0xb3c40e805986ca 0x40638d874c80bf 0x199c33183d9040a) (w 0x15c456085ed0836 0x181c20084f70fae 0x48441f86710b5a 0xc3c111804500ca)) (q (w 0x212c41d80d7066e 0x33c3d0819b0012 0x60c02f412181be 0x244258337025e) (w 0x1e8406d81930a3e 0x17e09080df019e 0xb3c40e80db00b1 0x33c3d0805f020a)))) (q (q (q (w 0x212c090833701be 0x2408a819f0012 0x16620581ac8013 0x74202fc2d10dc9) (w 0x20451841058c56 0x206199839108ea 0x138426e85410afd 0x49e288891c8243)) (q (w 0x126c275412f821a 0xf020c1c4750766 0x12ba0c9c6c912fa 0x17da0d6c0bf01f2) (w 0x72625184e90ada 0x20740e8c96f0fc9 0x8ee04d84748473 0x134c488815f0afd))) (q (q (w 0x1e14413415f8812 0x13b428187c7105e 0x19ec3cc88c4847b 0x9062b58b2917f6) (w 0x1f92122ca3b1039 0x91e40e885f01b2 0x147405980430355 0x16fc1f64251892e)) (q (w 0x8361cc820c84cf 0x167a14dc1db0b99 0xab43fd42bd892e 0x1f92160c2190826) (w 0x20b4163c81d01ce 0x28ac4104247848e 0x14444804247848e 0xb3e52688fc8593)))))) (q (q (q (q (q (w 0x107a18ec2fd1131 0x230218fc45d08b2 0xca636481910aba 0x57e258851302bd) (w 0x20219bc6c91061 0x2122040c2130732 0xcb40408bdd0c0a 0xb1a1adc60308ea)) (q (w 0xd9641682c79432 0x20721b7cb3d048d 0x42461942cf859e 0xa721bfc36501de) (w 0x55404c4185830a 0xdbe1b782ce82ab 0x1f921ecc29d0785 0x13fc11e43ed831a))) (q (q (w 0xd9412384e70a0e 0xef40c283ba847b 0xff612381858d92 0xe444be86c907b1) (w 0x91c1ecc3fd071e 0x111e50b863287fb 0x1b845cd875111d5 0x66c419852d1562)) (q (w 0x11c43b5829b0ac2 0x87c001860d1402 0x12ec411878f1002 0x20741b2854f071e) (w 0xdbc01482471432 0x1ab459f4029847a 0x1b6c04286d70ef2 0x20cc3098b9b03ea)))) (q (q (q (w 0x2ac42b48bd10536 0x91436186c515de 0x102440080030a8e 0x12ec411878f0102) (w 0xdb40d9823d06ca 0x91612384750136 0xa457088b5016d 0x11d41c7836f043e)) (q (w 0x1f1c35783b10766 0x91c50c881d05ee 0x24e42174029847a 0x18ac51985ad0056) (w 0x7941ad818300c6 0x286440e80291092 0x12ec22382450936 0xe441c7836f06ca))) (q (q (w 0x91c1d983fd08ea 0x218c1fe836d1832 0x91c23a83ed048e 0xae17b82ce8053) (w 0xbfc53b802d0ed5 0x18e014836f0d5e 0x20bc1fe825d06c9 0xff2031c0ef00c6)) (q (w 0xdbc0d98365060e 0x18c19081a30472 0x20ba014c02906de 0x209c1b986af0176) (w 0xb40f840638052 0x48205bc36f03a2 0xf4109852b007e 0x68c4bf882f016e))))) (q (q (q (q (w 0xc94193836d0722 0xa41b783650976 0xae015824700c6 0x20740f1810d1865) (w 0x6cc1b282231322 0x18e01580ef06de 0x20041bf89d90f8d 0x3bc014882700c6)) (q (w 0x185c59540298056 0x91c01483d88057 0x91c19682ce8053 0x154c58d40298052) (w 0x1b0c1c6857480c7 0x9409540b78d82 0x208c3c784c508c2 0x20bc30985c70976))) (q (q (w 0x48608a885f0d92 0x4ac24b85170b51 0x151c3f281910362 0x45442f86c90242) (w 0x20bc3098b9b0b8e 0xbbc43b88908243 0x184c5cd8137156e 0x3e40d288da826f)) (q (w 0x1d0c09b8121030e 0x18c3a3873b0e96 0x1e3c4118029103e 0x22b410084388243) (w 0x129c02a88eb02de 0x260450f854f07c6 0xa440f874b0f1e 0x18c41187430242)))) (q (q (q (w 0x1f940c883c280ab 0x209c1c1881d0672 0x24f402a86c9066e 0x208c09088010e86) (w 0x45442f85d70c86 0x2d9440f405580c6 0x152090c62f0052 0x130a02ac121001e)) (q (w 0x1a4c17782f1175a 0x1b240cb83c28243 0x24f40958981026f 0x67c41087c7067e) (w 0x208c03187430b8e 0x60e25d8055001e 0x287c0f984a701f9 0x60c19b876f0696))) (q (q (w 0x1bcc3e38643127a 0x20843c787470242 0x18c3a185c7033e 0xa440f800f1046) (w 0x173a07ec4bb00aa 0x153c50f8799094e 0x184c5cd88230f1e 0x2b0a090c029103e)) (q (w 0x151c5bd895d0806 0x148c00c85a90ad2 0x1d1c39d8411092e 0x2f6c25384348307) (w 0x65c0c188270256 0x184c5cd81210d92 0x67c41080fd1002 0x3c03187430b8e))))))) (q (q (q (q (q (q (w 0xa440f88230f1e 0x3f602a87c70976 0x176a090c2f10875 0x60e261812b87ae) (w 0x1bac1ff84871535 0x103c3b084db0032 0x128c41780b70a32 0x21c01981830942)) (q (w 0x15a43c78617122a 0x1b241c6838b0d82 0x1b0c1bd8821032e 0x6205bc029103e) (w 0x2dc41384970a46 0xdec41086c9032e 0x207c36086c30ad2 0x1543e386430052))) (q (q (w 0x20cc3178631087a 0x245205bc0fd0c8a 0x2dc40041838c1a 0x2dc0958980816f) (w 0x20040c180870066 0x18c43218029103e 0x3f432288330c5e 0x374066876a816f)) (q (w 0x260a095c627124e 0xcfc3f2818915ca 0x20741728a291042 0xa440f80b70256) (w 0x18bc02a87c70c86 0x15607e86451066 0xa05bc5690b41 0x151c25d885f0322)))) (q (q (q (w 0x200435a87e50a9e 0x29343f280d900aa 0x296207ec0550d6e 0xce4526412b853a) (w 0x61e0c887e48307 0xb6c35b81830785 0x3f402a81870d92 0x60e1ae817681fb)) (q (w 0x2a0c25d80fd1042 0x208c03e405580aa 0x1ad207ec029103e 0x2a5c21a418788ba) (w 0x6c634784a7034b 0x20020e8c50300a9 0x276c449420197fe 0x1d3211cc11d16a2))) (q (q (w 0x8f63a886b50c92 0x161c43986630d81 0x91e2eb819e848b 0x761f2801d023d) (w 0x3d40a5856f02a5 0x52e28e879481eb 0x1d1a0a9c4ff00a9 0x1ae44b685cb0ece)) (q (w 0x1adc32286490606 0x57e207815e84bb 0x1a120a6c68f0299 0x119a14dc93d0c56) (w 0xa5c0db8319013e 0x1ce418a86d10eb2 0x49456189030806 0x44214bc61303fe))))) (q (q (q (q (w 0x14443ff41118962 0x1bdc4ce42cf8962 0x5a41c680f48607 0x4ec10082ac81eb) (w 0x6414e85770c7a 0x1b2424b81490b52 0x7444138029103e 0x65c276882f09ce)) (q (w 0x54c02a85070f8e 0x3f441082c7105a 0x156357831c8053 0x3f641b834b108d) (w 0x4ee45c834b10b5 0x1620a4c1d504cd 0x104c10c83730b86 0x54e0bf818e80b3))) (q (q (w 0x12fa0b4c2930409 0x2f426a417f8a92 0x7462888910831f 0x135c25480f710e5) (w 0x47207bc401133e 0x13e027841d014a 0x8061e3894307d1 0x1052102cb6d11e9)) (q (w 0xa210cc67b17f6 0x175c3e4426785aa 0x12fa183c845058f 0x14141ed8b9b0362) (w 0x157c55741b18c2a 0x15e410980b0862b 0xc6624280288163 0x1c72190c9930051)))) (q (q (q (w 0x153c11e856b17f6 0xd6e2b986c4864f 0x51e35c8375028d 0x1adc322864906e2) (w 0x212c41d87931006 0x14343f3855d039a 0x143c41f84fb108e 0x6d21b2c507108a)) (q (w 0x18ac3a486870a5e 0x192435c849705a2 0xa435b86430c8a 0x212c41d836512d2) (w 0x20fc3f3855d039a 0x211c28388450a1e 0x6d61ae850d09f6 0x20fc28683290fcd))) (q (q (w 0x20e428388450a1e 0xe141a74365836a 0x14cc586434f85da 0x184441f436f801e) (w 0x20ec03e437f9096 0xc1a1ecc8390707 0x2da183c5230a3a 0x2943bf40b782ca)) (q (w 0xfa61b488c6814b 0x11ca02ec05d0e45 0x25ec11043ed89d2 0xff60f080288443) (w 0xa2217c41307a9 0x175c3ef443591fe 0x3400a83d08877 0x8bc08d43d1802e)))))) (w 0x7660ec8028845f 0x13fc51d04fd 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,990908476992716841),(2,140751716917332),(3,1153027619761234080),(4,6752319071829623316532),(6,128657491853445),(7,6107627605),(8,9445791439210440949862),(9,7896035226495378194534),(10,128657491853459),(11,128657491853475),(12,9445732883617782431840),(14,802211744924353257518410235929),(15,106115154387040),(17,70125077104573321095487640),(18,633894216818887559941291032672),(20,1409068),(21,328785315336847385),(25,15638241382),(27,212945636025510547506212257796),(29,57181517660167),(30,106115154387097),(31,13423403111),(32,131407344418919),(33,14362927207),(36,396356901530705925),(37,9445795929614049452201),(39,31435318265738588806365201),(42,9224403479381037998243),(43,70126147015730145602445445),(44,1071974371340607590),(46,8449464570855527096422),(47,7416419875081774465177),(49,59929289990221),(51,756688309946753156),(52,900803498022609028),(53,60147896844955885601366041),(57,824258249222332518),(58,4362567712),(59,106115087179830),(60,70124486732196270763614341),(62,4429717559),(63,4362567728),(64,7416460417374965014630),(66,1823983139865886726),(67,15369789542),(70,105559626350633),(71,70124486763725866201800840),(72,9076870068534930620518),(74,3726467505962992566307),(75,4362526768),(76,11678236816),(78,9076843043636752203878),(79,468396903785332753),(80,1062977069368344670),(82,3837319124235667644433),(84,29319144566479895058849804),(85,995415378645000348),(87,13423091849),(88,609135717711106425202534449254),(89,8449568162992670687328),(90,108312969625746),(91,8117540284307367256097),(93,6789226034488282898505),(97,1031423831544315944),(99,57177759096868),(100,55617339998828973620756616),(107,100616656592982),(118,9076870068534930358374),(122,53330005188633),(123,1182079707477508471090761952156408778940612614),(125,2251609940729498768813571132694564),(126,963870387895803956),(127,10256777044239291965458),(128,1328620170230988866),(129,9076770979995400216723),(130,905332388095271008),(133,74355948497810652570837139),(136,65289927318518904304894054),(137,963858841145106578),(139,1071984267951915110),(144,53881774465043),(145,9113754549483296104617),(146,495452590638030889),(147,9076766475296261193824),(148,968382783817932895),(149,1153027618217639999),(150,3837377684775725506565),(151,74356870965626973914816608),(152,125906229502054),(155,869295894964674656),(156,864790644794236972),(157,963886880704438356),(158,9445602261634725052560),(159,7248191533),(160,9445732879216514170973),(161,116558433886297),(162,19042832368891128478564358),(163,262466260354336280926809825286),(164,1031441426146468003),(165,1031444725486919776),(166,2150192940043835476612703305383940),(167,1062975417483559014),(168,217903744187074328510515716121),(169,95668317429856),(170,95668317380752),(173,2068969203979851894350259825983492),(174,9076626847213796245663),(175,8043748807168727236705),(180,10846969271807239315490),(181,15089873537195483340806),(187,116553937330236),(188,71335183677961896250147016),(189,33551602663442038795665414),(191,3579078226249960276036),(192,140750441865369),(193,14227775553),(194,106115624271968),(195,6174646341),(197,88521223381088),(199,3247018815225137094675),(200,106113677893728),(201,7121298997547969658976),(202,609131486507631262148446068872),(203,106113677860960),(204,954851092133683241),(207,125358553178136),(208,4056937535863762914958918949142660),(210,141574248130451229660619896995975551565828),(211,7121271975399778410649),(212,1026937268910694445),(213,8449581680390435315910),(214,119989208389033215431745559),(215,7416487432919978786868),(216,250091696365773243590698541062),(218,810696865556627481),(221,119989614136321549866778630),(223,255037713424236767558551019545),(225,6778429481),(228,74357498213419492865400917),(229,70126146975197199670255779),(230,1031445275377049801),(231,459403450238091324),(232,9076798001594171441248),(236,125905155678252),(239,8449478081104519077972),(241,815242252061605928),(243,3136243763094936199174),(245,495452590436966473),(250,499956736397221924),(256,32040223973972566092587012),(258,9683608118112401738413188489539935859277461487641),(259,1108009768114151602),(260,77681601432501592968831017),(262,968384432145981542),(264,96218610196582),(265,100616656707686),(267,574473397164594652662899458144),(268,17614238570642225454478464715552178182),(269,100617059360870),(270,819752450236145826),(271,783718705347731559),(272,4705974644994263388395753490677863),(274,125357748953229),(275,1070555561053170340177001354384164329514778630),(279,3874212594788820262934),(283,8449433037409784758374),(284,15952520959937061093136984550286622726),(285,106115691372561),(286,1837524179479117890),(287,55531847458889),(288,240188176272918694717334683654),(289,15905234989),(290,140212453947362484370571764878481408786438),(291,125358553342017),(292,532374972536421128723236069513),(296,8449572673190710648928),(298,1049437680566042676),(301,99516675235924),(302,3726539573453641891846),(307,12953460780),(308,3837386676579804274711),(310,9076843043634604195911),(311,4021660451537135378458),(312,3837197511650619736072),(316,1062975419295498403),(317,3763383514307974471706),(318,477900472245549873845936783423),(319,70126147105811483931230304),(321,66498742367588302514815017),(322,117110069280820),(326,100067035111527),(327,8191327260606500438109),(328,4026941487),(331,17115859182048210539405743432115732484),(333,77380034168475377247715372),(334,12953460894),(335,1108014713231712358),(337,869295894763405408),(338,9445764386822726983849),(339,56631627194409),(341,1031419433027993733),(342,15638012006),(344,116561655931021),(345,2089338275129389171431023705268230),(350,9445732885817342894176),(352,968384433085505638),(354,11879686302),(355,810731501515186228),(356,990910129817288800),(359,968391031295574071),(361,106114751766686),(363,450613),(364,9076766468696171503718),(366,119988322805685195720671236),(369,99516675227801),(372,32988905971717),(373,4026966035),(377,1153051262550008016),(383,9076766462650938220691),(385,269898132199356599952585711666),(386,3557179437),(387,8006792250477536354356),(388,1058473471150301353),(389,9076667383459068944423),(394,70730314890220071692271668),(396,9445602261634724921388),(397,10469695543),(398,9224480048271284691107),(399,4021858630813608386568),(400,1044961020786016300),(403,8275473211497515315243293690019846),(404,959377234501804128),(408,128108474212454),(411,8707768532430694457440),(421,6510272567),(422,486447590608248900),(423,4026982442),(425,15302295652),(429,5838979103),(431,224304801685549),(434,98962019614745),(435,905323042515001497),(439,2150173131189855088111907347382302),(440,35738154819625),(441,16577388646),(443,240180317295711867015256023046),(444,65591937322412338755010656),(447,1026930678283706420),(448,1049464070926041191),(449,98960409026612),(457,64986884076261718724255888),(458,61030076661810),(460,128106594902118),(462,1062975420436652134),(463,55617340003330369727954969),(474,7248420941),(475,869299743725199456),(482,3984965150914137309189),(485,48384350642198),(487,108312768168068),(488,128657491853511),(489,116009349562500),(490,124805442584708),(492,105565196312628),(494,414379549934559237),(496,2069043491264017299875094327566366),(498,11953868503918762827780),(499,11953940561512800755716),(500,29016618026728600356716550),(501,968391031362732128),(502,58337459990911849700450389),(504,905329640255856742),(508,954875284611965060),(509,963875885588160576),(510,125905424130092),(513,179226167279687),(514,179227241021511),(515,179227241136199),(516,118210990497894),(517,14362935495),(518,15637749862),(519,16577650790),(521,15235047526),(522,144295842330126384568544899230639667150854),(524,3837377653436489867269),(530,12886376512),(531,74357129229057803381031049),(535,124804368728166),(536,348487695984125403165219733517171524632662),(538,1044961022799421484),(539,753709),(540,450598),(541,1026904284635766849),(543,1824016129241743426),(544,990910679573217413),(548,1031441426146500710),(549,120407396073604),(550,129203489095812),(552,16040943718),(553,53332018634797),(562,9445602261084834865248),(566,1017922379719188582),(569,58337459990911849700458583),(570,106115691372688),(571,29017208250474767954673670),(572,3579082729849251635217),(573,7416415375880193605790),(574,729663412841750553),(575,9224480046622352777363),(577,8191327264458147430550),(580,262472608284872478747336753158),(581,1031448570488430677),(583,100617462063273),(584,29017208385589903601303558),(585,8781713156154108223584),(586,14027432032),(587,14027399264),(590,14026940512),(591,941364485729419361),(597,16040452198),(608,29318886388639451564056582),(615,463918594536169513),(616,418884799030812742),(625,1031442525658071142),(632,70125002907716676024197145),(634,70125667499472766603804774),(638,436900846807425041),(640,117110136389788),(645,3837359656632313913361),(648,119311441764448),(651,119311441666144),(652,119311441272928),(654,119311307448416),(655,119311307055200),(657,119310501748832),(659,1031441426146426982),(661,977397680794959969),(666,53332219781145),(668,1153027619761332384),(670,8154447287659701805158),(673,74356059173768744743911568),(682,8707894634869326946406),(683,121510733455456),(684,121510732996704),(685,121510330736736),(686,121510330343520),(687,121509793472608),(688,995415378645057633),(689,121510263226465),(690,31435871632023757810442248),(698,12913153249393756520478),(699,122610245099616),(701,122609976205408),(702,9445723876418326364256),(704,122610177982622),(705,125907236135081),(712,959366786456141876),(714,122610379268192),(715,141302211256416),(716,122609573568608),(717,141302076940384),(718,959367887847792796),(720,8191345279406278180960),(721,9445732885817342558304),(722,9445732885816805687392),(724,9445723876418527690848),(728,109962437927015),(732,15053020601789300105250),(733,1071984266945257574),(734,3800421132487614677033),(736,1108014714238320742),(738,1062975419631042662),(740,77379369991116979216572512),(747,5704785945),(748,436897548205432849),(751,7121267469050499432550),(755,94019519832167),(762,70126036438865539956809830),(764,129757741351014),(765,1108014716520022118),(766,129207046316134),(767,6510305342),(768,69218936178212807294337126),(772,8560320675683184746629),(775,3800358068347996520473),(780,1062977070777794662),(781,8781695138458540515430),(783,125905692598374),(784,7933045818130055766118),(785,8191322758109136601190),(790,7933005282983690838118),(793,64987179224166896868991112),(794,70125113998057619821199513),(796,7121298997547969486944),(807,1153049059767722046),(810,6166110030383342991776328167063560),(814,6641512467009475428400),(815,1044943977483362406),(818,8560320682280388829357),(820,1648378493627318318),(821,77379369959587935748825184),(824,828762947690086502),(827,55529364168745),(828,463904850170945558),(829,436900847076179985),(831,1825629815405912092242252031639556),(844,1108013066849402935),(848,1130529413504868521),(853,609136625364764877852272533606),(862,46733673816109),(867,8560081976655387877385),(868,17248559200),(869,17248551009),(870,207996898847158477818741964804),(871,1751958535203815490),(872,14499438098204019703812),(873,463922444504809545),(874,222849155601905810708910620676),(875,14647012050793696116740),(876,1806001730732261442),(877,1783450743219552262),(878,2150187987981889525463080228667396),(879,1841997538375368710),(880,6778691661),(883,1765436344710070278),(884,4989950662668399058440735429419090),(886,14499618279578013556770),(887,1062977070777532518),(892,1031423832081375395),(893,3219739),(894,1783474932475453458),(895,1967626492090138448963675242037254),(896,3350811),(897,1004350551364132889),(898,396343707391172625),(899,360328107062009881),(900,3350817),(901,6577365011),(902,8449599694789079015577),(903,382846103252623385),(904,1031433178601300070),(905,5838921753),(906,2435217938250832412676),(907,468429893160771625),(912,3350827),(915,33551602663466231138893870),(916,1153027619828375712),(917,14905257468874591666192),(918,262472003526792244405626601478),(920,14499519186090680950788),(921,3252549),(922,8707894635969509474406),(925,3252551),(926,7382769751),(927,1472735358306844738),(928,7010587004609315913830),(930,6510256181),(931,1783483732595408962),(932,32040076413534074370097218),(933,1769972933713297474),(936,7181475932),(937,6308765751),(938,18445188629502782784226219265928404998),(939,869299193029853337),(941,1108014716520284262),(943,2150158271979931964884099941842948),(945,108314177724548),(946,64986884076261718724296848),(948,900808995714924616),(950,7859182270745812500520),(951,905329639316308121),(953,8449590665596907053196),(954,756693807639068712),(955,1026909785281298532),(957,7248552027),(958,89070912028804),(964,954852191243370580),(972,53332488683551),(974,12214337590),(975,4989948188904125261088249311592598),(976,810737003167514676),(977,65289927228437015951573145),(978,70125667436400930001584260),(979,9224480020230516654212),(980,4827797863493787298636242756108390),(982,8191327260608715554912),(984,68916889258322026468835528),(985,574473094970082794893888233608),(986,106114550341785),(988,8117540287063797440674),(990,7416419875631530279070),(991,8634121187518869840077),(992,8117540287063797285021),(1000,729666712316706840),(1002,50033685340228),(1003,55617339674526364304334921),(1006,3468384250458058186777),(1008,1062975417752035430),(1015,864780198695960640),(1017,3911146645022183063623),(1018,396351403905458184),(1021,8560307181928007909478),(1029,896273507364388902),(1031,8560226105037402456160),(1032,1031440325292630162),(1035,116553937330221),(1037,9224389968582357172326),(1042,12080873537),(1044,53330676514847),(1045,83019033739289),(1050,999917329072070758),(1054,108312365498509),(1056,74357498024312844173205606),(1057,1053962173263970376),(1065,1053962173800874068),(1067,954851092133806121),(1068,680091924392255496),(1075,1026913084486623269),(1077,4021719004379605180441),(1078,1153027619828457632),(1081,262470491963644309505084358662),(1083,1765445692236627974),(1085,3579082729848245305361),(1086,633895425966095133299619405969),(1087,58830650753074),(1088,7416383839136856023180),(1092,117661167190105),(1093,1783461190794608646),(1094,954868681165930537),(1097,29016581061176261829853190),(1098,30529029805961730265759748),(1103,163424709428498568361369796612),(1105,100067638255670),(1107,6778748973),(1108,60480052568134),(1109,1783483733065089084),(1111,328789163828871193),(1112,262473817026188621641226010630),(1113,1783480984286019644),(1115,125357748199465),(1117,250093206822012929285193596934),(1120,9445723874768790487136),(1124,7933059333877948137574),(1125,1071965574308085862),(1126,1947269793086627482792637315137542),(1127,499958389288804420),(1128,14811038588914364519153670),(1129,125909316288644),(1130,9445764404414980137129),(1131,125901397082149),(1132,237713201929364845971105841158),(1135,262470491963644319952659415046),(1136,54168251868404479359304285120224337928),(1137,884801),(1138,9445602257235738886297),(1139,15089733908562725355524),(1140,1941564),(1141,262470491963644302907209203716),(1142,4026982453),(1143,12885336100),(1144,3542180232302615298093),(1145,1053962173935091798),(1147,33249297426088779860983830),(1148,117112149655684),(1149,8707917141872414662796),(1150,491573),(1151,1044961022799421613),(1152,990910679707459780),(1153,30239120105491),(1154,463904850171019305),(1155,423386749323616326),(1156,4021858630813608386630),(1157,12886376509),(1158,32988905971753),(1159,6577340471),(1161,257522661700968351075976839212),(1163,9076798002144061595798),(1164,1826926),(1165,262474119479081024725367406622),(1168,8560320698775345209508),(1169,1837521978710786093),(1170,770103),(1171,1062977070777671843),(1172,9445804950007913652393),(1173,9076816006643677257830),(1174,833265447134036008),(1175,1049449226176331828),(1177,57430765657765662059315344),(1178,98966314844212),(1179,869294245227552870),(1181,1159728594007875671700569129997916985918373894),(1182,97318120980524),(1184,1062975421309165769),(1186,262470492258837264976979705860),(1187,125906430894243),(1188,101167217844387),(1189,959366237305110552),(1190,31435502800738821360656454),(1192,129757740843045),(1193,1031448573777617060),(1194,7010591510957722460310),(1195,33551713334923474141462572),(1197,3691421732),(1198,6174728277),(1199,33551713334925124348428332),(1200,56631627382820),(1202,8560320698775009566884),(1203,8560158544446727987336),(1204,6778486829),(1208,12953501750),(1210,828761848581161113),(1213,8560118009301034098824),(1214,106114550341728),(1215,6510272574),(1216,53332220223556),(1218,9445804952206936744094),(1221,1031441426146500777),(1223,5638727773255976118991888419274760),(1224,434212),(1227,116560380575828),(1228,8707908163813708046537),(1229,70124745022643749386526856),(1230,450582),(1232,3837319124235667931153),(1234,499958389490360388),(1235,10846928735012479344649),(1238,486444290798067748),(1240,119988322859736639935455238),(1242,12885401653),(1244,129208187396292),(1245,7248289837),(1246,88515048620092),(1249,8560320698775009304709),(1251,8449599696438547857613),(1252,6174449709),(1253,29140413947940),(1257,25692736069540179337207812),(1258,3557138473),(1259,8560320698774203957381),(1260,40134926082070),(1261,3691372585),(1263,9445777926760882086064),(1264,3837138964855463813125),(1268,396356902134743065),(1269,382846103252631577),(1272,116561655046169),(1273,454914145805574217),(1274,454916894853079113),(1275,3837377679278167588900),(1279,486445391383535689),(1282,1031430429688086697),(1283,125909249663177),(1284,3984965149814424313933),(1285,9076667383459068944550),(1287,55529699713065),(1288,12080873533),(1290,391847256133091353),(1292,53),(1294,30240126902308),(1295,53332220223570),(1298,753717),(1301,532533),(1302,396347005456244744),(1306,131407009308846),(1308,396364601669238806),(1310,884781),(1312,129207985578148),(1316,860244157367992361),(1317,1053967671761666148),(1318,12081004605),(1319,1957950),(1320,1958079),(1322,463924643527991334),(1323,50583374045252),(1326,4989943235028163053393220659781640),(1327,1053962173263577112),(1328,101167217877155),(1329,968374536876777616),(1331,436884902009708561),(1337,633883637500336694137533497496),(1338,7711207445555250233352),(1345,7248552021),(1346,8449410519962276364451),(1348,884789),(1349,8375812720143709257879),(1350,1058471818326024355),(1352,15905595477),(1354,6510305340),(1361,4827797863492606607893446817030214),(1362,999917878961684551),(1366,1053962173263904832),(1367,1053962173263806516),(1368,50583441154067),(1369,3025513753557407571987),(1371,436897545118228497),(1372,262472608284849956899566780422),(1375,3247018808627530489881),(1377,463926291654434857),(1378,436897548205727814),(1380,105559626522677),(1381,74356833941526190629372056),(1387,3800421139085892444185),(1388,5905784839),(1390,807168341448910074680627986440),(1391,253975),(1393,53332421574741),(1395,7933059319031923941522),(1396,770113),(1398,827437),(1399,794655),(1400,1491011),(1402,235228555994759613458237407236),(1404,270367),(1407,130307497607301),(1408,292768063391211537),(1409,5905834009),(1411,14228553812),(1413,8560262138234951311496),(1418,6241869889),(1420,3837233542096906035205),(1425,12886310973),(1426,831925026245498467605738160144),(1428,436899197540278304),(1430,4161151023),(1431,4362444841),(1432,26598397398572473734340630),(1434,468400752277372933),(1435,117110874611776),(1436,396352504088174609),(1437,1351733),(1438,106115154485412),(1439,486445941138989091),(1441,436884902009765913),(1442,30240126902313),(1443,3691331610),(1444,3837125451857222836232),(1445,7181140013),(1448,3691241497),(1449,468400752277348360),(1450,3837377657284981891077),(1451,3837170491702391414819),(1452,65965048824849939653355528919397318662),(1455,6845644865),(1458,901175),(1459,50583441154115),(1460,5704785980),(1461,90713266470957),(1462,257520848017082000808675057681),(1463,125906229436460),(1464,1031425481885761580),(1465,1031430429822328876),(1469,3911169162471503659074),(1470,8560158544446459527332),(1472,31435318265738591692202009),(1474,490947890224078903),(1479,98967589756989),(1481,7181475900),(1483,30239925551130),(1485,3837377679278167367685),(1486,83018027180057),(1488,436889298781077529),(1489,6510256188),(1490,6510256193),(1493,436889300391763993),(1501,125356473598052),(1504,6912720943),(1505,6912745519),(1509,1026937274548166740),(1511,463926292795432998),(1512,999917328065290387),(1516,824257699868868660),(1518,70125113998062017867710609),(1520,1112518865903722660),(1523,51682885672982),(1524,55531847393340),(1526,1026920777310019647),(1527,1026919682362122292),(1528,1941725),(1530,14831493165),(1532,3579064689608527888401),(1533,770095),(1534,6510256173),(1535,6912663593),(1536,53332555579425),(1540,3557138458),(1542,1827007),(1543,100617462030500),(1547,1941549),(1550,117659824472129),(1551,7248289845),(1552,8191327264458348740791),(1556,51682952798215),(1574,3837386691973973581859),(1575,532512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1144207840b022d 0x2d4377443d8bf6 0x111e49380cd0c32 0x46a22cc4970cd5) (w 0x1a6208dc0f909de 0x11860ff80870c06 0x227445c8c171281 0x23fc0148461081e)) (q (w 0x180c0ff8617010e 0x1fec44386bc88cf 0x7cc23388ff0052 0x11c630181ff010e) (w 0x119c23888790d79 0x180c04388ff0052 0x2d92233c1ff0c2e 0x1024238c1170cc2))) (q (q (w 0x119c45b86131186 0x119e0f9860303fe 0x184c45b84091185 0x8a44ad884a8903) (w 0x143411744858c26 0x1b0c1b68313030a 0x121404380ed0cc2 0xd040f981ff0c06)) (q (w 0x88c187811508ce 0x103c4ad8846845f 0x7fc1148467045e 0x2fb45278116845f) (w 0x184c30188750902 0x1216116809688cf 0x121443484e310e1 0x185c187822f08ce)))) (q (q (q (w 0x1182117c1f303fe 0x1fe2230c1ff081e 0x125c21844678312 0x111a218c6c90a46) (w 0x119c2188a830c86 0x211c0708a071172 0x21c43ed889d1432 0x21c117860308c2)) (q (w 0x8b404b81ff0c2e 0x16c5858098812f 0x104c2558777020e 0x1fec08b810309ea) (w 0x230c240851b081e 0x184c30188b70fbe 0x7cc117809700b7 0x14ec00c409783fe))) (q (q (w 0x125c291880f08b2 0x133420584708207 0x7fc0f98603012e 0x1a341a58496820f) (w 0x1dc2116c2d50cb2 0x1a541ca86690dda 0x8be18983110d86 0x2f9c2b4814112b9)) (q (w 0x7dc0fd84a3045e 0x50604b861303fe 0x5040028a1d1089 0xd2c13f8497101e) (w 0x8a4111822d0052 0x41c0ff8603012e 0x5041a586c88283 0x8bc4ce4141812e))))) (q (q (q (q (w 0x7fc30981f703f6 0x9fa114c0970946 0x504114888d0696 0x25c3018223020e) (w 0x1c0c5e5410783fe 0x116446085a50fbe 0x5061a586c9092e 0x25745e583290635)) (q (w 0x21d440781410a8e 0x22dc1a58497090a 0x180c3098097020e 0xc0a04bc1ff0446) (w 0xe141768a3d152a 0x154421b410786c6 0x3643fe4107820e 0x39406987768283))) (q (q (w 0x18a40f086348453 0x48e313812283c3 0x2aba004c009106d 0x1964014422d8aae) (w 0x74635781d0845f 0xa213fc52f0e91 0xdf40e742d594c2 0x236436241cf9786)) (q (w 0x1e0c3e781cf06ea 0x5ac1d4430386ba 0x5ae0e784c11246 0x161c46f862f0d81) (w 0x15441d183a902e6 0x1d41d08c0082e7 0x2a5435c86b702e6 0xd7418187830f9e)))) (q (q (q (w 0x7bc19889d682e7 0x1f2407387c28607 0xab430d43119432 0x125c156880e86fb) (w 0x176040805c8743 0x1f32040c5770b45 0x7cc49543a982e6 0x1c9a218c4390d86)) (q (w 0xa4636185ff0522 0x9de13b82750461 0x2112042c0850e55 0xa8c0144005800a) (w 0x65c230c33b0547 0x14ec06c80aa88cf 0x11641288019085a 0x65c36484970c4a))) (q (q (w 0x1f0c07c87f88033 0x11c650c883e8157 0x1b121b2c3650f91 0x1b242b4857b0256) (w 0x33c22083ce8257 0x120628a84b11202 0x79a242c36b11d9 0xf8c47541e786d6)) (q (w 0x126e28c85a28933 0x13c2241c5690905 0x1b42250cabf07fe 0x101439c811b008e) (w 0x54451c82ef05e2 0xc4c113411b81f2 0x9cc35b4151871a 0x14c015823504e2)))))) (q (q (q (q (q (w 0x8c40fa82be844f 0x1c940fc85ef013e 0x7d6306874b11d6 0x9a2026c04d1691) (w 0x241433c80ef154a 0x7760ee80288463 0xa2138c2d10051 0x7a401441ed83da)) (q (w 0x75e0eb802883d3 0xa2139c65b0051 0xa1c01442bf8ca6 0xa061408028850f) (w 0x992168c8fb0051 0x9ac170426584d6 0x7c613581f085c3 0xa2166c2cd0051))) (q (q (w 0x98c014407180e2 0xb0e161802884c7 0xa2130c2610051 0x259c014406f80de) (w 0xb161628028871b 0xa2169c2d30051 0x1ca401444058cca 0x12be3b980288953)) (q (w 0xa225fca8d0051 0x9ac5c744c18c3e 0x123e247802889a7 0xa2155c2ab0051) (w 0x262c014436786ce 0x135e2c1802889ab 0xa226ec26b1645 0x112401444e191aa)))) (q (q (q (w 0x4c609880288893 0xa2274c5550051 0xa9401444eb8fc2 0x13be37c8028854b) (w 0xa2039c0730051 0x1674014404b8096 0x13d64c2802889e3 0xa2135c26b1499)) (q (w 0x324014405f80be 0x1e603c80288193 0xa20f0c1e10051 0x11bc26540298246) (w 0x4e43f5412388d6 0x10ee21d88748273 0x34235c47d0fa1 0xf8c4fb400d802a))) (q (q (w 0x2dbc0ee881888df 0x10ee21d88bc8997 0x3228aca910bc5 0x884129400d802e) (w 0x1f4c2eb889a802f 0x80c0fc88048443 0x19ec5fd814484a7 0x15b45d1897f0b1e)) (q (w 0xda44d841458a9e 0x149651a86868a43 0x14ce1cd82e50f39 0x189c19980230325) (w 0x12544ef402385b6 0x2d2c16e88aa8a77 0x2a5413a877a85bb 0x15265ff81308a83))))) (q (q (q (q (w 0x184c14b81ff0831 0x6c40db8204852f 0x8162a7850d0c26 0xe7e16d8333073d) (w 0xb242d483d714e9 0x6ec4c842c98a22 0x2120ddc2eb1166 0x904475441989fa)) (q (w 0x22bc14580848aab 0xeea145c48d0056 0xc643da838f0586 0x284447e42c3866a) (w 0x251c17145678602 0x1c2c1f1855485c7 0xa8c2a784ff1302 0x75c14082610f6a))) (q (q (w 0x99c066877d0336 0x192c322864901ba 0x45417187fd0b5a 0x1f9c1cd87ed0f0e) (w 0xc32066c6430ace 0xa1c01380eb05f6 0x155613387e70976 0x1f8c07580b903e9)) (q (w 0x6cc0ee81e908de 0x1fb43c3800f0aaa 0x159c3f3839b0976 0x1f0c28386050b5a) (w 0x190c32586450c92 0x9c3be40b9819a 0x2dc45b782fb050e 0x178a013c94704ce)))) (q (q (q (w 0xb4017830d0d4a 0x7f41c38298805b 0x21cc15782590cce 0x1834026800f1606) (w 0x281418687e30366 0x1e1c01680eb05f6 0x1f0c28384bb0fda 0x193432385670fce)) (q (w 0x33405c87fd004e 0x9e32185670fce 0xd1c016c6630d85 0x12f42a686950ebe) (w 0x1adc35a86e107c6 0x16b438589ff0ba6 0x28f45b987fd0c0a 0x159c3f380270f0e))) (q (q (w 0x2494331836e805f 0x1ad42a98b5116ca 0xbc3f4831b1506 0x9c3f687c30a0e) (w 0x2a0c0cb82a2805f 0x9e576802f004e 0x1ff205cc6c908b1 0x1f9c017802705c6)) (q (w 0x2ffc3f140278ace 0x1f9c19687e90672 0x1faa013c567004e 0x1fac1ae802716d2) (w 0x7943fe4027804e 0x33619e8974805f 0x3ae207831b0ff1 0x7d611188671321))))))) (q (q (q (q (q (q (w 0x6cc0de822f0bb9 0x7d404380331322 0x205c09841f5804e 0x91a12cc0270976) (w 0x7d43f382590976 0x6c43f842598fd6 0xf6c4c041b18f86 0x12ac21780908533)) (q (w 0x1ed4207840905b2 0x3741f683b90ff2 0x9c156854f0676 0x2ca410240dd84ce) (w 0x2ac40b288e70b26 0x1e1c3e180031736 0x12ec2b186130fda 0x153c3a884ff0dc2))) (q (q (w 0x174407d86c2840b 0x374120898106da 0x1e641938205022a 0x9c3f687870d6a) (w 0x13fc37086130736 0x8fc3f8854f0ea2 0x229c0fa87e704b2 0x276c39340dd8a9e)) (q (w 0x140c1ed87e90faa 0xab424e87f108ea 0x1b0c33086850d12 0x1d4436487ed06da) (w 0x99c35a86430c92 0x9c12c80dd114e 0xcec1d081b081f7 0x99c07d8185077e)))) (q (q (q (w 0x9c3f68787114e 0x37436481f50fce 0x27ac3e140fb84b2 0x6141df833b02ca) (w 0xe841df41b18d92 0x1b2401381b10fe2 0x81657682668363 0x2ac18b41b18362)) (q (w 0x1fc43f4833b004a 0x1a444d685390786 0x12ec38b81c10c96 0x1b2430985c7004e) (w 0x70414182a28383 0x706102836d0976 0xe843e189eb0fe1 0x6c40e08165032e))) (q (q (w 0x9c06e80fb0a8e 0x37612c81f50fce 0x21c07dc0eb0d31 0x1b2434241b1804e) (w 0xd8c51e8ba30c86 0x6c43f4847505be 0xcc1b686c30cc2 0xa0d8c0270262)) (q (w 0x64c2a382df0bbe 0xd8c5d186b912fa 0x282c196821b0976 0x9c098837305ee) (w 0x70407d87e88383 0x6c40138033010e 0x1f9c12c80dd0ffa 0xbc3f340dd83ea))))) (q (q (q (q (w 0x6cc2a7899113ea 0xccc3f8824d003e 0x9c206821307e2 0xbe06e87e305b6) (w 0xf6c37088cf1235 0x21c34a87fd094a 0xbb45b28b510b56 0x1f8c20687ed0d32)) (q (w 0xc6c01380eb01ba 0x1b0c1b6819281f7 0x1fc20c9c6610956 0x64c345849701f6) (w 0x1f8c16d8027081a 0x1b2401787e901ba 0xce416b87e681f7 0x1fa406e87e301f6))) (q (q (w 0x18bc3aa40fb805e 0x10e45b28925052a 0x1e1c28380fb1506 0xbc3f480270fda) (w 0xd8406687e6804f 0x1f0c06e87e31746 0x1f0c19f8137004e 0x3743f182db004e)) (q (w 0x1fac1ae8b68804f 0xb643d24027804e 0xbe1cc8065041a 0x252a066c2cd03c1) (w 0x38406a80e908fa 0x3ee3f68b5e81bb 0x1f2075c0eb0fd1 0x1faa09bc7eb0fda)))) (q (q (q (w 0x8bc2fc40fb81f6 0x3ae1b980ea8327 0x1b6a0d8ca190fcd 0x1b4c3f841c18a42) (w 0x9c3fb87f904a2 0x1ae458a88f083c3 0x1fac1b480270fda 0x1d2422b894c83eb)) (q (w 0x83635c820589a2 0x16fc5d589530fe1 0x1f0c3f580dd03b6 0x1f9c01387f701c2) (w 0x23a120c1f51432 0x9043f1832f0c4e 0x5c4286811f008a 0x1fdc07080dd0f86))) (q (q (w 0x28643f381f5004e 0xddc3e140458fd6 0x1fb43c380e10482 0x1f9c0fa80270fee) (w 0x1143f487eb1432 0x16fc06e8824808b 0x23e3f580270fee 0x257a08fca2b0fd5)) (q (w 0x1adc36186c50a5e 0x59424385a083eb 0x14c5d589e9083e 0x13bc36285690fc6) (w 0x180c3f8850f06ea 0xf5c1f784c9098e 0x3742f185dd0f86 0x47c3f38b6f01c2)))))) (q (q (q (q (q (w 0x1fac01387f7011e 0x116022822f008a 0xa02047c11f0fcd 0x238c3f5411f8c86) (w 0x1e1c1ae81468483 0x90432486450fda 0x3ec5e180450ffa 0x1fa424787e30fd6)) (q (w 0x1ff2047c08f026e 0x26ec04780450c96 0x1fda022c08f0fd6 0x251c047c0270a02) (w 0xb7207dc045065a 0x3ec3f382eb05d2 0x107a07dc7ed0f0e 0x1f8c0298ba10b16))) (q (q (w 0x178c301862707ae 0x23c2df81db124e 0x28643f380e10f86 0x9c3fb87f10d72) (w 0x1f9a09bca3d0c86 0x1fa42df8485011e 0x190c09b80fb1282 0xd8c01387f7147a)) (q (w 0x7345fa87e681f7 0x1fc43e187f901c2 0x3ec284850d09e6 0x13c207dc0270fee) (w 0x1f8c50c87e70672 0x3ec02280270fee 0x2dcc2a487e8826f 0x11409b8a190fce)))) (q (q (q (w 0x2b429240fb81f6 0x135c313883d0bba 0x2a22056c2cd050e 0x120a09bc99111ae) (w 0x54405586c50a22 0x76c0778b3d0fd2 0x1fb43c3808f13b2 0x1a843f1869f0736)) (q (w 0x1fdc07087c30a1e 0x89c3f88045004e 0x1f8c3e186170262 0x2cc35080e10fe2) (w 0x3ec01387f7008a 0x2ce09b87e68157 0xbe404740ab8156 0xc6c59e87e8811f))) (q (q (w 0x1aa43fc84b51022 0x2ac059808f1036 0x3ac01387f7008a 0x6fc3f440ab810e) (w 0x7340c287f1065a 0x7843f187c306da 0x14c450280e10d8a 0x23c404785470a5e)) (q (w 0x1fdc02287ed0d72 0xd8c05580fb004e 0x1d2409988e6811f 0xd7c60481c70372) (w 0x23c3f38991144a 0x1fb43c3864d0c8e 0x23e51e80fb004e 0x2ffc3f48b730361))))) (q (q (q (q (w 0x2ac04780450fc6 0xff415280ac8157 0x1b24133822f0156 0x23e02280fb011e) (w 0x972055c263095d 0xd3a056c36105ce 0x2cf414087e904ae 0x1adc4b4864304ce)) (q (w 0x1ff405687e7008a 0x2ce3c387ed011e 0x1b543f883df1349 0x15a42b588350eaa) (w 0x143413d80f10ff2 0x2ffc30989db03ee 0x24945b2899d0872 0x1fa43f187c30636))) (q (q (w 0x13c419683390676 0x11401387f706c6 0x23c3fe80ad0fce 0x3ae57787870fda) (w 0x2ffc1c282ed0521 0x77419687e30fd2 0x2fa44b480b309e2 0x9c3fb80eb1726)) (q (w 0x1ff405687e7008a 0x2ce3c387ed011e 0x14bc19689250fd1 0x25a422f874909e2) (w 0x1fdc35c86b71726 0x2b43f38045004e 0x1e1c3f6808f0ffa 0x3ee1f582ce81d7)))) (q (q (q (w 0x1f8c18d8bff0ff2 0x13c419683390fd2 0x1f9c05980eb06c6 0x1fdc3f68787015a) (w 0x23c3fe8045004e 0xcfc4968802804f 0x36401340458736 0x2ce0c88026811f)) (q (w 0x37206cc0e7004d 0x812075c34305aa 0x36c01341478802 0x8541308a8481b7) (w 0x62e0c5802682a3 0xba0c8c55d004d 0x1f02017c51b081e 0x6520d8c02711f2))) (q (q (w 0xa7431c41958492 0xbdc35781948373 0x39c5fe8812832b 0x16fc3ba41bf804e) (w 0x1d4424c41c78916 0x3c262819b1562 0x204c3ba854f0dc2 0x202407380e301a2)) (q (w 0x1f14013850d0f16 0x38c0e38812839b 0x206426580d101ce 0x39e0df8027039a) (w 0x2e5a0b5c36902d5 0x1bec3a581350c6e 0x6fe17685750eba 0x20da0e3c08d100d)))))))) (q (q (q (q (q (q (q (w 0x2d1440941cd87b2 0x8162ac831483c3 0x9a10ac22110d1 0x175c409422182a6) (w 0x125c4214241900e 0x2392124c57d0b52 0x86c0aa4251832e 0x1e7a0aac323064a)) (q (w 0x218212cc3730e82 0x126a131c8c30e26 0x16d4626427b8aee 0xa4619480268507) (w 0xd92151c55b138d 0xccc1c942a581b2 0x396072802685ab 0x4544f88a190549))) (q (q (w 0x6260c48026854b 0xb5e34d86a30861 0x1cd20c1c1831119 0x18841e984b715fe) (w 0xdcc20482c105b2 0x218404b843885bb 0x190c4dd844885bf 0x21e45af42e3873a)) (q (w 0x60c306861705c6 0x223c5af41838736 0x60e30686130306 0x17d429e84131515) (w 0x12c4289815f1192 0xb8e3a28bca82bf 0x1834301822302be 0x57e30986171142)))) (q (q (q (w 0x9c2dd822905c5 0xd2c39e88610cc2 0x180c111815f1186 0x22f20afc6130c1a) (w 0xbdc37484a301c2 0x13cc1a5886106e6 0xb8e21c88608453 0x230c02d819503e6)) (q (w 0x185c450860d0452 0x57c5f787df0676 0x60c30988750446 0x230c289811080b7) (w 0x2eea088c8610696 0xcb408a84cd0026 0x230c1608bba8027 0x185c450860d0026))) (q (q (w 0x4e1118bef0c26 0xb7a04bc09705c5 0x21d40af805b0026 0x1da009c6130306) (w 0x1f7c01384650236 0x1b2444787bb0282 0x28645f788c309da 0x1b241488bcb004a)) (q (w 0x88c45088750026 0x184c30686170306 0x40c1e880188027 0x440438a070a46) (w 0x10d200cc6c9092e 0x641d080870332 0x14f443e405b899a 0x85c21985a900ce))))) (q (q (q (q (w 0xe8436484090a2e 0x15640134067892e 0x16c479800300ef 0x125c00883a1140e) (w 0xc0c03380190d92 0x18343018223010e 0x305c0bc40198026 0x16e04384350886)) (q (w 0x19e0bc86511085 0x111c40785290491 0x195c24a861908d2 0x133402d8067088a) (w 0x172202dc6c9010e 0x186414e880f08d2 0x1b2432b853b092a 0x1b2413d80028237))) (q (q (w 0x46c03380770166 0x185c00c805b113a 0x4c301860d010e 0x10d45fe889a8033) (w 0x108408b405b810e 0x99416582a10d0e 0x872033c4510c82 0x8241d8829d0216)) (q (w 0x1d6c21080110d0e 0x114403386970bf6 0x18641e782fb002a 0xc0c21a8223124e) (w 0x214a00ac087140e 0x190c32880679506 0x21c5038561002a 0x216c0ef8026802b)))) (q (q (q (w 0x19cc1be88b90696 0x21c1808a83000a 0x344013410b8c86 0x21c181844b01a3) (w 0x42c493860d0026 0x180c00c805b002a 0x5630680130c2e 0x6654186430b89)) (q (w 0x16e41b834b035d 0x211c20786ab0031 0x88c41b805b0696 0x2f4439a4019810e) (w 0x2a0c32186c10ad2 0x24433081c9108e 0x6ba085c373010e 0x6408583ff158a))) (q (q (w 0x180c3a2883f09fe 0x2c1c009860d0c2e 0x11640014019802a 0x9c10286c90742) (w 0x20fc24b86c90022 0x180c00a80191432 0x56009860d0c2e 0x12ac10d837301d9)) (q (w 0xc35e8153109e 0x1564047886510de 0x281c5568435004e 0x241a00cc08d010e) (w 0x15b41b9875b07fe 0x17f443884ed07f6 0x16041478a568217 0x108c0a982e10112)))))) (q (q (q (q (q (w 0xdcc2fd875b0436 0x125c1eb85fd089e 0x45e35e884e8113 0x125c01386870112) (w 0x19444dc88710216 0x10d400c85fd08a2 0x219443780870446 0x180c00a8869084a)) (q (w 0x4c30686170306 0x2abc0708a5e802b 0x7c41b9831c8033 0x1c3406f88370a7e) (w 0x226259852701c2 0x2243e481db1295 0x112450389b90032 0x6629383ef010e))) (q (q (w 0x11240438c171331 0x180c3068013002a 0x5606c80148113 0x4c00a8137107d) (w 0x4e04486170c1a 0x1b2429c83b70309 0x1b240124015865a 0xb6c3648250804b)) (q (w 0x1efc35182a28113 0x18940d589b907a2 0x52c28e83ef092e 0x67c2e381f48217) (w 0xd7435c83751106 0x59c46883a28237 0x1ebc1d281cf02da 0x46c1ae83751106)))) (q (q (q (w 0x4dc4de8002826f 0x1ae42a3811b022a 0x9fa09bc37506ba 0x1cb457441418b0e) (w 0x191c15c881301ae 0x220c0e787af056a 0x46c35b86b908be 0x216a03fc17300fe)) (q (w 0x1f6441807f00fa 0x190c493825b004d 0x21141ae86270d6e 0x204c597813680ff) (w 0x59c0e0407f80fe 0x1f40b680748237 0x46c1d2407586ba 0x220c1ae807d00fe))) (q (q (w 0x1484445407d8f5e 0x1ebc441807f00fa 0x73a03ac075026e 0x6a403a888306ba) (w 0x1c144394075826e 0x1f65c98a9517d2 0x1d203fc0e3004d 0x11143df40e3974a)) (q (w 0x43c2bd84de8237 0x34c013410f8d5e 0x4de028856481a7 0x35c38884cd0815) (w 0x52e03a886e81af 0x1d20a9c17700e9 0x1abc17f415f848e 0x5de20782d882cf))))) (q (q (q (q (w 0x69a0c1c373053d 0x8bc0144195866a 0x66613884e08053 0xc220cfc50507b9) (w 0xcc00841a78c4e 0x6a616d83368023 0x54202ec33300b9 0x113c055415183b2)) (q (w 0x6ae28789e88157 0x5fa0e0c4f30bb1 0xf1c4a2417f894a 0x5561b98154839f) (w 0x2c2012c3eb0049 0x1b2408140b181ae 0x8e01e80228207 0x2cb20edc3cd0db9))) (q (q (w 0x15440c341df8716 0x7c627b87d6830f 0x21020fac5ad0789 0x30a407b420585fa) (w 0x826289891681ef 0x9a065c0cb004d 0x1c4013418d831a 0x1be037802680e3)) (q (w 0x9a0bec17d004d 0xafc27a40278abe 0x1fc06887ee842f 0x12c409187b0843b) (w 0x34c07287ee8247 0x100427c841a81a7 0x8a64a888ee81cb 0x23a4114867710e9)))) (q (q (q (w 0x15a407786228453 0x1a40458396848f 0xcbc125832302ba 0x2e17e820b0016) (w 0x5761ab8af50d89 0x82e14a89a50e4d 0x92619f81890785 0x24ea125c18d0131)) (q (w 0x9464818af113b6 0x2ab212dc88f0d79 0x1b24494400d801a 0xf0a132c62b092e) (w 0xcc048427b8166 0xce416d827a84ff 0x140c3e9427b8d92 0x8b4002428f93e2))) (q (q (w 0x5cc2eb8074845b 0x8a6114880680eb 0x2fc4342859b0d0d 0xcd40ca81b8853f) (w 0x48e2888122832b 0x20da0dccc1d10e1 0x8ca150c38317b2 0x1b5c20081f90506)) (q (w 0x162405040ff81fe 0x15ac39f40a1890e 0xa0e383858d080e 0x41210cc7990431) (w 0x1334021880312fe 0xad60cb87ac820b 0x15a40c8818b0b41 0x20fc42284970d8a))))))) (q (q (q (q (q (q (w 0x25fc27384f709da 0x1924504823c8573 0x15cc2b8872d0dbe 0x16840c587c88583) (w 0x57c18381911602 0x2fc405985a48317 0x20e436482670d12 0x212c15384970316)) (q (w 0x1a520c5c6c30cc2 0xf7c458814d031e 0x10045e789a103f2 0x15c4160818b107e) (w 0x1b1433186670ad2 0x18343c9883b0d86 0x53642585ad12fe 0x5340c5c2b906c9))) (q (q (w 0x20fc0858844829b 0x53427984f709da 0xa9e3648180831f 0x1cb4484845b0d69) (w 0x14620e841700a2 0xaec39689090769 0x10040288477074e 0x1b0c333866312fe)) (q (w 0x14630686c50ae6 0x42c15cc35d02a5 0xa9c41c8051107e 0x454267897f106e) (w 0x63c0a687931076 0x16945f8868280a3 0x1d441c80b30d92 0x171c49784970216)))) (q (q (q (w 0x2c6407980fe8577 0x1d1c053804f0de2 0x39422a872d0e96 0x20fc200870700a6) (w 0x199c2b485710576 0x1b0c36286610cc6 0x20ec1ad84cf12fe 0x63c0a6860d0f26)) (q (w 0x2a8a027c0510f92 0xfa426b8271045e 0x1e4c31380891072 0xf6c49a4051822a) (w 0x212c2d682c11342 0x198c333857300a2 0x25fc36186c50cc2 0x41441f860b0802))) (q (q (w 0x200c0c587931076 0x1c4c41b404f809e 0x127442387c908ea 0x168c2d285110a3e) (w 0x1461b686c50ad2 0x2cc1df836304cd 0x3ce05986b700a2 0x3fe41b87dd0f91)) (q (w 0x4163648a51077d 0x80443980a71631 0x14c38380e508aa 0xdb441b80231006) (w 0x3e442585b30526 0x22a42f685f30d86 0x1b042b9857111ee 0x1e4c41d860b0802))))) (q (q (q (q (w 0x19d40824023907e 0x11444be822d0b4a 0x147c3e480230956 0x198436484e70a3a) (w 0x168a053c8470976 0x12ac228897d045a 0x6442d140f98d92 0xaf401141058d92)) (q (w 0x19b43e48365045a 0x3e4082897d032e 0x12ec33086c9014e 0x29e3308919108e) (w 0x3e6364829d0d09 0xa8441b848104b1 0x3e441c87530322 0x26e40d184d90062))) (q (q (w 0x248407680910ca2 0xa8c0198087155e 0xdb420784b10a22 0x15dc48c86610d8a) (w 0x10ea048c5690af6 0x3e61cd808f01b2 0x21d2082c10f08f5 0x1dda0a6c0f9002a)) (q (w 0x22f406a894901d2 0xbe43bb418b84b6 0x63e06a830d01d2 0x22f450a80fb1185) (w 0xdb412d82ed17fe 0x534430818b1032 0x3ee07c8875030a 0x12a407c80b310e9)))) (q (q (q (w 0x3ee07c887501f6 0x12e4311852b09bd 0x2ffc3bb840f01aa 0x53626581e903ae) (w 0x2a0c4c0845d12ad 0x15a40a6818f117a 0x2d9449285ff01de 0x4544478385133a)) (q (w 0x5361a588c30a1a 0xb4c09e418581f6 0x218418c817d031a 0x4f607c8875030a) (w 0xeec1de817d0539 0x21b20c2c0f910ea 0x21d44308475031a 0x223c083818501f2))) (q (q (w 0x98a07dc13d01f6 0x2ffc012413d859e 0x3e43648874804b 0x41c0a6418581f6) (w 0x23aa0a6c88f030a 0x117413a864713c2 0x3c55886b50d72 0x36445e854f1302)) (q (w 0x66c0e988190026 0x143444787bb1776 0x3c0eb8bba801f 0x218407c8875167a) (w 0x21d407d86c9029a 0x2cc1df400f81f2 0x13ec01288c28027 0x150443940fb854a)))))) (q (q (q (q (q (w 0x3c45fc414d856e 0x8620c2c87311d6 0x6120c5c54b0ad6 0x14340a689e116ae) (w 0x7ec4818b58829b 0x2d443a3814d055e 0x2a5451e85510c8e 0xd8c44787bb0d72)) (q (w 0x2d640788b30829b 0x21cc3a3804d056e 0x6164ed8b5105da 0xbb409984ad1565) (w 0x21d4007832d10c2 0x9bc35d413381f2 0x13434a85310a6e 0x7fc099889f03b6))) (q (q (w 0x1eec4f08b5704a2 0x20641b182ed111e 0xcb44308b510672 0x13607c8875001e) (w 0x1a54189853706a1 0x7fc11585b90472 0x2d4436f82ed03ee 0x61402682b713b6)) (q (w 0x5341b1888f0f76 0xcb443083391032 0x10e400780f910ea 0x21d4007832d10c2) (w 0x28f4323864d01f2 0xcb4430814d01f6 0x21d400783391032 0x94430404d81f2)))) (q (q (q (w 0x21d419c8819065a 0x1b24009402581f2 0x3e443a804d04ce 0x4ce0ef808481f7) (w 0x164a0a6c89f046a 0x5340c2c16f091a 0x22f42a7819f145a 0x1eec450805301b2)) (q (w 0x13407a850d111e 0x218407d83391032 0x3c07c8875065a 0x20642868ab6829b) (w 0x21d400780fb0672 0x44445e418f81f2 0x2cd458c81ff1302 0x4cc0a6850d022a))) (q (q (w 0xce440c80f5031e 0xcb4430804d01f6 0x1eec07c800f10ea 0x2064447818f0e2a) (w 0x3c19688610672 0xa0a026c0f910ea 0x22841c08053063e 0x3ee2868819111e)) (q (w 0x3ec21582310559 0x18bc3448685090e 0x22f42a78a830c86 0xebc19c881901b2) (w 0x19841a588c30756 0xdb436285690d86 0x3c1968861009a 0x1a2207dc0f910ea))))) (q (q (q (q (w 0x1702088c5a517e2 0x292c450848700d6 0x9420781f30d12 0x10e45f88077004e) (w 0x206408a800317fe 0xeb41d583af0672 0xdb4361866101f6 0x3c1968861009a)) (q (w 0x22f428380f910ea 0x21d4007832d04c6 0x125c09e402581f2 0xeac1d780250222) (w 0x1b0c33080fb075a 0x1341b686c50ad2 0x21d4007832d10c2 0x25c40c402581f2))) (q (q (w 0xcb44308339004a 0x3e07c8875001e 0xd4c007808f0fbd 0xb3419983b8801f) (w 0x13606d814a804b 0x1a3c253812d0349 0x1de03f846a80d7 0x3204bc0d91071)) (q (w 0xab407640f984e6 0x4b609c814a81f7 0x29ca099c50313e5 0x156c2be413d84ce) (w 0x63e1b68012829b 0x22020cdc2cd0025 0x297401541a380de 0x36440141a580a6)))) (q (q (q (w 0x34403b41d39456 0xd9c099886880ef 0x1e6c4da81ba83b7 0x4e441c41bb90ca) (w 0x1c414681a083bf 0x1c6143828100de 0x3a0d0ca830295 0x266c00b41e995da)) (q (w 0x34403f844c802f 0x204c01e885a83f7 0x8ae0be824a8403 0x18d2116c2cd0491) (w 0x1cc41a642398732 0x1f62124c8730dce 0x39a125c08f01b2 0x6b43a340e78672))) (q (q (w 0x8e4018862c84a3 0x3c302837f005e 0xc6331863a805f 0x1c9a054c16f0151) (w 0xe144ed8b650bfe 0x267416b82468473 0x1f42123c385124a 0x1e2212cc7c5126e)) (q (w 0x96e068807f1292 0x1b12131c409048d 0x118c3d8426f90ee 0x141c25042759202) (w 0x5640b083b8853b 0x12a0acc7bd084e 0x1ad42c98643090e 0x5862a784ff03d2))))))))) (q (q (q (q (q (q (q (q (w 0x3c56481db1071 0x293a0edc54f03d2 0x62c3a5829b10ee 0x1b84321864502de) (w 0x3c0f486b502c2 0x1020b0c54f09fe 0x190c14d82810c7e 0x1cc23d81a10126)) (q (w 0x21944348161109e 0x76c1d486cb0f36 0x7a40ee815f127a 0x201c50c88390266) (w 0x24e2a7800f02be 0xbc2d6880b0f65 0x1e8442381770a36 0x1e44bd81f30696))) (q (q (w 0x1943b7805f106e 0x99c00783670c56 0xbe01e833f03d2 0x27d43a2808f107d) (w 0x153c0078745005e 0x47c541402f8126 0x56201ec1e9051a 0x103c10884b9018a)) (q (w 0x845be803d04b2 0x1f6c0ee8339071a 0xc3c0f482670f92 0x2d1a010c62b0696) (w 0x4d4333820304be 0x1c0439088a90be2 0x62c10c823d0fe6 0x7a42d686050076)))) (q (q (q (w 0x3c2a78b670dc2 0x16c123403d89fe 0x13fc4c0405b908e 0xd2c187805a80bf) (w 0x23ac349809480b7 0x2b8c50f81f304ae 0x7745be828115b2 0x17c1f185d100b6)) (q (w 0x19145b38ab1007a 0x1ad407a86e10c86 0x13fc007862b0042 0x1d140f482670a9e) (w 0x34449b87688043 0x1ad4321807100fe 0x8441f81dd0672 0x7a4133854f061e))) (q (q (w 0x77459e40218e8a 0x16e3e487cb007b 0x1a1c55c848708f1 0x1fcc45486610cce) (w 0x192401d8b670432 0x181454186430c8a 0x153c27f800f0b5a 0x17c1f8879c80bf)) (q (w 0x7a4133862b00b6 0x20fc01e885480b7 0x1d140f4802100b6 0x27d40af8093005e) (w 0x23aa010c54f001e 0x62c09085f104a6 0x192410c83e30fe6 0x181454189810c8a))))) (q (q (q (q (w 0x153c27f800f0b5a 0x23c401402f861e 0x205201ec0210e8a 0x20241a5802f04c6) (w 0x3c11f880d0f16 0x21cc11d8a0a805f 0x17c4357866703e6 0x15bc3f988151152)) (q (w 0x19240c582190ada 0x16b43028a830c8a 0x20242a784ff001e 0x30345e8405b8f16) (w 0x78c59e405f82ce 0x15b440a840900be 0x2a0c32286490432 0x2034017880500b6))) (q (q (w 0x286440180e7047e 0x84404878b007a 0x7a427f854f0126 0x92c4224021801e) (w 0xf6056800e805f 0x20dc1678713108d 0x9ec3e4801f04f6 0x8b202dc2911432)) (q (w 0x16e02d86c903d2 0x1984344821701f1 0x15a42cc85770d82 0x12c4357810f09b6) (w 0x1fba038c1e90a22 0x354089895501ba 0x20e203cc32f01d2 0x3241cb4093989e)))) (q (q (q (w 0xcbc03c8157015e 0x7a450c809303ba 0x7a4138807102ca 0x165413a4071807e) (w 0x1b040068661042e 0x43c26d85690aee 0x144425886af029a 0x2e4c160407983d2)) (q (w 0xd740b68bc315d2 0x6e404988391076 0x36400786050b5a 0x16b41d4803b1432) (w 0x1e404ac00f0c0a 0x24a038c03f00e2 0x59403881e900e6 0x20203cc05b1432))) (q (q (w 0x14440a6800d0aae 0x2065af8838801b 0xcac07783cb1432 0x1a9433086c306da) (w 0x102c0dc846d1196 0xdcc1098079001a 0x7a403880730306 0x3602d83a9054a)) (q (w 0x1ee2038c3751071 0x2e0f481dd0016 0x1b140058a1900e1 0x1abc61085690b2e) (w 0x25401f85110962 0x20e441d8b5e8017 0x7a40398a1900e3 0x7a4138800d0016)))))) (q (q (q (q (q (w 0x28640e6400b80b6 0xb944da825c801b 0x2c06c800c80f3 0x2b441c400b80b6) (w 0x3c04ac8650f36 0x24c05b8ae8815f 0x125c0578a2b0322 0x77408240b78a3a)) (q (w 0x14740f484b1016e 0x15c40808168816f 0x1b0c2f786c1033a 0x191432486870cc2) (w 0xf5c4b085d30c86 0x16b43028043085a 0x1cc2124043801e 0x9c443288710086))) (q (q (w 0x18ac28e849703d2 0x16c00580b7061e 0x20ec0218b5e80e7 0x1cc515848f108e) (w 0x7a4138830f016e 0x18ac28e849700b6 0xec03c40438016 0x219400786050b5a)) (q (w 0x1ce1f58097109e 0x7d4297845b039d 0x1a1c32186b50ba6 0xdec36186610cc6) (w 0x18142d688a30ea6 0x1cc03cc0d9001e 0x7a413884bb07d6 0x1ce31584970822)))) (q (q (q (w 0x2de4388713109d 0x128203cc4bb00f1 0x6e445181b506f6 0x1e406c83a91456) (w 0x18ac0218073016e 0xea40058411092e 0x36c02d81e904e2 0x1db405688028017)) (q (w 0x2c3c58809001e 0xb3c402404383d2 0x205202dc00b0086 0x201402d80738e26) (w 0x10e00587c50086 0x8940eb82c5050d 0x240409187b9021e 0x16e0f485110962))) (q (q (w 0x1ae432481410749 0xd74471837515d2 0x7ac3318079801e 0x205440484bb0b5a) (w 0x200c0f480eb00b6 0x10c40381911456 0x2d7c005880d001e 0x2c4048043100e)) (q (w 0x201a021c29101b6 0x2e005804303a6 0x2a021c0d91215 0xefa02dc00f0386) (w 0x36413386c900a2 0x16c0f481910166 0x2de1c38bc080b7 0x3c02d80d90129))))) (q (q (q (q (w 0x20ec5c98078812b 0x2c04a84bb141e 0x16c06c8043001e 0x10e1d980028017) (w 0x24945b280f1037d 0x16e3898b51133a 0x105c21c85eb0415 0x203430883db0faa)) (q (w 0x15a40888487092e 0x1b8436186c50cc2 0x20243e2836d0a0e 0x5413d83bf0f3a) (w 0x2cc13386c908ce 0x7a4007800b02be 0x1e40f4813880f3 0x16a03cc00b02be))) (q (q (w 0x99441f83db0faa 0xd9437086c30cc2 0x200c022836d0f92 0x28641e183bf1076) (w 0x57c3ce82670d92 0x7a403c800f0016 0x7c401405b8166 0x2bc03c805b1432)) (q (w 0x16e03c800b02be 0x26741c28adf02b9 0x12945c287d480f3 0x2d9c3ce89db0e4e) (w 0x1274147838108ea 0x198414f8689092e 0x1b24009836d0d86 0x2fc435a875104ce)))) (q (q (q (w 0x2c0af80030a8e 0x1b8405981e90446 0x82a04ac00f00b6 0x20fc28183db0faa) (w 0x19842b48111092e 0x10e45ff8b65124a 0x99c36482c30f3a 0x184c370815f1076)) (q (w 0x254230800f00b6 0x28640f4800b0166 0x86c25580fa80b7 0x2b40ef409586e6) (w 0x3c0f488650f36 0x16e02d800b02be 0x184c2e8806b0985 0x2be056884480d7))) (q (q (w 0x2b4062c6c90009 0x16c0a588830f5e 0x8e2005c00f0016 0x12ec0af879d17fe) (w 0x2d9c35a86490c8a 0x2c00784ff0a9e 0x5d44fa8b2480b7 0x8f436787090e9e)) (q (w 0xdb423a85ff0136 0x12ec0af81890772 0x1e640078b67022a 0xcd400584ff0a9e) (w 0x19140f4826700b6 0x2c2a786b50c92 0x8400540c9801e 0x3240e340218976))))))) (q (q (q (q (q (q (w 0x88c00584bb02be 0x16c01040c98042 0x3563a2800a80b7 0x26c04f84750615) (w 0x3543e480c7082a 0x1abc4c085d10f32 0x8642b687db00b6 0x1ad432486450532)) (q (w 0x845b387830c26 0x2c2a7800f09fe 0x2db40638ab880b7 0x191414c806b0432) (w 0x2d9c30986b50c92 0x2c2a7800f09fe 0x5fc3a5406b8042 0x8cc32a85d10e4a))) (q (q (w 0xd401c807b0106 0x12ec0af805b00d6 0x1ad432486450d72 0x13fc0108b670c26) (w 0x324005854f001e 0x12ec0af800b038e 0x8e2010c0210446 0x2c35a87510c92)) (q (w 0xf40174035801e 0xc42017c0210f5e 0x1e2017c02f01b6 0x226c0fb863707be) (w 0x98c21c82390416 0x152c2a882ed16ca 0x184c1a588b9006a 0x2c01087af001e)))) (q (q (q (w 0x15a435f8230806b 0x199c04284fd0a56 0xa5c092860f0822 0x3c309803503fe) (w 0x1ebc286839b03d2 0x2c07a834b1172 0xd6010802f022a 0x3c44a86cd0ba5)) (q (w 0x1ebc01e40398042 0x39c12d405b8042 0xd4409805b108a 0x2c08a802110b6) (w 0xa543aa4035805e 0x14345b28439124a 0x3c3a8805b8016 0x2d1c0d686fc80d7))) (q (q (w 0x16c31b839501e2 0x841768b65133a 0x1ac2a5800b01ea 0x161c137405b8016) (w 0x462035c00b02de 0x16c0174079835a 0x258400d811c80f7 0x84201801d04d2)) (q (w 0x1814005834b0a1a 0xbc436b8049001e 0x1ac03c869505de 0x1d1c3a587330e76) (w 0x3c2d6850d0042 0x6e00585510a96 0x94200ec66316c9 0xe144ce890f0bfe))))) (q (q (q (q (w 0x7400d86b50c92 0xbc010807b0b5a 0x1e4a00ec00b001e 0x744b8404981b2) (w 0x7601a8a190092 0xdcc20682050509 0x20ac49940358666 0x5bc23a802502fa)) (q (w 0xccc0f488730136 0x1ae017800b0a1a 0x198c01883490d85 0x3c2d686451726) (w 0x152c2a8806a8063 0x200c01880b715de 0x59401240798016 0x15ac2ff858f06da))) (q (q (w 0x1924035800b03d2 0x2dc01880790d6a 0x124401803515de 0xbc005850d001e) (w 0xd600e81e90eda 0x126005850d073d 0x1e2a01ec03d0069 0xbc00e803d0092)) (q (w 0x181401d80ac807b 0xd401e800f0b5a 0x4023898e806b 0x211c41a883e8003) (w 0x16142038707007b 0x2dec00585690ada 0x15442a587470e76 0x6ac01e40498016)))) (q (q (q (w 0x2c2b4856d0b0e 0x92405f8bf880d7 0x2cfc28680210072 0xe600786130016) (w 0x1b9a03cc0bf13b1 0x1b4433f82350382 0xe4029807902b6 0x2fec577834710fe)) (q (w 0x17540e2806b0d8a 0x19142d78b93167e 0x842a585510092 0x1e4c007800b0c26) (w 0x1cec470828a8073 0xf43a380530506 0x7a42b4856d0ad6 0x3c00586130a1a))) (q (q (w 0x19ec0bd403d8f26 0x192401e86c117f6 0xe435a87510f32 0x1e4c007800b0a1a) (w 0x7f44d388588073 0xf942f8820912c2 0x143401087f3107e 0x15a400785ad0c26)) (q (w 0x6ac005856d108e 0x1bd439787190002 0x143436c86cf087e 0x1abc005856f0ada) (w 0x15b42c388470003 0x106201ec30f0016 0x7a40238b550fea 0x3c00586130a1a)))))) (q (q (q (q (q (w 0xd540608694808f 0x97c2e986b305ea 0x7a44b081b711d6 0x3c2d687930c26) (w 0x15442a5843f0e3e 0x13f405440498016 0x73c02987f510e6 0x2fec023806d0092)) (q (w 0x1b3c371803d0d8a 0x842a585510062 0x1e4c1cd830f0072 0x364017800b0a1a) (w 0x5bc000403d83d2 0x15b42b58ab9108e 0x63c9830f0016 0x163420883810141))) (q (q (w 0x2dc00082190b1e 0x1ad43a886430c92 0x1e4c01c8267007a 0x88c286830f0736) (w 0x364017800f0016 0x7401a81c303d2 0x7a42474001801e 0x1ebc00e800f015e)) (q (w 0x21ca01ac0210002 0xa240188039956e 0x634577809902aa 0x1544001804302fa) (w 0x143408a85470a96 0x14017800b0f5e 0x8442282f7065a 0x6cc0378286800b)))) (q (q (q (w 0x7a414480c70eca 0x1e643a880388063 0x2c35a86490a1a 0x9f42ff4039801e) (w 0x22e401880390ad6 0x1435a84730c86 0x211419682f704ce 0x1ebc286801d03d2)) (q (w 0x8401a88131796 0x2b4017800b0002 0x3c01080010f5e 0x1606c82848003) (w 0x220c06c8a191075 0x200a000c0010042 0x84000814b01c2 0x1e6c02d884e803b))) (q (q (w 0x132017cb5f0002 0xbc1d480010042 0x25c0a5402f8002 0x2342018c0010042) (w 0x6c07a865d10f6 0x2f0c06c883706f6 0x143450c803b0062 0x840a581e9022a)) (q (w 0xbc30285ad0016 0xd600780010c8a 0xd401cc0db0751 0xd600080210296) (w 0x20dc1a582b3052d 0xec507814b01b2 0x181401085ad0016 0x1fca01ec001001e))))) (q (q (q (q (w 0x2b0c3628ab9026e 0x2f0c005800f06f6 0x283c01e83a90b22 0x192401a808d0076) (w 0x2c010814b0c8a 0xbc30285ad0002 0xb400d4035801e 0x36441b879306f6)) (q (w 0x4010814b0d6a 0xe401780350062 0x286400080210296 0xb65af80308037) (w 0x2600e80e10011 0xdc453388291175 0x1f200ec00b001e 0x5c43598b431052))) (q (q (w 0xbe007800b0a1a 0x364401804b107d 0x163c2c984870912 0x5c401d8bc3005e) (w 0x52c0f481730a1a 0x190c00586cb0042 0x18142d680310c8a 0x24000800f005a)) (q (w 0x6c18780210296 0x72004c0310002 0x1814004803b06ba 0x3c018802d0b5a) (w 0x3e0dd800e8013 0x20e2004ca190011 0x2c0f481c7091e 0x2400d88e30002)))) (q (q (q (w 0x4005800f0037 0x26004801b183e 0x28ac005c0d91075 0x2443280210296) (w 0x19c457340018002 0x2619a8109019e 0x200a007c5c70001 0x411784eb0262)) (q (w 0x364048401b820e 0x40c885110b46 0x3cc3218492803b 0x1b240c88803014e) (w 0x8413d80728043 0x6c36480b3003a 0x404380330236 0x103c34c401b92e2))) (q (q (w 0xcc1a58021908e 0x1ea2016c001010e 0x102c05382cb0c86 0x14400e83c101e6) (w 0x64436482910166 0x21c019811b005a 0x88c1a08001106e 0x4c4000401d822a)) (q (w 0x6c06c801c805b 0x1cec1eb8adc8037 0x2d2c32188ab0c32 0x73200ec0010d6e) (w 0x200dc01b01b2 0x1304000402f8892 0x6c06d87c88063 0xccc058401b81b2)))))))) (q (q (q (q (q (q (w 0xd6000837300ba 0xac20d81f304d9 0x6cc029861707ae 0x8bc0c9883f0c32) (w 0xd943e480870892 0xe72015c0010066 0xf8201cc001182e 0xe241b18455003a)) (q (w 0x1c1c20d84cd0d86 0xffc20586610a5a 0x10f404e80ed155e 0x14c30b822703e6) (w 0xdcc0158039107e 0x46c1b287c91006 0xd40008033010e 0x1b04330827e803b))) (q (q (w 0x211c2b680870816 0xcc400c402b8002 0xd41b9830f0056 0x660008009022a) (w 0xcc08d80a700b1 0x37c3d08001010e 0x740048019019e 0x1e4c0b540098036)) (q (w 0x2600480808033 0x200dc6290001 0x189c000401d83ca 0xe611780008057) (w 0x201dc4350001 0x1794000403d8b7e 0x11e2f180008087 0x2024c5dd0001)))) (q (q (q (w 0xfdc000404b8bb6 0x1461fa8000809b 0x202cc00f07cd 0x1894000405b87e6) (w 0x1ae0f7800080bb 0x2036c1d50001 0x3c49740738bc2 0x1ee4e1800080f3)) (q (w 0x203eca050001 0x2dcc00040818642 0x23620280008107 0x2048c6090001) (w 0x122c0004097928e 0x27e4b280008137 0x2050cbe10001 0x249c00040a7897e))) (q (q (w 0x2b606180008153 0x2057c2ab0001 0x135400040bf82f2 0x30e26b80008183) (w 0x2064c2790001 0x664000405780ae 0x3560078912819f 0x206ec5f90001)) (q (w 0x72c00040338066 0x386271800081bf 0x2074c6010001 0x21c00040eb8b8a) (w 0x3be0a78000810f 0x2078c9410001 0x3c12a40f5846e 0x3e60d38000801f))))) (q (q (q (q (w 0x2008c0110001 0xe7400040fb9242 0x4160a480008203 0x2058c0b10001) (w 0x764000410f96e2 0xa601480008223 0x2089c4e90001 0x334000411996de)) (q (w 0x46e1fe8000819b 0x208ec1ed0001 0x2ac000411f82a2 0x48628a80008157) (w 0x2091ca410001 0xb7400040d781ae 0x15602a8000824b 0x2085c10b0001))) (q (q (w 0x364004400191a6 0xdcc19780b08013 0x4c64da82288163 0x2bc4004ca190011) (w 0x4d630b8b808267 0xbe01782430201 0x21e2005c00b0011 0xf24017850d026a)) (q (w 0x219401a8809078e 0x4cc3e7800b1456 0xa9409a402f8012 0x4061e383c910f2) (w 0xd4404802f0216 0x4cc0058a2b10ca 0x2606d80090f9e 0x3aa005c11b01dd)))) (q (q (q (w 0x21c15684090d56 0xcc05f402f881e 0x21c099c02f017f 0x4de00580090886) (w 0x2fa075cb3b01d5 0x3f40758009010e 0xa1a05fc443026e 0x4de04080eb8562)) (q (w 0x4e642286bd106d 0xb9c0998b6b01dd 0x110c0438af10272 0x3f205fc0bf0012) (w 0xe405fc0bf1432 0x4fc54188448267 0x2405f86430266 0x21c0198698817f))) (q (q (w 0x4da099c837081e 0x2401982671676 0x1d1409d41418266 0x2864099414981fa) (w 0x3f4229813a8267 0xbe005802e81fb 0x46c16680eb0225 0xafc03340eb8012)) (q (w 0x502033c64304e6 0x240338149005e 0x4cc07e402f817e 0x26a017c009005e) (w 0x1ac2033c0870232 0xfe423f8443088a 0x7403580b501d2 0xcc06e80a90096)))))) (q (q (q (q (q (w 0x103c0178009010e 0x26e00e80ee8097 0x21c0198a3d0075 0x12e0258643005e) (w 0x2409d8bfd00cd 0x2a017c02f0096 0x71c0f38a830c86 0x38c432879b1072)) (q (w 0xb4005c0090296 0x12c1b481c68097 0x2e8c54186430136 0x12e00580090296) (w 0x2d9c0f3402f805e 0x2441e740678a9e 0xce403e809705f6 0x2461ac815280fb))) (q (q (w 0x1f241c2829d0041 0x240438845106e 0xb9c18280308043 0xbc044840d0042) (w 0x244242884e8043 0x240108031039a 0xc616388388043 0x125c13380390d19)) (q (w 0x9c55740898d92 0x2e424b81030022 0xc12008c2ad0d92 0x24409840278a66) (w 0x1b2409e407180e2 0x1a1204dc0b30123 0x99c01c83bf14a2 0x2cc05ac0330d92)))) (q (q (q (w 0x24017883b0272 0x2cc01780b4817f 0x78442d40dd805e 0x1e5c42881e681c7) (w 0x2fc06e80e3090a 0x2403880210012 0x190c07540218042 0xe409b40bf8d6a)) (q (w 0x24019826701bb 0x190c26e86b681c7 0x24062814a81d3 0x2bc435e40c58602) (w 0x201a016c0c5005a 0xb401040c58572 0xda40a9402d805e 0xbc019803a805f))) (q (q (w 0x21c0168971109e 0x872010c0210012 0x474021402d80ee 0x4a4360402f80b6) (w 0x186c32f86610f42 0xab40438847035e 0x724321802f144a 0x2c1c2a78a8317fa)) (q (w 0x841568373010e 0x2db4042405b8012 0x38c0d988af018e 0x1f24401883f0c2e) (w 0x2ff405f80750f26 0x240a1854f0f32 0x2c1a03bcba306c2 0x2c02d80770012))))) (w 0x28c57c88928017 0x2dc8af034a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15234908292),(1,990908476992716841),(2,14295515188),(3,1153027619761234080),(4,1744998),(5,98966247882849),(6,12886393012),(7,128105185615924),(8,60755643689579620328013876),(9,1153027620231053408),(10,106115154485344),(11,574461911225524617121948041319),(12,6641264751987539738669),(13,15638012073),(14,12148088997),(15,106115154387040),(16,1491046),(17,272257964813255188465458976565181955866649),(18,7121298996997743968300),(19,106115086327853),(20,16577273900),(21,1908905),(22,105565264298136),(23,1062977068898230316),(24,864790094702878772),(25,1908838),(26,106115154387046),(27,212945636025510547506212257796),(28,1941548),(29,127558516908076),(30,1859747),(31,13423403111),(32,131407344418919),(33,129757942939812),(34,869296443176157224),(35,129757540286628),(36,129757943185572),(37,12885737569),(38,14295801989),(39,6641516973909114077236),(40,14295867589),(42,1126018118436970659),(43,8560158546095726796933),(44,1459208065542299652),(45,22472706493872762632942491292343261392559493292038),(46,1908937),(47,968382783885336723),(49,59929289990221),(51,3579064713799662936070),(52,900803498022609028),(53,12148056197),(54,11342749859),(55,9731940396),(56,954868686199783526),(57,127558517031076),(58,14228324417),(60,128106594992180),(61,1044959372659466373),(62,8560176565442911314089),(63,1482885),(64,127556503502892),(65,106115154485292),(66,19344621101943064459608070),(67,1859686),(68,1044945627421343788),(70,1044942878038990892),(71,1482905),(72,477899867930533810982479462444),(73,105565196288032),(74,1017924028986679398),(75,12349513891),(76,11678236816),(77,58337386221988990061117484),(78,9076843043636752203878),(79,1044959372659728548),(80,135805525622948),(82,3837319124235667644433),(83,129204428759084),(84,129757942816931),(85,129203556155436),(86,99516876472360),(87,86870814924844),(88,900820542936129638),(89,12953329760),(90,869282695858618412),(91,843823),(92,990902431893364832),(93,6789226034488282898505),(96,117111478624300),(97,13154721836),(98,116561118822440),(100,129755526758563),(101,1253523),(102,905329639316201516),(103,140751448383532),(104,1482899),(105,117110874587200),(106,31435871744621996509986860),(107,900820542130692198),(108,1745077),(109,1745049),(110,8560244123285209776172),(111,8560118013149794607267),(112,118210990227558),(113,900826039352868908),(114,31435871731112847029248008),(115,7121276477898954121256),(116,15906373677),(118,9076870068534930358374),(120,129757540425929),(121,633891798893375774444606980148),(122,824251650810118246),(123,144296839291688045787446527362842868523024),(124,15772065961),(125,1044959372995371172),(127,450664581569994663533170180148),(128,109955659407385),(130,117111478624419),(131,53330743582765),(133,14295834720),(135,101167217917996),(136,11074297900),(139,7084369426170323140653),(140,12148056108),(141,11342749740),(142,11074052140),(143,824256600089059372),(144,1017921278931902549),(145,15771967652),(146,968384433085423718),(147,9076766475296261193824),(149,1004420927356928096),(150,954868686266040364),(151,74356870965626973914816608),(154,3246955758233149841433),(156,7822239241345507426349),(159,7248191533),(162,3579064714901321875462),(163,17614380569793580833649384103839604802),(165,14228652116),(192,140750441865369),(194,3579082729848781873169),(195,6510190661),(196,12953329817),(199,1153027619290873919),(200,14832803936),(202,7121298996997542584416),(203,106113677860960),(205,9445602264932319756332),(207,414377899861417989),(209,7416383839136856023084),(212,1062960025931423840),(213,40134926139417),(216,990910679572824196),(220,117660630548566),(227,105564391350336),(228,74357498213419492865400917),(232,8191322759758202986592),(243,382842255767347206),(248,6789226034488081571913),(253,15772065954),(256,7822288766099209502760),(258,9076843020546001363046),(259,1108009768114151602),(262,17614380552460002210635880016357376060),(265,100616656707686),(266,954873085051469896),(271,783718705347731559),(272,11678261344),(275,3837251554846148182041),(277,12953436321),(278,1153027618821578796),(288,954868685393428505),(289,15905234989),(290,140212453947362484370571764878481408786438),(304,96218744381484),(307,12953460780),(309,12080095277),(312,11879653420),(315,4021858615968053665830),(317,106115020169312),(320,1062946280492531756),(323,1062946280089681964),(326,100067035111527),(328,117111478820960),(338,13422501913),(339,106115154255968),(342,15638012006),(344,116561655931021),(346,8191327260608715497568),(348,1736769),(353,1153027619761102892),(356,42539758527608709396449622265197830152),(358,106114751733804),(359,968391031295574071),(360,8707917141872414392364),(362,7932969247040450404496),(377,1153051262550008016),(434,98966247776308),(441,16577388646),(444,65591937322412338755010656),(468,12886147096),(487,108312768168068),(489,116009349562500),(490,124805442584708),(530,12886376512),(539,753709),(544,990910679573217413),(549,120407396073604),(565,729666712316706881),(568,13423247432),(570,106115691372688),(578,3691421741),(584,29017208385589903601303558),(587,14027399264),(590,14026940512),(591,941364485729419361),(616,418884799030812742),(617,98960409075757),(622,12885401645),(645,3837359656632313913361),(648,119311441764448),(652,119311441272928),(657,119310501748832),(665,106115086327859),(666,53332219781145),(673,74356059173768744743911568),(699,122610245099616),(721,9445732885817342558304),(722,9445732885816805687392),(724,9445723876418527690848),(728,109962437927015),(734,3800421132487614677033),(755,94019519832167),(793,64987179224166896868991112),(796,7121298997547969486944),(807,1153049059767722046),(862,46733673816109),(867,8560081976655387877385),(868,17248559200),(869,17248551009),(872,14499438098204019703812),(879,1841997538375368710),(883,1765436344710070278),(895,1967626492090138448963675242037254),(899,360328107062009881),(903,382846103252623385),(905,5838921753),(926,7382769751),(930,6510256181),(932,32040076413534074370097218),(939,869299193029853337),(945,108314177724548),(948,900808995714924616),(972,53332488683551),(974,12214337590),(976,810737003167514676),(977,65289927228437015951573145),(979,9224480020230516654212),(1000,729666712316706840),(1067,954851092133806121),(1077,4021719004379605180441),(1092,117661167190105),(1097,29016581061176261829853190),(1126,1947269793086627482792637315137542),(1144,3542180232302615298093),(1158,32988905971753),(1208,12953501750),(1216,53332220223556),(1227,116560380575828),(1252,6174449709),(1253,29140413947940),(1257,25692736069540179337207812),(1258,3557138473),(1260,40134926082070),(1264,3837138964855463813125),(1269,382846103252631577),(1292,53),(1298,753717),(1301,532533),(1310,884781),(1316,860244157367992361),(1322,463924643527991334),(1323,50583374045252),(1329,968374536876777616),(1345,7248552021),(1368,50583441154067),(1371,436897545118228497),(1375,3247018808627530489881),(1381,74356833941526190629372056),(1387,3800421139085892444185),(1399,794655),(1411,14228553812),(1420,3837233542096906035205),(1435,117110874611776),(1436,396352504088174609),(1437,1351733),(1438,106115154485412),(1445,7181140013),(1449,468400752277348360),(1462,257520848017082000808675057681),(1486,83018027180057),(1489,6510256188),(1505,6912745519),(1518,70125113998062017867710609),(1528,1941725),(1534,6510256173),(1535,6912663593),(1543,100617462030500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xc2a384370169 0x2cc00480351006 0x109400580211432 0x1f12001c00900ea) (w 0x724423400b8482 0xab41b98087024a 0xc0108009108a 0x4650c80030022)) (q (w 0x38c08e80cb0f41 0xdcc019820506c6 0x842a786b9066a 0x4400488450006) (w 0xd60018021054e 0x80203bcb3b01c5 0x841878009121a 0x1dc1b58ba306d6))) (q (q (w 0xa9c01a80110006 0x3d2008c0030042 0x1c201ac0d700ca 0xc01a80110012) (w 0x1ac43d340038042 0x34403f81fb0896 0xbdc1b9832d012e 0x84001804b0023)) (q (w 0xcbc0708aca806b 0xbdc1b982130162 0x137400488568097 0x21c01d80950442) (w 0x440258009018a 0x6cc02d4071855a 0xf5c1b6829300e6 0xffc33081350d86)))) (q (q (q (w 0x89c0f9809d01da 0xdcc04380330076 0x1c410a861705ee 0x141c01a804b018a) (w 0x440a583a90f36 0xc010800900ea 0x2332001c003011e 0x4140024009855e)) (q (w 0x20dc5ff88028023 0xce50c80218006 0x27a01aca190009 0x12e01e811100f2) (w 0x12c51e864301e1 0x36401a8a19007a 0x232025cb07006b 0x204c073801b00fa))) (q (q (w 0xc041885b17fe 0x220c083885a80b7 0xcb404b899680e3 0xd4025805b00e2) (w 0x10c1eb8980806b 0x46c00d8a830c86 0x2894010404b89fe 0x2ff401a804b0a9e)) (q (w 0x8ac012404b806a 0x9345ee820f08ea 0x6c166811b0666 0x298c13087a0804b) (w 0x11d4423832b021a 0x1d8c2f3806f14ae 0xa1c01780a107ae 0x99c02e80810502))))) (q (q (q (q (w 0x16202dc003004a 0x26040318b190e6e 0x2dc57780850dbe 0x190c02d81b316da) (w 0x1f24401860d1506 0x94208839b0f26 0x289400184ff0a9e 0x9602580350a9e)) (q (w 0xd4012826b1745 0x10c01783ce804b 0x46401c805d0152 0xf403f83d4805f) (w 0x344017404b81a2 0x9601a802517fa 0x5a017c0db160d 0xcfc032875705b6))) (q (q (w 0xca00bc00300ba 0x68c23a4035819a 0xcd40c482670772 0xd60128035004a) (w 0x5c401878b00cd 0x1ad200bc4ff0312 0xc30686b904ee 0x88c4e4802080b3)) (q (w 0x150a00bc54f002e 0x18cc28d80610f46 0x16e19a86af0212 0x27243c98145108d) (w 0x4542a7801700b6 0xbc01a84ff0312 0x5e012808f004a 0x200c00dc01b0111)))) (q (q (q (w 0x4441d8138804b 0x7c00b8803004a 0x242008c0171006 0x6a200dc0b30036) (w 0xa4440940258486 0x9c00d4025804a 0x9e02e80888037 0x20240f34025804a)) (q (w 0x9c012801f0f16 0x4600b80110036 0x2cc085826b10ad 0x4600b8011004e) (w 0x9ec40988090d79 0x6e4b880270216 0x9659e80d10159 0x2ffc3ce401b8036))) (q (q (w 0x6c013c0030736 0x4600b8011002a 0x17415a8bf105e5 0x148c05c84970d92) (w 0x322008c0170022 0xaa402040178222 0xa34034824e8037 0xa1c026828100de)) (q (w 0x4401c80c30236 0x41c017c00305b6 0x36c00788371076 0xac06e400f9432) (w 0xd600882cd0236 0x3e019800f160d 0x15c03d86a505a9 0x2ec423805f0f42)))))) (q (q (q (q (q (w 0x37c008803f107e 0xc015833305b6 0xce583800f1432 0x15e01e81110091) (w 0x11d404c8a6302c5 0x8ac0378545040e 0x29c08f82870d62 0xf417e811100aa)) (q (w 0x1625886af000a 0x142c0c3866301ed 0x1004072873d0ada 0x20ec05b8005108e) (w 0x4441f83650f92 0x1613380390006 0x15635a886b0d71 0x2adc0d585350489))) (q (q (w 0x15400185510a96 0x14c002822703fa 0x1f241b288030b62 0x4441d8793107e) (w 0x3c0198a190006 0x20fc05d8846800b 0x36c002400f8006 0x2d4c3684005960e)) (q (w 0x14c05b86e7010a 0x12ec1cd80351006 0x2ac43cc87931076 0x153c3058185033e) (w 0x13fc008883f0f92 0x145fe8003000a 0xcc3a280048067 0xf4c05582d08067)))) (q (q (q (w 0xe44272806f015e 0xee42b48475071e 0x1abc05b81890dfe 0xcd4007805f0212) (w 0xe6c13380350042 0x12ec3c98115007e 0x13fc3cc86b50c86 0x2ff4001854f0022)) (q (w 0x1600280331432 0x66c23a802f0069 0x33c24e802b045a 0xbe401800f8d92) (w 0xf4019c06d01f5 0x11042d181b10aee 0xd628884b10322 0x20da01ec83b0d79))) (q (q (w 0xd4422803d000e 0xac01786c90166 0x286400288471006 0x1450c802e800f) (w 0x3fc35f8022806b 0x20dc2008ad7157e 0x1334444883f0f92 0x2864011c0030022)) (q (w 0x1d2200fc005003e 0x1ae4323864d09a2 0xdac09f840103ce 0x200c406878b1012) (w 0x13344448005003e 0xc01a8011000e 0x289426880d4803f 0x13dc40485b106c2))))) (q (q (q (q (w 0x44007880d0802 0x13a007c02f0006 0x11416d863906da 0x4fa017c0031006) (w 0xcfc31c836d0c9e 0xd6364802b05b6 0xf5c0ca821f0085 0x105c23a82cb0d02)) (q (w 0x1694243849d06f2 0xcd40f885690b46 0x1adc3218485100a 0x13dc20086b90a8e) (w 0xdac01a85b1101a 0x1b2400781970022 0x1c00f8003005e 0x11d40094007800a))) (q (q (w 0x1b0c3308689093a 0x63c13380390d92 0x88c1338021001f 0x7e00286c9000e) (w 0xc30682c910ad 0x1542a383630166 0x1f2402986c9003e 0x4441f884706ca)) (q (w 0x7e50c8007000a 0x3a017c1010f9d 0x49a007c6c904ce 0x21ac4784035973a) (w 0x16a429484bb01e6 0x151c364802f0166 0x121c007805509a2 0x1f2400280230e0e)))) (q (q (q (w 0x2224003883f0802 0xc008801f099a 0x14007809a803f 0x7c4ea80070446) (w 0xb0c010401f800e 0x1e72010c2230d92 0x3c00985331492 0xc1cd86c904ce)) (q (w 0x151c02c400f8042 0x65c28c812b0b46 0xc41b81ff0d92 0x16f43488a548027) (w 0x20dc0ff8013108e 0x6040018011107e 0x14ca009c00f0d92 0x6f44e586c90302))) (q (q (w 0x1c002800f0026 0xf3c0904005803e 0x36403f86a5132e 0x34404b80ad061a) (w 0x140738007800a 0x3c19d8006801f 0x2052003c027000a 0x11c38982b1059e)) (q (w 0x12c01c8267050e 0x1413d80110232 0x4e06c8004801f 0x3c00986bd1025) (w 0x25c413d88090f8a 0x140478007000a 0x3e00d8002800f 0x2a0a003c027000d))))))) (q (q (q (q (q (w 0x1f443b48ba310d6 0x2cf404b806b132e 0x4406c802501a2 0x1c17b832d021e) (w 0x23c0024011800a 0x5400340118022 0x34002c011000a 0x52c50c8030800f)) (q (w 0x127c0458040801b 0x30402881230d0a 0x33c061811b04e2 0x46001802b0072) (w 0x62009c0050849 0x560098a2b1076 0x24a00cc005038d 0x4400c8a2b02e2))) (q (q (w 0x141d486cb002a 0x3943638a548023 0xf3c2d5812f0372 0x15c1eb804d0092) (w 0x30c014811b04e2 0x11c4305803f0072 0x14001802b0216 0x2cdc00080fa802b)) (q (w 0x144409784410aee 0xfc35784b103a2 0x6600180050216 0x151c00c81470371) (w 0x20e41b586b91696 0x5401584bb10ca 0x42c15284710c16 0xca00cc0050006)))) (q (q (q (w 0x11042bb846b0002 0x12c40e88511025e 0xac085803f0d5e 0x100410640018006) (w 0x20ec5a580010372 0x64515819109a6 0x182c25d8007002a 0x4408582a508e2)) (q (w 0x600280030752 0x34a00ac6af0069 0x5e01c8017000a 0xf5c00b836b11e1) (w 0x6e40f880e50ae2 0x20e44038053002a 0x182c01f84bb10ca 0x14001810b08e2))) (q (q (w 0x115459c8490802f 0x7c407287070ae6 0x14c00a81b90802 0x28ac5e187931006) (w 0x182c0008345002e 0x42c01f82a508e2 0xc00383a90022 0x6002800d000a)) (q (w 0x10a424f400781b2 0x104007808b049e 0x9c4067868508c6 0xc01580390186) (w 0x400e80f917fa 0x1436580070296 0x140038075038e 0x3e025803a801b))))) (q (q (q (w 0x21940a58c0f022d 0x3c00e800700ea 0x3e00280010056 0x2a2008c0050259) (w 0x4402e802d01d2 0x1400380750002 0x1a5405e8036802b 0x2944e984010bd2)) (q (w 0x2764004889313c2 0x7f40fc89eb0e1e 0x141c00a8215044e 0x340088bff0c1a) (w 0x2c3cd83a90002 0x1d4432814b001e 0x60028003000e 0xe00982b901b6))) (w 0x1808f0001 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  intro h14 h28 h29 h56 h58 h60 h62 h63 h64 h74 h93 h94 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3980,(R u1 Z5 1),(R u1 Z5 1)⟩,Z928,Z1773,Z2646⟩,⟨⟨(R u7 Z306 7),Z4084,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1124 u94 94),(R u101 (R u71 Z1997 71) 101),(R u120 Z2904 120)⟩,⟨Z522,Z1288,Z2236,Z3449⟩,⟨Z790,(R u29 Z1564 29),(R Z2434 u127 127),Z3868⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4002,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z969,Z1845,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z341 7),Z4108,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),Z2064,(R u121 Z2941 121)⟩,⟨(R u74 Z574 74),Z1388,Z2264,Z3525⟩,⟨(R Z833 u145 145),Z1614,Z2483,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4023,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,(R u101 Z1889 101),Z2748⟩,⟨⟨(R u1 Z405 1),Z4140,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1209,(R (R (R Z2140 u10 10) u58 58) u170 170),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u7 Z707 7),(R Z1444 u124 124),(R u101 Z2313 101),Z3651⟩,⟨Z877,Z1657,(R u121 Z2525 121),Z3930⟩⟩,⟨⟨⟨Z185,Z4044,Z185,Z185⟩,Z1050,(R u37 Z1915 37),Z2806⟩,⟨(R u74 Z482 74),Z1229,Z2220,Z3359⟩,⟨(R u71 Z751 71),(R u62 (R u29 Z1507 29) 62),(R Z2376 u126 126),Z3754⟩,⟨Z903,Z1729,(R Z2591 u122 122),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3985,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,Z1799,Z2651⟩,⟨⟨(R u71 Z320 71),Z4088,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1129,Z2022,(R u120 Z2909 120)⟩,⟨Z529,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u60 Z2240 60),Z3475⟩,⟨Z796,(R u63 (R u29 Z1569 29) 63),Z2444,(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,Z974,Z1857,Z2689⟩,⟨⟨(R Z360 u136 136),Z4116,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1174 71),(R u57 Z2076 57),(R (R u121 Z2945 121) u122 122)⟩,⟨Z579,Z1392,(R Z2273 u124 124),Z3550⟩,⟨(R u65 Z849 65),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2487,Z3918⟩⟩,⟨⟨⟨Z156,Z4027,Z156,Z156⟩,Z1014,(R u101 Z1896 101),(R u62 Z2770 62)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4148,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u120 Z1215 120),(R u74 Z2161 74),(R u120 Z3310 120)⟩,⟨(R u7 Z716 7),(R u29 Z1449 29),Z2330,Z3666⟩,⟨Z882,(R u37 (R u1 Z1672 1) 37),Z2547,Z3942⟩⟩,⟨⟨⟨Z189,Z4067,Z189,Z189⟩,(R (R Z1075 u69 69) u93 93),(R u101 Z1936 101),(R Z2829 u56 56)⟩,⟨(R u74 Z486 74),(R u57 Z1244 57),Z2224,Z3385⟩,⟨Z765,(R u62 Z1515 62),Z2382,Z3767⟩,⟨Z907,Z1737,Z2610,(R Z3963 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,Z1818,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z328 71),Z4092,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1145 7),(R Z2035 u56 56),(R u57 Z2927 57)⟩,⟨Z540,Z1355,Z2250,Z3498⟩,⟨Z800,Z1585,(R (R Z2460 u64 64) u176 176),Z3902⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4010,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z992 u28 28) u148 148),Z1868,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z366 71),Z4120,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1184,(R u121 Z2093 121),(R (R (R Z3155 u93 93) u126 126) u127 127)⟩,⟨Z599,Z1423,(R u37 Z2281 37),Z3633⟩,⟨Z859,Z1641,(R u57 Z2497 57),Z3922⟩⟩,⟨⟨⟨Z160,Z4036,Z160,Z160⟩,Z1020,(R u101 (R Z1904 u69 69) 101),(R u120 Z2780 120)⟩,⟨(R u74 Z472 74),(R u120 Z1221 120),(R (R Z2191 u59 59) u171 171),Z3319⟩,⟨(R u7 Z725 7),(R (R (R u29 Z1470 29) u61 61) u157 157),(R u62 Z2343 62),Z3696⟩,⟨Z891,(R u101 (R u65 Z1698 65) 101),Z2560,Z3947⟩⟩,⟨⟨⟨Z290,Z4071,Z290,Z290⟩,Z1087,(R u101 Z1940 101),(R Z2858 u127 127)⟩,⟨Z496,(R u57 Z1251 57),Z2228,Z3424⟩,⟨Z777,(R u29 Z1555 29),(R u63 Z2394 63),Z3820⟩,⟨Z911,Z1753,(R (R Z2618 u59 59) u179 179),(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3993,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z958,(R Z1841 u164 164),(R u120 Z2674 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4104,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1151 u151 151),Z2055,(R u121 Z2936 121)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2256,Z3505⟩,⟨Z804,(R (R Z1605 u93 93) u127 127),Z2470,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4019,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z997,(R u37 Z1880 37),(R u37 Z2719 37)⟩,⟨⟨Z387,Z4132,Z387,Z387⟩,Z1196,(R u121 Z2106 121),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u74 Z683 74),Z1431,(R (R Z2299 u61 61) u173 173),Z3644⟩,⟨Z869,(R Z1653 u94 94),Z2511,Z3926⟩⟩,⟨⟨⟨Z181,Z4040,Z181,Z181⟩,(R u29 Z1025 29),(R u37 Z1908 37),(R u120 Z2792 120)⟩,⟨(R u74 Z478 74),Z1225,Z2214,Z3324⟩,⟨(R u71 Z740 71),(R u29 Z1501 29),Z2359,Z3745⟩,⟨Z897,Z1724,(R (R Z2567 u58 58) u178 178),Z3951⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4079,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1097 u150 150),(R u37 (R u7 Z1971 7) 37),(R u120 Z2898 120)⟩,⟨Z503,(R u121 Z1270 121),Z2232,Z3441⟩,⟨(R Z782 u14 14),Z1559,Z2412,Z3824⟩,⟨Z921,Z1760,Z2642,(R Z3972 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3981,(R u1 Z15 1),(R u1 Z15 1)⟩,Z932,Z1787,Z2647⟩,⟨⟨(R u7 Z312 7),Z4085,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1126 u94 94),(R u101 (R u71 Z1999 71) 101),(R u120 Z2906 120)⟩,⟨Z523,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u60 Z2237 60),Z3469⟩,⟨Z791,(R u29 Z1565 29),Z2435,Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4003,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,Z1846,Z2683⟩,⟨⟨(R u7 Z342 7),Z4109,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1169 71),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨(R u74 Z575 74),Z1389,Z2267,Z3545⟩,⟨(R u65 Z840 65),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2484,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4024,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1005,(R u101 Z1891 101),Z2753⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4141,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1210,(R (R (R Z2141 u10 10) u58 58) u170 170),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u7 Z710 7),(R Z1445 u124 124),(R u101 Z2316 101),Z3661⟩,⟨Z879,(R Z1658 u94 94),(R u121 Z2529 121),(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z186,Z4045,Z186,Z186⟩,Z1056,(R u101 Z1932 101),(R u63 Z2817 63)⟩,⟨(R u74 Z483 74),Z1235,Z2221,Z3372⟩,⟨Z754,(R u62 (R u29 Z1509 29) 62),(R Z2378 u126 126),Z3755⟩,⟨Z904,Z1732,(R Z2592 u122 122),(R Z3960 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,Z1813,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z321 71),Z4089,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),Z2026,(R u120 Z2910 120)⟩,⟨Z531,(R u74 Z1328 74),Z2241,Z3488⟩,⟨Z797,(R u63 Z1571 63),Z2450,Z3899⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4007,(R u65 Z68 65),(R u65 Z68 65)⟩,Z976,Z1861,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z362 71),Z4117,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1175 71),(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨Z581,Z1393,(R Z2275 u124 124),Z3551⟩,⟨(R u65 Z853 65),Z1637,Z2488,Z3919⟩⟩,⟨⟨⟨Z157,Z4028,Z157,Z157⟩,Z1017,(R u101 Z1898 101),(R u62 Z2771 62)⟩,⟨⟨(R u74 Z467 74),Z4153,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u120 Z1217 120),(R Z2164 u122 122),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨(R u7 Z720 7),(R u29 Z1450 29),(R u62 Z2332 62),Z3668⟩,⟨Z884,(R u37 (R u1 Z1677 1) 37),Z2548,Z3943⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4068,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1076,(R u101 Z1937 101),(R u120 Z2833 120)⟩,⟨(R u74 Z488 74),(R u57 Z1245 57),Z2225,Z3386⟩,⟨Z768,(R u62 Z1518 62),(R u63 Z2385 63),Z3774⟩,⟨Z908,Z1749,Z2613,(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,Z1819,(R u60 Z2662 60)⟩,⟨⟨(R u71 Z330 71),Z4093,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),(R u120 Z2049 120),(R u57 Z2928 57)⟩,⟨Z541,Z1358,Z2251,Z3500⟩,⟨Z801,(R (R Z1601 u93 93) u127 127),(R (R Z2461 u64 64) u176 176),Z3903⟩⟩,⟨⟨⟨Z88,Z4011,Z88,Z88⟩,(R (R Z994 u28 28) u148 148),Z1869,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z367 71),Z4121,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1187,(R u121 Z2096 121),(R u62 Z3178 62)⟩,⟨(R u29 Z618 29),Z1425,(R u37 Z2285 37),Z3635⟩,⟨Z864,Z1642,(R u57 Z2499 57),Z3923⟩⟩,⟨⟨⟨Z161,Z4037,Z161,Z161⟩,Z1021,Z1905,(R u120 Z2783 120)⟩,⟨(R u74 Z473 74),Z1222,(R (R Z2193 u59 59) u171 171),Z3320⟩,⟨(R Z728 u143 143),(R (R (R u29 Z1471 29) u61 61) u157 157),(R u62 Z2346 62),Z3701⟩,⟨Z892,(R u101 (R u65 Z1703 65) 101),(R (R Z2562 u58 58) u178 178),Z3948⟩⟩,⟨⟨⟨Z293,Z4072,Z293,Z293⟩,Z1089,(R u101 Z1941 101),(R u120 Z2887 120)⟩,⟨Z497,(R u57 (R u29 Z1253 29) 57),(R u60 Z2229 60),Z3425⟩,⟨Z778,(R u29 Z1556 29),(R u63 Z2401 63),Z3821⟩,⟨Z917,Z1754,(R (R Z2619 u59 59) u179 179),(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3994,(R u1 Z38 1),(R u1 Z38 1)⟩,Z961,(R Z1842 u164 164),Z2676⟩,⟨⟨Z334,Z4105,Z334,Z334⟩,(R u71 Z1158 71),(R u120 Z2056 120),(R u121 Z2937 121)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2258,Z3506⟩,⟨Z811,Z1606,Z2475,Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4020,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z999,(R u37 Z1883 37),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z398 1),Z4133,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1199,Z2117,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨(R u74 Z689 74),Z1432,(R u101 Z2304 101),Z3645⟩,⟨Z873,(R Z1654 u94 94),(R u121 Z2516 121),Z3927⟩⟩,⟨⟨⟨Z182,Z4041,Z182,Z182⟩,(R u29 Z1028 29),(R u37 Z1910 37),(R u120 Z2795 120)⟩,⟨(R u74 Z479 74),(R u120 Z1226 120),Z2217,Z3325⟩,⟨(R u71 Z745 71),(R u29 Z1502 29),Z2366,Z3746⟩,⟨Z899,Z1726,(R Z2588 u122 122),Z3952⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4080,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1098 u150 150),(R u37 (R u7 Z1973 7) 37),(R u120 Z2900 120)⟩,⟨Z514,(R u121 Z1271 121),(R u60 Z2233 60),Z3443⟩,⟨Z785,(R u63 Z1560 63),Z2415,Z3825⟩,⟨Z922,Z1761,Z2643,(R Z3973 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z938,Z1788,(R u60 Z2649 60)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4086,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1127 u94 94),(R u101 (R u71 Z2000 71) 101),(R u120 Z2907 120)⟩,⟨Z525,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2238,Z3470⟩,⟨Z794,(R u63 (R u29 Z1566 29) 63),Z2437,Z3896⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4004,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,Z1848,(R u120 Z2685 120)⟩,⟨⟨(R u7 Z343 7),Z4114,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1171 71),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨(R u74 Z576 74),Z1390,(R Z2270 u124 124),Z3546⟩,⟨(R u65 Z843 65),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2485,Z3914⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,Z1008,(R u101 Z1892 101),(R u62 Z2758 62)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4142,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u120 Z1212 120),(R (R (R Z2143 u10 10) u58 58) u170 170),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u7 Z713 7),(R Z1446 u124 124),(R u101 Z2322 101),Z3663⟩,⟨Z880,Z1659,Z2537,Z3940⟩⟩,⟨⟨⟨Z187,Z4065,Z187,Z187⟩,(R (R Z1070 u69 69) u93 93),(R u101 Z1933 101),(R u63 Z2821 63)⟩,⟨(R u74 Z484 74),(R u57 Z1239 57),Z2222,Z3382⟩,⟨Z758,Z1511,(R Z2380 u126 126),Z3756⟩,⟨Z905,Z1734,(R Z2593 u122 122),(R Z3961 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3987,(R u65 Z23 65),(R u65 Z23 65)⟩,Z947,Z1814,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z322 71),Z4090,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),Z2029,(R u120 Z2911 120)⟩,⟨Z535,(R (R Z1336 u94 94) u122 122),(R u60 Z2242 60),Z3495⟩,⟨Z798,(R u63 Z1572 63),(R (R Z2456 u64 64) u176 176),Z3900⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4008,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z977,Z1865,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z364 71),Z4118,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1182,(R u57 Z2083 57),(R u121 Z3040 121)⟩,⟨(R u74 Z583 74),Z1421,Z2276,Z3613⟩,⟨(R u65 Z854 65),Z1638,(R u57 Z2490 57),Z3920⟩⟩,⟨⟨⟨Z158,Z4029,Z158,Z158⟩,Z1018,(R u101 Z1899 101),(R u62 Z2773 62)⟩,⟨(R u74 Z469 74),Z1219,Z2170,Z3317⟩,⟨(R u7 Z722 7),(R u29 Z1452 29),(R u62 Z2335 62),Z3670⟩,⟨Z885,(R u37 (R u1 Z1678 1) 37),Z2551,Z3945⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4069,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1081,(R u101 Z1938 101),(R u120 Z2836 120)⟩,⟨(R u74 Z490 74),(R u57 (R u29 Z1248 29) 57),(R u60 Z2226 60),Z3388⟩,⟨Z775,Z1553,(R u63 Z2388 63),Z3810⟩,⟨Z909,Z1750,(R (R Z2615 u59 59) u179 179),(R Z3966 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,Z1831,Z2663⟩,⟨⟨(R u71 Z331 71),Z4094,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),(R u120 Z2051 120),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z546,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2253,Z3501⟩,⟨Z802,(R (R Z1602 u93 93) u127 127),Z2463,Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4012,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z995 u28 28) u148 148),Z1870,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z369 71),Z4122,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1193,(R u121 Z2100 121),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R Z621 u5 5) u14 14),Z1426,(R u37 Z2291 37),Z3639⟩,⟨Z865,Z1651,(R u57 Z2503 57),Z3924⟩⟩,⟨⟨⟨Z164,Z4038,Z164,Z164⟩,Z1022,(R u37 Z1906 37),Z2786⟩,⟨(R u74 Z476 74),(R u120 Z1223 120),(R (R Z2194 u59 59) u171 171),Z3321⟩,⟨(R u71 Z736 71),(R (R (R u29 Z1472 29) u61 61) u157 157),(R Z2351 u14 14),Z3706⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),(R (R Z2563 u58 58) u178 178),Z3949⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4073,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1091,Z1958,(R u120 Z2895 120)⟩,⟨Z499,(R u57 (R u29 Z1254 29) 57),Z2230,Z3427⟩,⟨(R Z779 u14 14),(R u63 (R u29 Z1557 29) 63),Z2404,Z3822⟩,⟨Z918,Z1755,(R (R Z2620 u59 59) u179 179),(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3999,(R u1 Z39 1),(R u1 Z39 1)⟩,Z964,(R Z1843 u164 164),Z2677⟩,⟨⟨(R u7 Z339 7),Z4106,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1161 71),(R u120 Z2057 120),(R u121 Z2938 121)⟩,⟨(R (R Z571 u28 28) u140 140),Z1378,Z2260,Z3519⟩,⟨(R u1 Z814 1),Z1608,Z2479,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4021,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,(R u37 Z1885 37),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z401 1),Z4134,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1205 u56 56),Z2122,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u74 Z696 74),Z1434,(R u101 Z2307 101),Z3647⟩,⟨Z875,(R Z1655 u94 94),(R u121 Z2519 121),Z3928⟩⟩,⟨⟨⟨Z183,Z4042,Z183,Z183⟩,(R u29 Z1034 29),(R u37 Z1911 37),Z2798⟩,⟨(R u74 Z480 74),(R u120 Z1227 120),Z2218,Z3327⟩,⟨(R u71 Z748 71),(R u62 (R u29 Z1504 29) 62),Z2368,Z3752⟩,⟨Z901,Z1727,(R Z2589 u122 122),Z3953⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4082,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1106,(R u37 (R u7 Z1974 7) 37),(R u120 Z2902 120)⟩,⟨Z515,(R u121 Z1276 121),Z2234,Z3445⟩,⟨Z787,(R u63 Z1562 63),Z2421,Z3854⟩,⟨Z924,Z1763,Z2644,(R Z3974 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,Z940,Z1791,Z2650⟩,⟨⟨(R u71 Z319 71),Z4087,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1128 u94 94),Z2011,(R u120 Z2908 120)⟩,⟨Z526,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u60 Z2239 60),Z3472⟩,⟨Z795,(R u63 (R u29 Z1568 29) 63),Z2439,(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4005,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z973,Z1853,(R u120 Z2686 120)⟩,⟨⟨(R u7 Z344 7),Z4115,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1172 71),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨Z577,Z1391,(R Z2272 u124 124),Z3548⟩,⟨(R u65 Z845 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2486,Z3916⟩⟩,⟨⟨⟨Z155,Z4026,Z155,Z155⟩,Z1009,(R u101 Z1895 101),(R u62 Z2762 62)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4147,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1213,(R u74 Z2158 74),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨(R u7 Z714 7),(R u29 Z1448 29),Z2329,Z3665⟩,⟨Z881,(R u37 (R u1 Z1666 1) 37),Z2541,Z3941⟩⟩,⟨⟨⟨Z188,Z4066,Z188,Z188⟩,(R (R Z1073 u69 69) u93 93),(R u101 Z1935 101),(R u63 Z2824 63)⟩,⟨(R u74 Z485 74),(R u57 (R u29 Z1242 29) 57),Z2223,Z3384⟩,⟨Z764,(R u62 Z1513 62),(R Z2381 u126 126),Z3757⟩,⟨Z906,Z1735,Z2594,(R Z3962 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,Z1817,Z2657⟩,⟨⟨(R u71 Z327 71),Z4091,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),(R Z2034 u56 56),(R u57 Z2926 57)⟩,⟨Z538,Z1341,(R u60 Z2243 60),Z3496⟩,⟨Z799,Z1584,(R (R Z2458 u64 64) u176 176),Z3901⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4009,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z980,Z1867,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z365 71),Z4119,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1183,Z2086,(R u121 Z3041 121)⟩,⟨Z597,Z1422,(R u37 Z2278 37),Z3632⟩,⟨(R u65 Z856 65),Z1639,(R u57 Z2493 57),Z3921⟩⟩,⟨⟨⟨Z159,Z4035,Z159,Z159⟩,Z1019,(R u101 Z1901 101),(R Z2776 u56 56)⟩,⟨(R u74 Z470 74),Z1220,Z2188,Z3318⟩,⟨(R u7 Z723 7),(R (R (R u29 Z1469 29) u61 61) u157 157),(R u62 Z2341 62),Z3689⟩,⟨Z889,(R u101 (R u65 Z1692 65) 101),Z2553,Z3946⟩⟩,⟨⟨⟨Z287,Z4070,Z287,Z287⟩,Z1083,(R u101 Z1939 101),(R u120 Z2839 120)⟩,⟨Z493,(R u57 Z1250 57),Z2227,Z3390⟩,⟨Z776,(R u29 Z1554 29),(R u63 Z2392 63),Z3816⟩,⟨Z910,Z1752,(R (R Z2616 u59 59) u179 179),(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3992,(R u65 Z33 65),(R u65 Z33 65)⟩,Z956,(R Z1839 u164 164),(R u60 Z2667 60)⟩,⟨⟨(R u71 Z332 71),Z4103,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),(R u120 Z2054 120),(R u121 Z2935 121)⟩,⟨Z551,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2254,Z3503⟩,⟨Z803,(R (R Z1603 u93 93) u127 127),Z2464,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4017,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1876 37),(R u37 Z2716 37)⟩,⟨⟨Z386,Z4123,Z386,Z386⟩,Z1194,(R u121 Z2102 121),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R Z651 u69 69) u93 93),Z1428,(R u37 Z2294 37),Z3641⟩,⟨Z868,Z1652,(R u57 Z2506 57),Z3925⟩⟩,⟨⟨⟨Z179,Z4039,Z179,Z179⟩,Z1023,(R u37 Z1907 37),(R u120 Z2791 120)⟩,⟨(R u74 Z477 74),(R u120 Z1224 120),(R (R Z2195 u59 59) u171 171),Z3322⟩,⟨(R u71 Z739 71),(R (R (R u29 Z1473 29) u61 61) u157 157),Z2356,Z3742⟩,⟨Z895,Z1712,(R (R Z2565 u58 58) u178 178),Z3950⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4074,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1094,(R u37 (R u7 Z1962 7) 37),(R u120 Z2896 120)⟩,⟨Z500,(R u121 Z1265 121),(R u60 Z2231 60),Z3430⟩,⟨(R Z780 u14 14),Z1558,Z2409,Z3823⟩,⟨Z919,Z1758,Z2641,(R Z3971 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4000,(R u1 Z45 1),(R u1 Z45 1)⟩,Z966,(R Z1844 u164 164),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z340 7),Z4107,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),Z2059,(R u121 Z2940 121)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1385,Z2262,Z3524⟩,⟨(R u1 Z823 1),Z1609,Z2482,Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4022,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101)⟩,⟨⟨(R u1 Z402 1),Z4135,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1206 u56 56),(R (R Z2138 u58 58) u170 170),(R u63 Z3231 63)⟩,⟨(R Z702 u94 94),Z1437,(R u101 Z2310 101),Z3649⟩,⟨Z876,(R Z1656 u94 94),(R u121 Z2523 121),Z3929⟩⟩,⟨⟨⟨Z184,Z4043,Z184,Z184⟩,(R Z1046 u5 5),(R u37 Z1913 37),(R Z2804 u126 126)⟩,⟨(R u74 Z481 74),(R u120 Z1228 120),Z2219,Z3328⟩,⟨(R u71 Z749 71),(R u29 Z1505 29),Z2370,Z3753⟩,⟨Z902,Z1728,Z2590,Z3954⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4083,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1123 u94 94),(R u101 (R u71 Z1988 71) 101),(R u120 Z2903 120)⟩,⟨Z519,(R u121 Z1277 121),(R u60 Z2235 60),Z3446⟩,⟨Z788,(R u63 Z1563 63),(R Z2432 u127 127),Z3866⟩,⟨Z926,Z1765,Z2645,(R Z3975 u14 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
