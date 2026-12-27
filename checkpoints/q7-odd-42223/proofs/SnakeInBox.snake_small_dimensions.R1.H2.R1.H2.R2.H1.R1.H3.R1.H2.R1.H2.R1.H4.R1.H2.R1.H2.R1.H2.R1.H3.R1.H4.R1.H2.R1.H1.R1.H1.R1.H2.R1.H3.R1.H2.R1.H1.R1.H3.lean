import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2445874 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 1576312102422429726) (lf 10201194520)) (node (lf 1204243) (lf 9224227823600260169882) (lf 15906726059) (lf 126456051843126)) (node (lf 50031738724379) (lf 8486466157489704943750) (lf 17114816747) (lf 50031738724379)) (node (lf 125905692598437) (lf 1531274456545771540) (lf 3244363) (lf 125905692598437))) (node (node (lf 13221568645) (lf 1387137825643986964) (lf 123709958095064) (lf 126454307012636)) (node (lf 46732801187861) (lf 12685058205) (lf 17114718439) (lf 1835075)) (node (lf 121506572230797) (lf 876623) (lf 1148553160883421374) (lf 121506572230797)) (node (lf 100617059377319) (lf 1540278906820018198) (lf 3342691) (lf 100617059377319))) (node (node (lf 13745036271621) (lf 34638307581975) (lf 7315693637) (lf 98967589650476)) (node (lf 117110136283269) (lf 9371806279240076607646) (lf 811091) (lf 14362001487)) (node (lf 10671579287) (lf 15906513101) (lf 3408153) (lf 10671579287)) (node (lf 1400875) (lf 119311307448473) (lf 3539325) (lf 1400875))) (node (node (lf 918828891648401540) (lf 101717107875993) (lf 1108016365720846534) (lf 12080242740)) (node (lf 118209782210711) (lf 55531042054213) (lf 1859763) (lf 17047404630)) (node (lf 12013838499) (lf 123709085524113) (lf 3522869) (lf 12013838499)) (node (lf 130304812884109) (lf 6241869909) (lf 14228185172) (lf 130304812884109)))) (node (node (node (lf 1204359) (lf 12282405043) (lf 140202833862871) (lf 125354526933016)) (node (lf 10134659219) (lf 4094124085) (lf 7315742765) (lf 13893058618)) (node (lf 120407194837147) (lf 114912455614661) (lf 16846119099) (lf 120407194837147)) (node (lf 125905692565637) (lf 117112149942421) (lf 3424597) (lf 125905692565637))) (node (node (lf 11074183301) (lf 103915996995749) (lf 7181475939) (lf 102265856147496)) (node (lf 117108257235091) (lf 34638576148527) (lf 140203773485231) (lf 15436636262)) (node (lf 121508719730837) (lf 1794253) (lf 3326211) (lf 121508719730837)) (node (lf 6715398561535624495238) (lf 9076798002144061571270) (lf 3482023) (lf 6715398561535624495238))) (node (node (lf 110512261111941) (lf 1396149973036613654) (lf 1099008066820260036) (lf 11543371820)) (node (lf 1237015) (lf 1556664) (lf 2056437) (lf 15301640271)) (node (lf 14966579351) (lf 15906480269) (lf 3277083) (lf 14966579351)) (node (lf 102816082665643) (lf 1794139) (lf 11274616839) (lf 102816082665643))) (node (node (lf 647215) (lf 12416524441) (lf 1108016365720617126) (lf 15033860148)) (node (lf 7896026205551489900678) (lf 125908377215173) (lf 16443547829) (lf 126459138850916)) (node (lf 1351717) (lf 5839167571) (lf 3506487) (lf 1351717)) (node (lf 1062952877763674252) (lf 123709890978005) (lf 1835143) (lf 1062952877763674252)))) (node (node (node (lf 1597603) (lf 12550856883) (lf 140202699612319) (lf 94568469331996)) (node (lf 1220629) (lf 4094074925) (lf 15906726061) (lf 125356808634426)) (node (lf 120407194820755) (lf 972891882211819716) (lf 140204578824415) (lf 120407194820755)) (node (lf 56628540153895) (lf 8117540287063797563540) (lf 3408215) (lf 56628540153895))) (node (node (lf 188423) (lf 134702859460773) (lf 106993846205060452603936802) (lf 11274936360)) (node (lf 86321931657349) (lf 12819325103) (lf 15973843152) (lf 116561655005256)) (node (lf 990895282651873428) (lf 1794243) (lf 3547567) (lf 990895282651873428)) (node (lf 92919941079177) (lf 9076798001593970114710) (lf 3252619) (lf 92919941079177))) (node (node (lf 110512261243017) (lf 9076653869361651925158) (lf 9003074083391570215076) (lf 15033794604)) (node (lf 47830836387863) (lf 680003) (lf 2056439) (lf 117661971955796)) (node (lf 18143888220177) (lf 1712335) (lf 3211559) (lf 18143888220177)) (node (lf 1053937981860438178) (lf 14832853203) (lf 12214919222) (lf 1053937981860438178))) (node (node (lf 1433759) (lf 94905178124558541550665754) (lf 843817) (lf 102266795671606)) (node (lf 1261025489527685128) (lf 125908377182341) (lf 17114783959) (lf 1261025489527685128)) (node (lf 29140078338053) (lf 5839151123) (lf 3440955) (lf 29140078338053)) (node (lf 12819226795) (lf 123709890928797) (lf 2080775) (lf 12819226795)))) (node (node (node (lf 4630618117) (lf 12550824083) (lf 123710025212121) (lf 13892812828)) (node (lf 46731190542357) (lf 12685107373) (lf 1067481769849749676) (lf 1597519)) (node (lf 981886983952621714) (lf 972891882211819656) (lf 1148555360443678942) (lf 981886983952621714)) (node (lf 88859811084653856798556166) (lf 9003002018649834291348) (lf 3211615) (lf 88859811084653856798556166))) (node (node (lf 1237127) (lf 9002857885867424759956) (lf 15772475619) (lf 15033761832)) (node (lf 117110136316053) (lf 12819292319) (lf 1949904) (lf 126457259802696)) (node (lf 2080595991) (lf 6241755205) (lf 3244303) (lf 2080595991)) (node (lf 101166412513444) (lf 123709622509769) (lf 3375485) (lf 101166412513444))) (node (node (lf 95117487743109) (lf 12416639157) (lf 6912794663) (lf 100067638165556)) (node (lf 118207768879251) (lf 1728707) (lf 2056419) (lf 17047388244)) (node (lf 6644129827) (lf 123709085556937) (lf 3391797) (lf 6644129827)) (node (lf 59926403964965) (lf 16846151899) (lf 13422878792) (lf 59926403964965))) (node (node (lf 9731940489) (lf 9224227824150620029098) (lf 7181459499) (lf 13893025846)) (node (lf 972878684850667656) (lf 98531217785703672605851654) (lf 16577650871) (lf 972878684850667656)) (node (lf 125905424130211) (lf 14698602707) (lf 3211591) (lf 125905424130211)) (node (lf 16040583343) (lf 1008927827197329564) (lf 98966247473176) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 3557187619) (lf 123710025195735) (lf 13892780056)) (node (lf 1543675923) (lf 1548349) (lf 16040943787) (lf 17047142454)) (node (lf 10404368998033204142098) (lf 1646665) (lf 17114816731) (lf 10404368998033204142098)) (node (lf 99517145063557) (lf 1531270608053633044) (lf 3342667) (lf 99517145063557))) (node (node (lf 10000375941) (lf 11363464594523139899412) (lf 123709958095056) (lf 17046929436)) (node (lf 46732801122309) (lf 12684992669) (lf 16040911023) (lf 1835203)) (node (lf 121508719730843) (lf 12175328519692063703106) (lf 3195139) (lf 121508719730843)) (node (lf 127005338443943) (lf 1540282755446259734) (lf 3391845) (lf 127005338443943))) (node (node (lf 40134926082057) (lf 1396149973036711974) (lf 13134568224772871192612) (lf 100067101294636)) (node (lf 6641530511650192507012) (lf 12819341497) (lf 679987) (lf 14362992726)) (node (lf 12819095707) (lf 15906480325) (lf 3490073) (lf 12819095707)) (node (lf 25841543503907) (lf 123709622395033) (lf 3383707) (lf 25841543503907))) (node (node (lf 918828892453707908) (lf 12416622761) (lf 1108016365720846502) (lf 13893009460)) (node (lf 6715326495144419672198) (lf 46734143692805) (lf 1728691) (lf 15302656100)) (node (lf 15235063971) (lf 14027399313) (lf 3359031) (lf 15235063971)) (node (lf 846771849111306380) (lf 6241820749) (lf 14362001415) (lf 846771849111306380)))) (node (node (node (lf 1335431) (lf 12550840499) (lf 123710025162911) (lf 126454038577176)) (node (lf 10403094675) (lf 4094124077) (lf 7315693613) (lf 116560715481146)) (node (lf 102814874558611) (lf 110514274869385) (lf 1007709) (lf 102814874558611)) (node (lf 125906229436549) (lf 119311307415701) (lf 3490133) (lf 125906229436549))) (node (node (lf 13221666949) (lf 103915996995733) (lf 6778806307) (lf 11274838056)) (node (lf 99516339626131) (lf 34638576148511) (lf 140203773452463) (lf 2080835)) (node (lf 121508719730829) (lf 1925325) (lf 3350935) (lf 121508719730829)) (node (lf 8486322024707295297670) (lf 8191327264458147414166) (lf 3359091) (lf 8486322024707295297670))) (node (node (lf 92919001391241) (lf 105015642742935) (lf 1099008066820260004) (lf 13892943916)) (node (lf 30238247673875) (lf 1540280) (lf 2007267) (lf 15302516836)) (node (lf 14966841503) (lf 8707854109071898083468) (lf 3178785) (lf 14966841503)) (node (lf 102815948431523) (lf 6241869851) (lf 11275395112) (lf 102815948431523))) (node (node (lf 9961593105864873607174) (lf 833265998702641304) (lf 9076870067985174806694) (lf 125356405981236)) (node (lf 1253401) (lf 117111478853765) (lf 16443416757) (lf 17047519332)) (node (lf 29140078338083) (lf 6107603027) (lf 3522871) (lf 29140078338083)) (node (lf 1062952877763625100) (lf 123709890977949) (lf 15301640199) (lf 1062952877763625100)))) (node (node (node (lf 873787397950718084) (lf 12282388643) (lf 140202699579551) (lf 102265050841116)) (node (lf 46730922074131) (lf 4094074909) (lf 15906676941) (lf 126456320278586)) (node (lf 120409073901723) (lf 7969930299079227113608) (lf 140204310388959) (lf 120409073901723)) (node (lf 30239724199971) (lf 9003002018649834406036) (lf 3424599) (lf 30239724199971))) (node (node (lf 319495) (lf 134702859460757) (lf 15504023779) (lf 13892911144)) (node (lf 99516339658901) (lf 12819325087) (lf 1949932) (lf 117661166649416)) (node (lf 990895282651873420) (lf 1925339) (lf 3195149) (lf 990895282651873420)) (node (lf 101716168335497) (lf 123709622509781) (lf 3449251) (lf 101716168335497))) (node (node (lf 6198790635083801870468) (lf 9076653869361651925142) (lf 1099008066820014244) (lf 125355869110316)) (node (lf 47832447000599) (lf 811075) (lf 2023651) (lf 15034122324)) (node (lf 1297054836638056464) (lf 1695943) (lf 3326247) (lf 1297054836638056464)) (node (lf 1053944579064430763) (lf 16846135515) (lf 12483354682) (lf 1053944579064430763))) (node (node (lf 927837191354318982) (lf 105016045559979) (lf 827465) (lf 13087719478)) (node (lf 1261025489527668744) (lf 7822338331541218279556) (lf 17114783927) (lf 1261025489527668744)) (node (lf 55528894341157) (lf 14430150867) (lf 3277119) (lf 55528894341157)) (node (lf 16040452267) (lf 123709890863261) (lf 2080903) (lf 16040452267)))) (node (node (node (lf 2483200005) (lf 1482805) (lf 123710025212113) (lf 117658213859356)) (node (lf 29138736029701) (lf 12685107357) (lf 16040943847) (lf 1695939)) (node (lf 1286173) (lf 972891882211803272) (lf 1148555360443678910) (lf 1286173)) (node (lf 96218610196643) (lf 1761367) (lf 3244383) (lf 96218610196643))) (node (node (lf 1368199) (lf 9002839869819446395028) (lf 15504007331) (lf 125355600674856)) (node (lf 99516339626117) (lf 17114325175) (lf 1933520) (lf 17047289928)) (node (lf 6375596059) (lf 5167947789) (lf 3260687) (lf 6375596059)) (node (lf 92919873962120) (lf 123709622509721) (lf 3391869) (lf 92919873962120))) (node (node (lf 95118293082253) (lf 101717107974313) (lf 131407143526599) (lf 102266661453876)) (node (lf 100615985504407) (lf 1859779) (lf 2056403) (lf 15034138710)) (node (lf 87650737709102135901454371) (lf 14027432137) (lf 3424565) (lf 87650737709102135901454371)) (node (lf 90673421238059478307602444) (lf 14967070875) (lf 1105999) (lf 90673421238059478307602444))) (node (node (lf 14026940557) (lf 9224227824150620029082) (lf 16040960235) (lf 116560447045686)) (node (lf 972878684850651272) (lf 127008023060679) (lf 2056315) (lf 972878684850651272)) (node (lf 125905692565667) (lf 14698569875) (lf 3227975) (lf 125905692565667)) (node (lf 26941189365801) (lf 995415378645057692) (lf 102264782405656) (lf 26941189365801))))) (node (node (node (node (lf 1335429) (lf 3557187603) (lf 140202833862875) (lf 116558433779736)) (node (lf 1812111379) (lf 33539064504365) (lf 9224444023324234498218) (lf 13087752250)) (node (lf 87421711769747) (lf 4899528713) (lf 17114816699) (lf 87421711769747)) (node (lf 125906229469349) (lf 1531274456545656852) (lf 3375445) (lf 125906229469349))) (node (node (lf 11074117765) (lf 1387141674136010772) (lf 123709958062288) (lf 94569274638376)) (node (lf 86321931657363) (lf 851282596235411612) (lf 17114718383) (lf 15301640259)) (node (lf 103914386137229) (lf 1695949) (lf 3227907) (lf 103914386137229)) (node (lf 127005875314855) (lf 122610110881991) (lf 3424613) (lf 127005875314855))) (node (node (lf 92918464454789) (lf 1396149973036711958) (lf 130307497681061) (lf 13087637548)) (node (lf 7822122132367603810436) (lf 12752224440) (lf 1666398938913718322) (lf 1835087)) (node (lf 14966579355) (lf 15906611405) (lf 3522841) (lf 14966579355)) (node (lf 32438747504683) (lf 977398781112287384) (lf 10201653272) (lf 32438747504683))) (node (node (lf 647185) (lf 12416622745) (lf 1071983720075411622) (lf 116560312827956)) (node (lf 7895918115861830975622) (lf 117111747322053) (lf 9224480056518695862450) (lf 15436873830)) (node (lf 11476983971) (lf 15101206673) (lf 3408183) (lf 11476983971)) (node (lf 1062952877763674276) (lf 6241820701) (lf 14362402902) (lf 1062952877763674276)))) (node (node (node (lf 1335443) (lf 12148170915) (lf 140202833862815) (lf 17046896664)) (node (lf 10403111059) (lf 4094124061) (lf 7315497005) (lf 117660227125306)) (node (lf 120407060603027) (lf 119311039013063) (lf 1007677) (lf 120407060603027)) (node (lf 8412526037914533249156) (lf 121510330671253) (lf 3539285) (lf 8412526037914533249156))) (node (node (lf 13221798021) (lf 134702591025301) (lf 7181492323) (lf 13087604776)) (node (lf 117108525670547) (lf 1432179320012783646) (lf 9372022478413690945710) (lf 2080963)) (node (lf 846763051944411276) (lf 1794255) (lf 3449251) (lf 846763051944411276)) (node (lf 1384489) (lf 9076798002144061571222) (lf 3391859) (lf 1384489))) (node (node (lf 110511187435657) (lf 135802505322647) (lf 1062975421309026468) (lf 116559775957036)) (node (lf 47830433718291) (lf 565315) (lf 2007251) (lf 2080847)) (node (lf 999903581552459926) (lf 647239) (lf 3244321) (lf 999903581552459926)) (node (lf 129205167038635) (lf 6376087579) (lf 11543830572) (lf 129205167038635))) (node (node (lf 1302673) (lf 1531963) (lf 843877) (lf 126455917625396)) (node (lf 1261025489527685140) (lf 125907571875973) (lf 134705476960436) (lf 17047535718)) (node (lf 29140078370853) (lf 5704933395) (lf 3359035) (lf 29140078370853)) (node (lf 4228243495) (lf 121510733455517) (lf 15301927012) (lf 4228243495)))) (node (node (node (lf 2483101701) (lf 12282388627) (lf 8265145767599913156766) (lf 13087506460)) (node (lf 46732801122323) (lf 4094009373) (lf 15906676909) (lf 17047175226)) (node (lf 120409073868947) (lf 936859236700815496) (lf 140204310388927) (lf 120409073868947)) (node (lf 56628540137507) (lf 9002984002601856041108) (lf 3490135) (lf 56628540137507))) (node (node (lf 581639) (lf 6936804533563976614036) (lf 15772459235) (lf 116559507521576)) (node (lf 99516071190661) (lf 17114325179) (lf 15973843152) (lf 15034024008)) (node (lf 990895282651824268) (lf 1053962173398220994) (lf 3162383) (lf 990895282651824268)) (node (lf 101716168319113) (lf 119311441764553) (lf 3187075) (lf 101716168319113))) (node (node (lf 7379382255801213173892) (lf 9076626847213796245654) (lf 1892455) (lf 126455380754476)) (node (lf 87421443301523) (lf 1614019) (lf 2023635) (lf 125358553464916)) (node (lf 2885984291) (lf 1827023) (lf 3457325) (lf 2885984291)) (node (lf 1053944579064422562) (lf 14832853147) (lf 1597575) (lf 1053944579064422562))) (node (node (lf 1187857) (lf 105015911211163) (lf 827433) (lf 109963377180726)) (node (lf 828746454143238280) (lf 8412670172895966150788) (lf 16577781975) (lf 828746454143238280)) (node (lf 95119098552483) (lf 14698586323) (lf 3350935) (lf 95119098552483)) (node (lf 12819226791) (lf 121510330736797) (lf 85772107743256) (lf 12819226791)))) (node (node (node (lf 10000343173) (lf 1387141674136125476) (lf 123709890961617) (lf 15033663516)) (node (lf 46730922074117) (lf 103916399599773) (lf 17114718443) (lf 14228676692)) (node (lf 51129237069845) (lf 647245) (lf 1148555360443547838) (lf 51129237069845)) (node (lf 100616656707747) (lf 1540282755446358086) (lf 3277151) (lf 100616656707747))) (node (node (lf 1630343) (lf 9002857885867424645268) (lf 1876069) (lf 126455112319016)) (node (lf 117108525670533) (lf 17114325167) (lf 1007699) (lf 14227767375)) (node (lf 4228112407) (lf 14027432133) (lf 3326223) (lf 4228112407)) (node (lf 101166412513416) (lf 123709622493385) (lf 3416479) (lf 101166412513416))) (node (node (lf 95118293049477) (lf 12416639145) (lf 135805726941383) (lf 13087703092)) (node (lf 118209782161559) (lf 1613893) (lf 2056371) (lf 125358687682646)) (node (lf 11208532131) (lf 15101206733) (lf 3473717) (lf 11208532131)) (node (lf 95119232770189) (lf 9224371956933029675162) (lf 1695879) (lf 95119232770189))) (node (node (lf 14026940553) (lf 9224227824150619963546) (lf 15906726115) (lf 15033876534)) (node (lf 1269787) (lf 7896134315035445444742) (lf 1007707) (lf 1269787)) (node (lf 125906229436579) (lf 1744981) (lf 3260743) (lf 125906229436579)) (node (lf 1466419) (lf 1008927826794610844) (lf 13087473688) (lf 1466419))))) (node (node (node (node (lf 1597573) (lf 3959873587) (lf 123710025195679) (lf 15033630744)) (node (lf 1812127763) (lf 33539064504349) (lf 1941613) (lf 109963645616186)) (node (lf 102815008792731) (lf 4899512329) (lf 16846250171) (lf 102815008792731)) (node (lf 125905424130181) (lf 119311307530437) (lf 3391829) (lf 125905424130181))) (node (node (lf 13221601413) (lf 101716973740181) (lf 123709823844560) (lf 100066832859176)) (node (lf 99516071190675) (lf 1564735) (lf 140203773485287) (lf 15302418532)) (node (lf 121506572181645) (lf 1679555) (lf 3252619) (lf 121506572181645)) (node (lf 127005875298467) (lf 122609976533143) (lf 3285391) (lf 127005875298467))) (node (node (lf 92919001325701) (lf 1396146124410372118) (lf 130307497435301) (lf 109962706092076)) (node (lf 7822230220957683957892) (lf 1556668) (lf 2023669) (lf 1835215)) (node (lf 12819095703) (lf 14832738445) (lf 3195163) (lf 12819095703)) (node (lf 58827831877675) (lf 1008925627771322520) (lf 10470088732) (lf 58827831877675))) (node (node (lf 647199) (lf 101716973658265) (lf 1108012517094375590) (lf 117659824472116)) (node (lf 7896026202252887867526) (lf 125907840344261) (lf 16443547861) (lf 2080992)) (node (lf 8338730055520019054755) (lf 1728595) (lf 3424567) (lf 8338730055520019054755)) (node (lf 1062944631225090188) (lf 6241755165) (lf 1835015) (lf 1062944631225090188)))) (node (node (node (lf 1597587) (lf 12148170899) (lf 140202699612375) (lf 92369446043676)) (node (lf 7748434236364146507923) (lf 33538661785629) (lf 15906726117) (lf 15033909306)) (node (lf 120409073885339) (lf 119310502125705) (lf 1711434935858593852) (lf 120409073885339)) (node (lf 1368103) (lf 9003002018649834406084) (lf 3359063) (lf 1368103))) (node (node (lf 73735) (lf 103915996881045) (lf 6913024035) (lf 109962437656616)) (node (lf 117110136283283) (lf 12819325111) (lf 16040960209) (lf 13422420040)) (node (lf 990878240020267148) (lf 1925327) (lf 3514795) (lf 990878240020267148)) (node (lf 2751782921) (lf 9076798002144061472918) (lf 3539315) (lf 2751782921))) (node (node (lf 110512261177481) (lf 7010591510958326464662) (lf 1099004218327990436) (lf 117659287601196)) (node (lf 30238650343447) (lf 581699) (lf 2007219) (lf 2080975)) (node (lf 18144022470681) (lf 778319) (lf 3457315) (lf 18144022470681)) (node (lf 837765199746654370) (lf 14967087323) (lf 12080701492) (lf 837765199746654370))) (node (node (lf 1433745) (lf 94905178124558541550665770) (lf 843849) (lf 17047126068)) (node (lf 1261021641035644936) (lf 125908377247941) (lf 17114783975) (lf 1261021641035644936)) (node (lf 55528894308389) (lf 6107619411) (lf 3391803) (lf 55528894308389)) (node (lf 11745452199) (lf 123709890928845) (lf 15436144742) (lf 11745452199)))) (node (node (node (lf 4630585349) (lf 12550824099) (lf 9371950412022486253726) (lf 109961632350236)) (node (lf 29139004497941) (lf 12685107381) (lf 15906480301) (lf 13423370312)) (node (lf 981871590655615122) (lf 972888033719779464) (lf 140203773386943) (lf 981871590655615122)) (node (lf 56628540203047) (lf 9003002017000365523092) (lf 3539287) (lf 56628540203047))) (node (node (lf 1122439) (lf 9002857885867424759972) (lf 15369789603) (lf 117659019165736)) (node (lf 117108257235077) (lf 12819292335) (lf 15973843152) (lf 125357748158536)) (node (lf 2214846491) (lf 1679437) (lf 3211535) (lf 2214846491)) (node (lf 828755251310133384) (lf 119311441764505) (lf 3219847) (lf 828755251310133384))) (node (node (lf 9887797112474236461060) (lf 9076653869361651826838) (lf 6913024071) (lf 17047060524)) (node (lf 100615582834835) (lf 1630403) (lf 2023603) (lf 126458065109076)) (node (lf 2886000675) (lf 1958095) (lf 3375413) (lf 2886000675)) (node (lf 1417261) (lf 14967070931) (lf 13422362631) (lf 1417261))) (node (node (lf 2214731785) (lf 7010609527555859234970) (lf 598057) (lf 12214460470)) (node (lf 972878684850667668) (lf 1630279) (lf 16577781943) (lf 972878684850667668)) (node (lf 99517145063587) (lf 14295916691) (lf 3547567) (lf 99517145063587)) (node (lf 16040452263) (lf 1008927827197329612) (lf 92369177608216) (lf 16040452263)))) (node (node (node (lf 11074084997) (lf 1387141674136125460) (lf 1013431976714764496) (lf 125354795368476)) (node (lf 46732801155093) (lf 12685058221) (lf 16040943791) (lf 14362894422)) (node (lf 51129505521685) (lf 745551) (lf 1148555359906676926) (lf 51129505521685)) (node (lf 127004935774371) (lf 1540282755446358038) (lf 3514795) (lf 127004935774371))) (node (node (lf 1122313) (lf 1499191) (lf 6778806309) (lf 17047027752)) (node (lf 117110136348821) (lf 17114325151) (lf 1007667) (lf 14228774996)) (node (lf 6375858207) (lf 14832771277) (lf 3375385) (lf 6375858207)) (node (lf 101166412497032) (lf 123709622493337) (lf 3441021) (lf 101166412497032))) (node (node (lf 112711552966797) (lf 12416639129) (lf 131407143297191) (lf 109963242962996)) (node (lf 118209782145171) (lf 46734412161093) (lf 1859795) (lf 126458199326806)) (node (lf 11476967587) (lf 15101206729) (lf 3506485) (lf 11476967587)) (node (lf 103915460010125) (lf 1810525) (lf 14227767303) (lf 103915460010125))) (node (node (lf 114358941221000) (lf 9224218816401005428890) (lf 16846266603) (lf 125356540198966)) (node (lf 32437673631771) (lf 8486430125394151096454) (lf 1007675) (lf 32437673631771)) (node (lf 99517413531813) (lf 1531274456545771588) (lf 3195211) (lf 99517413531813)) (node (lf 3691421747) (lf 1826911) (lf 109961363914776) (lf 3691421747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f2377c2e9071d 0xa8c16346f1834a 0x140428183348de7 0x1bde2de85588deb) (w 0x14a237cc2bf00e5 0x12e2294c0010a56 0x14b42ad46fb86ca 0x6fc0ae81aa8a5b)) (q (w 0xccc1fd46fd837a 0x14942d885808dff 0x161a380c0010646 0x32412247038b7a) (w 0x7fc10f47058762 0x429385248e0f 0x148c2db85368a4b 0x12ea293c00100d6))) (q (q (w 0x158a384c1bf00fa 0xd94211470b8b86 0x1c3e0c287088e1b 0x7522ddc5bd0b75) (w 0x1c460f581e902be 0x162a389c201043d 0x14b42df452f8a5e 0x1c56100850f043e)) (q (w 0xe0a38bc4950895 0x12c37e471985ba 0x1bf613482bf00e6 0x6aa38dc4870a1d) (w 0x5cc10e471d82ca 0x1c8614c82c68e3f 0x14f2391c16d0439 0x7aa295c06b0a56)))) (q (q (q (w 0xf941c0472580b6 0x16ac262472786d2 0x1cae15d86fc8e53 0x157a396c4710d71) (w 0x16f42a0472f8a5e 0x3bc399c5590e63 0x1cde25784228e6b 0x1ce612384590741)) (q (w 0x158239dc3730751 0xfac19a473d8a62 0x16cc2c9473f87e6 0x1d0621984628b27) (w 0x2360a0808d01c5 0x8e2071c5310ad5 0x113a0a0c20f015e 0x3921c3c4df070e))) (q (q (w 0x3961288255028e 0xc8c29b85b70afd 0x170c29f453780d6 0x51408b456b8ac6) (w 0x51621b844e822f 0x1d0e34285d30025 0x23a2d2c5b30b49 0x2a4009408f86ee)) (q (w 0x1d1e1af84268e8b 0xc623a4c4df071d 0x1a74009474b86be 0x1d3613481b68d3b) (w 0x143a2a3c5b70a8d 0x12ea3a7c29307ca 0x1d4e24a875186be 0xe523aac3690705))))) (q (q (q (q (w 0x139c26f84370e8a 0x1d5e1ba83928e8b 0x8da3acc2b504f5 0x16f42d1475b82ee) (w 0x15562d485548b47 0x95a3aec1a10379 0xacc039425789ae 0x1d860ff82428ebf)) (q (w 0x4c16a82d7062d 0xaec279851a8ec7 0x1d9e0cd81ba8ecb 0x139c3b4c2e9089d) (w 0x15f62d3857c8ed7 0x4a3b6c4330891 0xe0a3b7c219042e 0x5740df47718e5e))) (q (q (w 0xaf437c415d837a 0xd7c1e184268df3 0x1d7e158875e8ee7 0x14723bac1cb04fd) (w 0x94a3bbc40909e2 0x15fc191477989e6 0x1dee21b844a8aff 0x16223bec2e90891)) (q (w 0x1dfe2df85898b66 0x1ca3c0c4a50971 0x136428d478386c6 0x123c21a84488f0b) (w 0x1e260bc844a8f0f 0x188a3c5c4050a31 0x10e424d846109de 0x187c24784ba8f1b)))) (q (q (q (w 0xd7c3c6862108da 0x1284311478d8c3a 0x13bc37a878a8f1f 0x12c41a183350c46) (w 0x18541af83110f1e 0x1e2e3c6861d0c32 0xcd431184050849 0x187c1af831105ce)) (q (w 0x1e343c5862108da 0x1e2e30e86190c2a 0x124c19a84030849 0x1884180846d0c3e) (w 0x12e425d847b0f1e 0xd7c30c86150b8e 0x12e23c5c78b0c3a 0x18741af8623093a))) (q (q (w 0x1e3e25084b88f1b 0xa04073800d03a1 0x13cc13182a5029a 0xb2416383d509ae) (w 0x101415f84230a3a 0xc54176806281cf 0x39c039804f00fe 0x12ec24983350dea)) (q (w 0x183c30f87810ea6 0x1884180847108da 0x188c1af878d0f1e 0x171c3c583b90786) (w 0x1e2e30e86190c2a 0x11bc310878f0c45 0x14623c6c78b0c2e 0x102417e47918812)))))) (q (q (q (q (q (w 0x13bc37a84610a32 0xd7431187938942 0x11cc30f84330f1a 0x1e2c30b846f0c42) (w 0x171c30a86190c3a 0x61c178844e8c33 0x10cc3b4478b89ce 0x14ec2d385728ed3)) (q (w 0xa5c10582368ae7 0x1e5613482c88f1b 0x163a3cbc2910439 0x133c11e458f8b86) (w 0x6441214235846a 0x133e2198788847b 0xa1614282010e45 0x7522a1c59f0a85))) (q (q (w 0x7aa3c4c1ef02ca 0x27c1c1479980be 0x1e7602180f28f37 0xc8a2c3c7310b0d) (w 0x37c12a45818b02 0x614131823681bf 0x1e7e0d282508e63 0xb223d0c35b0975)) (q (w 0x1ccc07947a3854e 0x14c629885448f4b 0x3922a2c0d30489 0x1dfc1c040e5833a) (w 0x130c1c0477f8a1e 0x1c4e14487128f4f 0x32e06780cb0a4d 0x1cc2293c1ff0f2d)))) (q (q (q (w 0x12f41c0473189d2 0x10b421787008f53 0xe442668398885b 0xe6604f80f28723) (w 0xe52217c2a10469 0x1eae275823b09c6 0xc3e1d6830f0761 0x87a3d6c1ff048d)) (q (w 0xc8a079c0f30e66 0x98c11a47af8b06 0x1ece24184b68f63 0x1ed610f872f0701) (w 0x13fc28784870975 0x13bc25084608f6f 0x1eee02881bc8f73 0x6f23dec0d301dd))) (q (q (w 0x128c23147bf809e 0x1f0626384cb0346 0x12b23e1c48303a1 0x12ea3e2c433086a) (w 0x1a1437a47c78836 0x112c33f47c98a0a 0x1f2e26984c709e6 0xad415f85d300e5)) (q (w 0x1f2c28c851d094a 0x97416447cb8f92 0x1a0c31f875f0f9b 0x106c3e585f30d2a) (w 0x12ec1a8836506ba 0x5cc0b6877f090e 0x12fc26181ff02d2 0xf7c10f82250e26))))) (q (q (q (q (w 0x10cc3dc47cb8522 0x1acc23786df0f9f 0x1b0c25d835f05fa 0x1b0e36e869f0bca) (w 0xbfc37a84a10a31 0xeb41d4803905ae 0xd441af835d083a 0x1b0c25d87d189e2)) (q (w 0x1f4e1dc84248d87 0x1f4a361c7c70d85 0x10741d647d586be 0x3bc27a80c90976) (w 0x1aec23783070dda 0xd9c1c285410faa 0xda437085590b7a 0x157c2cf858b0702))) (q (q (w 0x15663e383df013e 0x143c243848b0d86 0xe041b384bd06d2 0x16cc2cf85bf0b16) (w 0xf7c3e5855b0abe 0x12ea3e3c09f0522 0x103c1fbc3f7067e 0x1f5e23786b48fab)) (q (w 0x128403986e506c6 0x147428c82bd057e 0x1f5425d833f0dea 0x143c36d848709e2) (w 0x162c1c084bd06d2 0x157c2d9859f0b7e 0x17a4351837d0ab6 0x1f561ef86e70d8e)))) (q (q (q (w 0x18e43ecc2af0f99 0x7fc0b6868f0cfa 0x1f5410f82250e26 0x1f1e04f87c70522) (w 0x9a43edc2bb0591 0xff419483f88fbb 0x143c0ec852687f3 0x15c42df855704de)) (q (w 0x159c2b185b30b86 0x4a407a80c9048a 0x1cc27f804b0596 0xad415e82bf0d1e) (w 0x19f40ff8795054e 0xa441ef82690fba 0xdf41fc86c70bd2 0x1f76250874087fb))) (q (q (w 0x1b9424584ef0dc6 0x90c11e850f031e 0x170c2d985630b7e 0x13fc14285570ab6) (w 0xaec347867d040e 0xa1614882a7056a 0x1f7637284ef0fb9 0x1f7e121823d031e)) (q (w 0xff431c82850591 0x6443ee47e187be 0xf3c1fb4191831e 0x48c16347dd86fa) (w 0xdf41fc87dd029a 0x7fc0c882470192 0x1f7625284b28247 0xf241fb47e380e6))))))) (q (q (q (q (q (q (w 0x14f42ba85830646 0xaa43f1807500d6 0x48c163829b0d1e 0x179c243848d0912) (w 0x1b1c2f486c50d42 0xf7c142837d07f2 0x1f7c0c88247027a 0x149c2ab85c30ac6)) (q (w 0x97c33e81ff02da 0x48e1fe86390fc2 0x1a3c09ec29b058d 0x1b8a0c8c50f09fe) (w 0xa440c8848b0246 0xf7c142837d07f2 0x149c2ad85b30b7e 0x5b43f0825f0cfa))) (q (q (w 0x1f1c30383fd0c72 0x3640c380128247 0x12c07a81bf02ba 0x68c255846281b3) (w 0xa161b483a08323 0xc8e22984cb0899 0xfde108829b04f5 0xff61ab83510971)) (q (w 0x3ec03f830d05f9 0x36402584330f72 0xaec15e80730dfa 0xff413482c9057e) (w 0xe401b80f481b3 0x4a409580d9061b 0x1bfa06cc2690596 0x4a418644538656)))) (q (q (q (w 0xaf415f82a500e6 0x9a416482cb056a 0x1284237860a861b 0x17fc37a86f90a3e) (w 0x106c18685fd0b8a 0xd441b2835f06ba 0xfac073453d8436 0x13c425d8345066a)) (q (w 0xfcc15240e78a3a 0x39c2b1c5050dea 0x129424e8073058e 0x1484268851e81cf) (w 0x1ca073c0e70a3f 0x39e073840d0f02 0x12e41a2849d0669 0x180c2fe83cf0976))) (q (q (w 0x1c740bc81ba8a43 0xf14140804f03a2 0xf5426b84f1054a 0xcd424c851d07d6) (w 0x127425d83450dea 0xb1c28f84250942 0x75c10d80e700de 0x39e30185c50bfa)) (q (w 0x17d42b080a10f95 0xcd42e083eb0aee 0x121c1a2849d0a1e 0x17ec27f84bb0972) (w 0x180c29080e7056a 0xa441ef837d0bfa 0x1fa073c1d70a7a 0x36424c45218096))))) (q (q (q (q (w 0xd5c197869b096e 0xfcc0958521061a 0xb2416582b5054a 0x86c29e80e704d2) (w 0x36609187c703ae 0x1f32073c6f90a39 0x36606c830d8576 0xcbe2e584770bb1)) (q (w 0xcbc29ec6f90a3d 0xd441b2835f0836 0x1cb4317432f8972 0x11dc237863c86a3) (w 0xb5416b83108b07 0xf3c1a283350c07 0xd7c1e184250976 0x1274250858306a2))) (q (q (w 0x1e3a197c32f06ae 0x11c42ff860b06be 0xd4234dc5f708ee 0xcbc34d43518b06) (w 0x18b439f860e865f 0xd9420d853c8b07 0x183e15a813c8a7b 0x1e4a34dc41b096d)) (q (w 0xb5c1a9878f06ba 0x10cc23187b90076 0x1e3a37ec4a109de 0xcba29ec4a10a7a) (w 0x36609180d90f8e 0xcfc1b086f501cd 0x39e2788409084a 0x48e15c82b700e5)))) (q (q (q (w 0xcd2197c2af0549 0x12e425d834508f6 0xd7c21283cf0deb 0x1b3c356860d0786) (w 0xd9429046ff8dce 0xae415280730256 0x1c6a38ec2af056e 0x7e42d984b30b7e)) (q (w 0x51c12282c10ace 0x107427f80f70192 0xa6c09486f50d2a 0x1ab436783df07d6) (w 0x1a0c16482a70596 0xd1c01280628253 0x12c1b28521037e 0x1c7409482a50ebe))) (q (q (w 0x17cc13482cb0592 0x1c7434181ff0d9e 0x18fc13482cb0592 0x17cc30686bb08ee) (w 0x75c10d86e70d9e 0x1bd2094c6ff0522 0xda41c0456787d6 0x1f1c06c81288dff)) (q (w 0x604219844c81b3 0x4843b7827e8253 0x127425b412180ba 0x3da38dc491089b) (w 0x1bca06ac0a501aa 0xfe42f486e70df2 0x12ec1fe875306c6 0x1be4163471d892a)))))) (q (q (q (q (q (w 0x1e4e1be871c8e5b 0x87c21f850d0989 0x167c2d5855f0442 0xe042c2858b0b86) (w 0x143a21fc36903fe 0xe041c284bd0882 0x16cc2cf85bf0b16 0x7fc10f855b0abe)) (q (w 0x39e1dc80e68883 0x143614980a10881 0x159e1af85670c35 0x17d22d5c35f0de9) (w 0xf3c1f584250786 0x159c21f809f0b56 0xf7c286835f01ce 0x78c027818c887f))) (q (q (w 0x1be40ea805b00fe 0xa8c37982b5057a 0x10fc00380110c2a 0xd7c38d87930436) (w 0x171a0c6c3df0a1a 0xff40c685d50e7e 0xd7c38d83df0a1a 0xa4c05087b4831b)) (q (w 0xda439f861f03ab 0x17b436580e70dba 0x7fc1ef818d0d4e 0x6361af871b0f26) (w 0x109221fc11b07f5 0x1ab42d54567879e 0xfac28686228b57 0xff40c686eb0b56)))) (q (q (q (w 0x1b920c6c79307be 0x1b9c23684b90942 0x1cb22d5c7930dc6 0x1b9c15185ab06c6) (w 0x6341fc85e90d8e 0x191437a418d86fa 0x16ae1af83eb0c96 0xda42d581d50c21)) (q (w 0x192c32880e70c9e 0x63432b86450b9a 0x63606c83df03fe 0x19fc3c7846d0d01) (w 0x1a0c33e871d06be 0x3641be818d0c86 0x1a1439f8612831b 0x16ae15a82c683ab))) (q (q (w 0xa9c16345f58532 0xbd616a82f48c2b 0x1fc1a3805b07f5 0x180e30186f48c37) (w 0x187e1e983d504f5 0x187c096805d0edd 0x137413b43d587aa 0x1e143dc427784fa)) (q (w 0x169c29d427d8942 0xab42b9806a8a77 0x1342b3861a855b 0xfea2b3c3c306c2) (w 0xeba192c325065a 0x1a32196c3ab09aa 0x39e2e9868501ce 0xb021d5c4a70a35))))) (q (q (q (q (w 0xc8a160c06f00da 0x1d021d7c4950302 0x16d42a5457389ea 0x12ca29ac06b0a6a) (w 0x11dc31c454b8942 0xa8c16582690b4f 0xa8c2d545b587f2 0x1f54389461b87f2)) (q (w 0x27c30d868f0512 0x1ad437385b50c0e 0x6f22dac18d06fa 0x16d4328461b831e) (w 0xa7409045b581b2 0x1cfc0e6850703d2 0x127424884b28243 0x1cfc24881208c9f))) (q (q (w 0x1bcc15a85f30d5a 0xad428f41218546 0x4841ab83550d9e 0x160c23a86a68243) (w 0x46c24884950e7e 0x19fe23b863e8b07 0xd9402d871b0e21 0x160c33f86f9057a)) (q (w 0x160e09086f30546 0x17f4144809f0881 0x125439f81d50d4e 0x110608d83df0922) (w 0x1be415e805b0e21 0x1a16151873f0d5a 0x27c1448559043d 0x15660ff860d0d2a)))) (q (q (q (w 0x156437c83650e35 0x9a437984410d0a 0xa8c16581210b06 0x17cc327873e8243) (w 0x1be2090c1210baa 0x1cfc38d86f306ca 0x19cc2e886830883 0x1a5c22086ba8ab3)) (q (w 0xff42ac81210bb2 0xb74094863e8243 0x11bc1c284770dda 0x157c24a859f0b16) (w 0x284286821f0dd6 0x4a60ff86230526 0x110614c83df0b56 0xa6422085ab0d75))) (q (q (w 0xa4c14486128883 0x11cc29e86e88ab3 0x12ea2c1c49508de 0x193e37c85ab86ca) (w 0xe12346c46f0d25 0xc8c2cf82dd0b16 0x18f4374855f0302 0x11cc050853d043e)) (q (w 0x160c237861908ee 0xc942ac81ff07be 0x11bc2f7458386fa 0x171c28685ed0dfa) (w 0x4a61ef81290b06 0xe041b383690d85 0x121c05083df0a1a 0x167c2df858b0a1e)))))))) (q (q (q (q (q (q (q (w 0x87c2ad855f0b66 0x185c35d84ff0142 0x7fc1ef81290d0e 0x1a02094c4410ab2) (w 0x1a0c2e8846f0a7a 0x48419281290cea 0x4862da818d06fa 0x191c24784730ca5)) (q (w 0x11061b284b68253 0x4a434d851f0df2 0x6342e68657093a 0x48432586450e7e) (w 0x1952094c5b501b2 0x194c32b86fd08de 0x191c09486110a1a 0x6342da81210c86))) (q (q (w 0xc8a090c0d907be 0xd1425b4129892a 0xaec373418d867e 0x143609082a3058e) (w 0x5be2fb816f0c11 0xb2a29ec49d0a35 0x120c0f4458384ba 0x120e02d8365096e)) (q (w 0x174c0ea81230922 0xabc151811b0d12 0x5bc24a81e48b17 0x8740e0809f02d2) (w 0x15b42b0826f0e26 0x16e42e085c30aee 0x5be14484ff0402 0xa8c34284830245)))) (q (q (q (w 0x1b3c15d85f3055e 0x97c0b7850f090e 0xaec15383df0596 0xa2427f82a30b06) (w 0x48428686f30b16 0x12b40f084b682df 0xd9437882cb0a42 0x12c15b82bb04be)) (q (w 0xdf4192845307f2 0xdc06380f48383 0x31e00480390006 0x18fc0f0c4770d75) (w 0x48c2b381c1056f 0x31c19283f90576 0xb2410d837d04be 0x16fc3db40c784be))) (q (q (w 0xd94389855b0b66 0x183434a8123013e 0x156415782bb0be6 0xc941fc83df055e) (w 0xd1c0f441c186fa 0x11d43754453868a 0x18fc15b871d0907 0x1e9c10f42b786fa)) (q (w 0xf4c1e7851c8a1b 0xc9c19286f48ab3 0x15641be83fb067e 0xb2412e82b709e6) (w 0x94a063c0c70382 0x31a070c4f901c2 0x195a063c12102de 0x14f439f416f8576))))) (q (q (q (q (w 0x195c32884f30ac6 0xb1c32586450436 0xcbc165416f82de 0x1bd2129c25f0592) (w 0x13cc2ac83fb067e 0x86c12981c10cae 0x5bc325864506fa 0x8e011806282df)) (q (w 0x12c29080fb068e 0x484063816e8383 0x141c13c40c781b2 0x4862e1872881b3) (w 0x15b20b7c43702cd 0x9c42ab82538b86 0x6291800084bf 0xe7a15bc53b00d5))) (q (q (w 0x1182192c36901a6 0x1082193c4f505f6 0x11bc343432f8812 0xe404645238d26) (w 0x14ee0f987c2811b 0x12b217fc2d705fd 0xb5c17e44ad86ae 0xc0616b830085fb)) (q (w 0x105a20ac3550829 0xec0d5441786aa 0x6a601d81a88357 0x152074c03901d1) (w 0xdc0294055806e 0xbce16a82f280a7 0x1da20a0c4eb0281 0xd5c3e2453d89ce)))) (q (q (q (w 0xbe601a82f88ab7 0x10c2200c34f0801 0xcc0cc443185a6 0x66612e875c8067) (w 0x6420eac68903a9 0xabc1fb419189de 0x158616d874487ef 0x1f42216c2d30859)) (q (w 0xc406545638836 0x159e1fe86028197 0x1aa1eac33107a9 0x153c0ad406b8a72) (w 0x10c62d0843082b7 0x131229cc5ad0989 0x16a40ad44c58b5e 0x153e2cf859482b7))) (q (q (w 0x14e22b6c5bd0add 0x16dc29945398b7a 0x62db80008a67 0x15ea2b7c5b70afd) (w 0x15d42a945778b62 0xb6e16d80128aa7 0x4a16ac2d50025 0xb5c00942d985b2)) (q (w 0xcc6198801285af 0x4a2bac6990025 0x1914009457b8d2e 0x162e31680128aff) (w 0x4a2cac6ad0025 0x1aa4009459f8d4e 0x16a634f80128b43 0x4a2d6c65d0025)))))) (q (q (q (q (q (w 0x17f400945af8ce6 0x4e35180128b63 0xcd2007c00f0669 0x4419a4007800e) (w 0xcd62ea83348023 0xb3e1a682cf05f1 0xbf217cc35305fd 0xd4c18042fd86a6)) (q (w 0xb5e01e82d685ff 0xcd2180c5db0ae9 0x17642bd43358bba 0x15d62e6857e86a7) (w 0x16522bdc5cb0b15 0x17b42cf457f8be6 0x16562f785a08b17 0x1a722cfc5e50b51))) (q (q (w 0x173c2d645a18bc2 0x16b62e885ae8b53 0x4a2d7c5c50b61 0x1a2407340138bd2) (w 0xf5614e83d481cf 0x16822d8c2bd0e55 0x45419845b3801e 0x11942698468822b)) (q (w 0x16d60ff824488cb 0x1fa2dbc5050eb1 0x141413c45bd808a 0xd141a183968b87) (w 0x80c10285248b8b 0x43c28483f68407 0x171e27386ee87ef 0x1736026836300fd)))) (q (q (q (w 0x173e10c82170661 0x1756273843509c9 0xcb41d684f505f1 0x176e28483dc865b) (w 0x87c2eec6f70ac9 0x422f0c1ff0b6a 0x18e206cc1cb01b2 0x11822f2c6e308ea)) (q (w 0xbca253c4ef094e 0x17b6227844b0686 0xc9415383ff0a39 0x442d945f38a8a) (w 0x4400787428b67 0x3c00885748bfb 0x83c05582388aeb 0x182604f821e8c07))) (q (q (w 0x4400780070b51 0x15d600385748b53 0xb3a2fec0070bf9 0x14fa2bbc06b0aee) (w 0x3c2d6453f8b1e 0x16b633c8011000e 0x16a2308c0c901dd 0xcec02b45a98cc6)) (q (w 0x76c299879b0032 0xc401780ee8033 0x15e00385b2805f 0x15ea0edc2e70891) (w 0x18cc0038011001e 0x14ce29a81528677 0xb3616882cd0705 0x15bc1c083390705))))) (q (q (q (q (w 0xb6416d84e485a3 0xe0e05d87428673 0x108a29ac2010c11 0x1afc02b456f86be) (w 0x16ce155824480af 0x1392316c2590595 0x17ac29b463386f2 0x1c622f5c6c90d4a)) (q (w 0xb3429b46438122 0x2ec00942cd805e 0x1de2322c61d0156 0x1a8429b465d8576) (w 0xdac1bf45378bce 0x83c10683828cc7 0x118a1c1c237046a 0x69e27b843b034e))) (q (q (w 0x10ae2c0842b0a49 0x160624e85010a31 0x16ce10380cf0b65 0x1b6a09bc13704e1) (w 0x109a339c6b505f6 0x1aec370835f0772 0x1b1429b46798dce 0xc2618484b08a6f)) (q (w 0x1392342c4cd0891 0x1aa34bc37b041e 0xd4a155c2ab0552 0x15a230bc6170176) (w 0xa7c16546998a9e 0x12a6254851a8d3b 0x113c26584df0729 0x1092265c4e705d2)))) (q (q (q (w 0x85416a469f8812 0xa1c10f46a38426 0x10142104287812e 0xd7421346a587d2) (w 0x1dc411046a787de 0x151434c83248443 0x864085827a8d33 0x5400b82208d53)) (q (w 0x5e0c2844e802b 0x1ec2110c2f105a9 0x10cc23346ad830a 0x83c10682208d7f) (w 0x155a110c23b0f56 0x15ac07746c38242 0xb4179456b848e 0x1b1e2608442805b))) (q (q (w 0xe72365c373071d 0xb4224439d86d2 0x12843c2846a805b 0x1e94112446b89de) (w 0x24c04e80008dbb 0x10ec0fa81a88003 0x128413e87b908d2 0xbce19e82f283eb)) (q (w 0x112422584bb0312 0x1cd43044189892a 0x11a606981ff013e 0x1bbe38683df0a1d) (w 0xaec28a85f30ce1 0x11c413186288deb 0x1c2c2c786f50592 0x1bfc3bf8585097e))))))) (q (q (q (q (q (q (w 0xda43e485fb0132 0xd140ea83c30cb6 0x10941ef80c701ce 0x12ec349849d0ade) (w 0x1a241af878f0972 0x148a073c6950d1e 0x148a0eac6950f1e 0xd9437c851f0942)) (q (w 0x1a242e980e703aa 0x148a073c6950d1e 0x1f24252851b09de 0xd941ae86f900e6) (w 0x1a320eac6890ba6 0x103434381d50f1e 0x124c236869083ab 0x12ec349849d0bfa))) (q (q (w 0x7541af878f0972 0x1a3c34480e7080a 0xfa42b340e78d2a 0xd7c073868b077a) (w 0xef41af84270d1e 0x148c34780e70d16 0xd743c740e788aa 0x1284344851b0f92)) (q (w 0xd943c741d589de 0x39c34981d50df2 0x1a5434786890ba6 0x1a242e9864e81cf) (w 0x121c3ee41d5890e 0xd9420680728bf7 0x148a2fec4b70a3e 0x17f425084bb06be)))) (q (q (q (w 0x121c34485d30bf6 0x1a3c34a80e703aa 0x14640a5851a81cf 0x1df20eac4a109de) (w 0x7543c1452389ce 0x6141c141d58f1e 0xa5432d861304c6 0x196a1c1c2830522)) (q (w 0xe0e148838309d2 0x118a2e9c35f0971 0x6e22fdc49b0872 0x10e419345fd84c6) (w 0xaf428d43278936 0x10aa255c4ef0956 0xef43a344298852 0x3c00380c28857))) (q (q (w 0xdec04583dc8c27 0x140c27886328c9f 0x1a5414686228c67 0x13fc12f87968cb7) (w 0x95c12746898402 0x5e416b8466849f 0x37a12bc433030e 0x25c30240df842a)) (q (w 0x84c16b468b8142 0xbd601082f48d1b 0x6fa348c04f037d 0x11ec25646f580a2) (w 0x1bfe37c82c88dfb 0xd561ab83550a31 0x146a1abc20f0afd 0xb12388c2bd094a))))) (q (q (q (q (w 0x2bc16a4719855e 0x1d6a38dc393071e 0x60c2bf471d841a 0xd0c25d472982ee) (w 0x1cb60c381be8e57 0x12602482ed0629 0x1e2c05e84df072d 0x39610980e48e6b)) (q (w 0x84e0dc801f0379 0x10d41fa83ed000d 0x1cd63c582f10e6a 0x1cfe0bb818305b1) (w 0xddc39f84e30475 0xbf41d2851889c7 0x1dfa39fc7b90942 0x1d0e1b483e50132))) (q (q (w 0x3923a2c5170591 0x67c23140e5801a 0x1140df47478876 0x48c07080728eb3) (w 0x1bc02a819881c3 0xbf601e82fc8eb7 0x6843ad801f0371 0x84412841998332)) (q (w 0x13dc35f4211855e 0x131c225475b834a 0x57c0e8475d89a6 0x1fa0afc2b104fe) (w 0x15fa00fc059003e 0x1663678011001e 0x7461f483ef0021 0x9fa158c07d00a5)))) (q (q (q (w 0x38c2624769839a 0x1c02c44c58a8a 0x42c2bf40598d9e 0xa7409a813100ba) (w 0xbe601e82f88d9f 0x15d217fc03d05fd 0x10e425345758c96 0x37e27c80de894f)) (q (w 0x76a325c2a30e49 0x10cc0ed47258926 0x1dbe219844a83b7 0xa1a3b8c4f10f21) (w 0x13bc13e42878402 0xe0e145838284fb 0x1cd20ccc25d0331 0x2c072473589ce))) (q (q (w 0x36610b80d881cb 0x7d2110c4e70441 0x13ac38d41f589de 0x5605180148e37) (w 0x1cfa051c3550dfd 0xf4232435589de 0x137c34246ff8076 0x1a1608785da89bf)) (q (w 0x10ec3b284ab0351 0x13bc232846109b2 0x1de6247844a8e7f 0x11323bec49d0a3d) (w 0x137c1cb444d891e 0xd0425944df89ce 0xad42e147838972 0x14242e787748b87)))))) (q (q (q (q (q (w 0x1d7a3bac29d021e 0x15123c2c00b00b6 0x1e1406c479183fe 0x143ba829d00be) (w 0x102417e40d98016 0x1cce39980ec8f0b 0x1e4e31a84750da9 0x143ba84910021)) (q (w 0x72c06c81e90016 0x125c0f44775853a 0x1dd414e81cb01b2 0x72e14d82ca81b3) (w 0x12623bac1850bf9 0x5fc3d847a583ae 0x6a60b281a88f4f 0x5f40c5837705b1))) (q (q (w 0x57e0af827a8f57 0x171a147c28f0e0d 0xf6427247b7876a 0x1f1612b81b88f87) (w 0x1f1e1c7802b0725 0x78c22980290269 0xa4432b41e380be 0x1ce1fe807288a7)) (q (w 0x1d7a2d8c3fd0b61 0xff437c475f87fa 0x48e1fe81228df3 0x3a008c3fd0021) (w 0xff4003400f87fa 0x7561fe81d4800f 0x38239ac3fd0e69 0xff430940e187fa)))) (q (q (q (w 0x7461fe81d08c27 0x1eda06cc3fd01b1 0x1ede1f883fd86e6 0x1c5e0c084330e2d) (w 0x118a3e4c5030675 0xec12744638942 0xbe41d440398072 0x1f4625280728f97)) (q (w 0x159a1a9c01106a5 0x1c2ca47d586c6 0x1d923efc00f0022 0x4416a47658942) (w 0xbbc19a87e1801e 0x11d435b42ef85e2 0x44009433588ee 0x167a3f1c00f000e))) (q (q (w 0x167e003800f0022 0xe523f2c49300b1 0xecc19746138c26 0x1f9e38686f8865f) (w 0x1c00782d70e75 0x1fa61f783b303a2 0x113a346c2150d19 0x1fb628187eb85de)) (q (w 0x13940d2868d0d7d 0x17523f7c4330f16 0x84c34645d58a02 0x119e27081a508ce) (w 0x1472346c3e90fd1 0x13403947e9881e 0xf561ea86848fe3 0x1c00780110b15))))) (q (q (q (q (w 0x16be00785ae8d0b 0x1fce281840f0a31 0xeaa3fac41300e5 0x140c3f443ab8a02) (w 0x1fde1b1878e8fd3 0x1fe628085030021 0x16be00380110b5d 0xce23fac7f50a39)) (q (w 0x178a19cc0af0182 0xc60188035050a 0x1fc22bbc34d0aed 0x1c0c28645e3806e) (w 0x5f4009450d8dee 0x60c00947f18316 0xba4188418382ee 0xf9e1f385368ff7))) (q (q (w 0xc5a29bc3630631 0x15ea3fec05105d2 0x1c1a2bdc18b02fa 0x62c2ca47ff8142) (w 0xdb43da480182fa 0x42c3b4800e9007 0x6043ae47698432 0x25604a8802900b)) (q (w 0x16942c486c706fd 0x138e27584e28b4b 0x1b1e10780a70475 0x15fa05bc0b70ac1) (w 0xe522b0c0a7016a 0x1eae174853d0f56 0x40a04ac2050129 0x6ea102c36b06da)))) (q (q (q (w 0x125425d436d807e 0x1dee0be877a9007 0x15ea3cfc4f70f3d 0x1443a5457b830a) (w 0x12c07d474b8786 0x20263488072900f 0x202e40481a10371 0x1da63b48507001d)) (q (w 0xca354c5090d51 0x1c1a9403382ae 0x7fc3044353801e 0x203e0648284901b) (w 0x1e9a0d4c1ef0351 0x13bc1d541ef853e 0x1e9e27887f28757 0xe1a3bdc4e90ef5))) (q (q (w 0xa743b4438789ce 0x14de02785368ed3 0x119a01ac0350aed 0xa2c344446789ae) (w 0x1a2606c86ce8aef 0x10a2367c4f70fdd 0x139c3d5442985a6 0x1b3e27386ce8f57)) (q (w 0x1fbe237846d0d6d 0xba43b580b70995 0x10d621a8778816f 0xe3c3e380ad05a9) (w 0x1f1e3e3871a8ef3 0xe4a3f9c0bd0269 0x25c2f047798ef2 0x204628482ee8bc3))))))))) (q (q (q (q (q (q (q (q (w 0x204e06080af0025 0x1eba40ac4930891 0xce2246c48d0912 0x132c26984d9086e) (w 0xba42738185089e 0x65c0ca80ca8673 0x198a065c243048a 0x5ac3cb466387c2)) (q (w 0x1c4a101c5250406 0x112a361c2010d86 0x13c03f402d805a 0x20661ff8324902f) (w 0x45a40dc4e90bd9 0x10343e8411787b6 0x1b023e8c51d0a36 0x12da1a6c34d073a))) (q (q (w 0x163c19245118a22 0x34c39946c18aae 0x207e04f880d103b 0xe6c018853f005d) (w 0xd361a7834c805f 0x10821c0c36b0701 0xb4229fc56f078a 0x56420085990002)) (q (w 0x61e6813b08f2 0x6140df807d0971 0x9c401880008277 0x15b4381854f04de) (w 0x15942b4834f05a6 0x81c1228699098a 0x13fc1b4839b01a6 0xd7c20487d28003)))) (q (q (q (w 0x566208851c8063 0xc52168c4ff0d85 0x80433842d3809e 0xd8c25d434f83fe) (w 0x104604c8726879b 0x11e640685dd0ec1 0x131637484e90cd9 0x105a1e3c3c70f95)) (q (w 0xf6420b459987ae 0xde420783ac8bbb 0x2ec055857e8ce3 0x1a6640e87068177) (w 0x1fb2361c5170e19 0x20523e5c4e709b2 0x1ccc38347d385de 0x1fb624984ba8e67))) (q (q (w 0x13c42c0868d065d 0x6140df432f8812 0xddc1ba81188d1b 0x5f40c582d68233) (w 0x11b42c548158a7a 0xccc24c458b8b2a 0x13bc231481d8652 0x9cc0f881ce88c7)) (q (w 0x10e02186dc839f 0x20420f4c1cd03d1 0x5b402141f18a0e 0x9ce088814c8087) (w 0x4821d2c3a505f9 0xf8c1bf450789fe 0x178606985e09023 0x1f82254c5010951))))) (q (q (q (q (w 0x8723f0c2eb05ca 0x1b0c2204821869e 0x119c3cf44418df2 0x208e0c387588f3f) (w 0x184a412c5b10591 0x124c003461387d2 0x14043ef4827891e 0x20ae37688298a06)) (q (w 0x20ac194832b0fa5 0x4ca3e9c4c909b2 0x1743f9482b853a 0xe541f482ee8fe7) (w 0x17562ea882d8726 0x20be12c87db0dd9 0x146a418c0c10469 0xad4376483389e2))) (q (q (w 0x151241ac4ff0d26 0x143c2dc870b0f46 0x11cc35c842b07be 0x122c3a186d7040e) (w 0x1ae241bc4ff0dbe 0xa0c41b483988e6 0xa5c34982a10c42 0xa7c32a882f0d02)) (q (w 0xc441c48378596 0x147a41bc8370dda 0x1274242869b039e 0x20b426984d1091e) (w 0x62c1bb871b0baa 0x884114880102fa 0x73e165829f0bde 0xfa420e844d0fbd)))) (q (q (q (w 0x10143ef422987de 0x11043868493091e 0x110616485ef0df2 0x1b5c0e782298452) (w 0xa8431080910132 0x20dc26286e90596 0x123c228444d8436 0x10dc220838d03a2)) (q (w 0x8bc06080af0b2a 0x73e1658229039e 0x1b7c1b385630d3d 0xf9424387430efe) (w 0xd9437c82c883a3 0x1d1434d4229884a 0x17bc22081d10452 0x6bc07741d18506))) (q (q (w 0x1c121c6c247035f 0x1dfc2dc83670e16 0xbe425d84870a1e 0x145400086df0062) (w 0x81c14182c9054e 0x10641f2882f0d02 0x73c36b81d1083a 0x1ba4226821b098a)) (q (w 0x1a4c27f86e5106e 0xb2c1508621052e 0x1b7c4148770883b 0x147c1538001031a) (w 0x1a041418419083a 0x73c36b81d1105e 0x1ba4226821b098a 0x1a4c27f86e5106e)))))) (q (q (q (q (q (w 0xb2c1508621052e 0x1b9441b86e90882 0x8c07d41cf8dda 0x145c2f185cd031a) (w 0x103416482bd0df2 0x8e1e187730452 0xb242f785b106a1 0xa842f786ed0046)) (q (w 0x73c30582cb053e 0x53c07640238dca 0xc41a8418d819e 0x73e01182630dda) (w 0x195414585170ddd 0x12e437484870ea6 0x16ec23a83510b56 0xd9410385450aca))) (q (q (w 0x1bb415a86f90d26 0x18f42f782a7106a 0xd7c1de87fa83a3 0x74415082c68453) (w 0x99430581cf0dbe 0x20bc340802304c6 0x1c2c298838c8833 0x104404c85850b1a)) (q (w 0x8a436b84190c42 0x18f423a83510dd2 0x1b7c06982ff04c6 0x8c132860b039e) (w 0x1a04103882f0d02 0x744163438d905e 0x99430581cf0dbe 0x20bc340802304c6)))) (q (q (q (w 0x1b941c68693052e 0x18f43a586b88047 0x4c20e7c47508e6 0x11c39641d1821e) (w 0x12e437e83cc871b 0x1fd220cc36300de 0x87220ec4f10df2 0x1ff2220c2010512)) (q (w 0xf9428643c18782 0xd2440b444d8526 0x103423d80730fbe 0x174c31e8781080a) (w 0x1bb43a8835f0ade 0x31c37285ef08ea 0x19b437484730d72 0x101429f44518046))) (q (q (w 0x127441487770fbe 0x16ac259835d0df2 0xdf437285ef0976 0x8c33686ed018e) (w 0x1f9c3bb853e890b 0x123c41487df080a 0xdf437285ef0926 0x19b43768451018e)) (q (w 0x1652228c4850046 0x1e2c1ee81790222 0x1d7428987df00e6 0x127425284d309aa) (w 0x12cc3e9835d0fa2 0xd4437484bb0b56 0x1b5c37285ef08e6 0x1b5c21586b908a2))))) (q (q (q (q (w 0x147a242c6e508a2 0x11cc37444c58e6e 0x1342286c49309a3 0x101428687df091e) (w 0x10ac35c8485098a 0x10ae37284510dae 0x12743be841b0971 0x1b5c1f783e90fbe)) (q (w 0x10ae21586e508a2 0x18841f886c30971 0x15142b286f7050e 0xd94340832f0dbe) (w 0x1be415d8693069e 0x17bc21582a7056a 0x1b5c011866d0c16 0x12b2143c6e508a2))) (q (q (w 0xa1c37641f983f2 0x85c08b827a850f 0x86408b4217801a 0x85c29d827904ee) (w 0x45e282851b0a3a 0x73c35c803105fd 0x73e14386e508e6 0x1f7c247849d0965)) (q (w 0xefc37686a50d4e 0x1bb210bc2870dca 0x73e10b86e9039e 0x1dcc1a882691049) (w 0x1b9414385ef0dda 0x19b40e786d7018e 0x11c42e540238046 0xe4235825d0046)))) (q (q (q (w 0xc004857f0576 0x174401e803b0016 0xdc1af83148073 0xf841c041cf807a) (w 0x86623785d8842f 0x1bfa13cc48f0961 0xc004858b0942 0x11c401142878016)) (q (w 0x8fc01e81f4865f 0xc004857f0072 0x172c19781ad0016 0x8c0e782188073) (w 0x6ec14387cf088e 0xf401d80370072 0x2400585e90afe 0x1d442ec40378006))) (q (q (w 0xdc01185e908de 0xdc2508464806f 0x242bf803d0076 0x16da001c00b0006) (w 0x8a004c20b052e 0x115417c400b8de2 0xe622a84ac806f 0x8a01dc45505fd)) (q (w 0x10e4011403d8866 0x7d622e8022839f 0x8a10cc4a10045 0x11540d5428788c2) (w 0xbe627b80228357 0x8a17fc4f50045 0x694011432f89de 0xd3e21d8022834b))))))) (q (q (q (q (q (q (w 0x8a1c0c45b0045 0x128c01143e18936 0xbee17d80228857 0x8a0cfc19f0045) (w 0x68c011443388be 0x10e629e80228347 0x8a21dc4cf0045 0x1e3c01144518f72)) (q (w 0x6460c8802288b7 0x8a1a8c45506a1 0x129c011445d8f82 0x69e0d3802288bf) (w 0x8a230c54b0045 0x19cc01141db83b6 0x11ae3e7802288cb 0x8a242c76f0045))) (q (q (w 0xc9c011449b8bf6 0x9f613e8022864f 0x8a0eac1d50045 0x12ac011435586aa) (w 0x95e12b80228943 0x8a251c6bf0045 0x1f1401144a78e7e 0x12b63b280228957)) (q (w 0x8a262c6cf0045 0xeac01144cf8eda 0x134638b80228757 0x8a277c7f70045) (w 0x1d04011446788ce 0x13de3d5802289eb 0x8a282c75b0045 0x15cc011450d8e8e)))) (q (q (q (w 0xf1e22a83c68a27 0x8a231c4630045 0x1e7c011453d902a 0x106622a84188047) (w 0x1dfa0fcc45503f1 0x143a22ac4bf0986 0x14bc2df84bf8f52 0x1154111855f0a5a)) (q (w 0x88e1f280a10526 0x130e25282bd0a3d 0x14fe04b82930e0d 0xea2169c36305a5) (w 0x7c039454b876a 0x41c0f181eb0392 0xa7419f834500ba 0xc039401f8006))) (q (q (w 0xa76001875e80e7 0x48a19fc0030df1 0xc19641238006 0xb6600182d8865b) (w 0xcc22b1c0030ec5 0xc16d43318006 0xb5600182d485b7 0x4522b7c0030b9d)) (q (w 0xc11041158006 0x15ce00186a28443 0x28a0eac00303a9 0xc07040a38006) (w 0xd56001835481c3 0x138a1eac00307a9 0xc27b44e38006 0x162e001880a89ef))))) (q (q (q (q (w 0x20222cac0030f8d 0xc05b45ab8006 0x16c60018778816f 0x1f8219cc0030671) (w 0xc20e45b78006 0x36e06d824e8007 0xb2220ec7250fc5 0x12c09145b98246)) (q (w 0x116419745cb8046 0x163c2f98247050a 0x173606985570e16 0x9ea2e7c46d08c1) (w 0xfc308427b853a 0xbe4233800b04aa 0xf842594255834a 0xcfc0ac807288cf))) (q (q (w 0x1746107818282b3 0x13da2e9c2190a31 0x4a29ec53d015e 0x8ea2eac20d041e) (w 0x20c10145d98716 0xa44410821f0036 0x21c1f381028037 0x94c1378271038e)) (q (w 0x1ac2a4801b0aae 0x1b1435085e7056e 0x20e34784ff0522 0x21e23087830931) (w 0x118c10c84f5039e 0x63c0cb8103865e 0x6c1e5825e832f 0x1a842f3806b0106)))) (q (q (q (w 0x1a3c27f82910d8a 0x18e4025874c8037 0x181c2bb816902da 0x65c00d80cf0272) (w 0x19441228761031e 0x1a3c37381ff047e 0x1e40df401b80ea 0x1874098812f0586)) (q (w 0x18e4048811d01fa 0x1c8c10f827102d2 0x159437b856d1042 0xa4415383df0036) (w 0xcfc0ff823f0ca2 0x1b9c15a868f09fe 0x1b9c237845a80d7 0x1ad4097806100f6))) (q (q (w 0x1f8c1ba839705d2 0x1b4c2738735086a 0x1ebc30e833707c6 0x14a41ef83cb023a) (w 0x71c07e80850a1e 0x13fc137827103b2 0x15b436286a10bce 0x5a438f86e30b76)) (q (w 0x18e43cb816b02e2 0x1bdc10f80910e46 0x194414881ff0aca 0xcbc10c851a8107) (w 0x132c1c38396810b 0x33e3eb84e705d2 0x6fc025829d0591 0xfd426f411d84d2)))))) (q (q (q (q (q (w 0x5ae3f182ef0926 0x10d40b583ed03a1 0x27c369419789ce 0x25c30e829b032e) (w 0x87c08e80910c0e 0x1e5c0b4871f0dc6 0x159437b87230c72 0x1a3c0ff86510522)) (q (w 0xf423140838106 0x65e37385e5023b 0x63c0ff8639047a 0x7520e8c0830ec2) (w 0x11cc35a81d98e22 0x47423186e309b2 0x4760c786e7065e 0x1ca11ec2690f75))) (q (q (w 0x104c3ea84fb0e22 0xf7c1d686710a1e 0x13c41fe8373076a 0xb0e3c187e284bf) (w 0x53219bc4a9094a 0x9c403980fd0826 0x94c307868f0036 0x142c111861d0aae)) (q (w 0x1b4c04f84bf00d6 0x181c3c886db04be 0x1b9c23786b5047a 0xa442af852f0192) (w 0x14b42df846d0dc6 0x1d840c781d1023a 0x149c0ff8083048a 0x1e9c19b401b8ca2)))) (q (q (q (w 0x1ac00d80fd894a 0x97c369809f097e 0x157c29780c90522 0x181c3c886db09e2) (w 0x1b9c23786b5047a 0x14b42df846d0dc6 0x1d840c781d1023a 0x149c0ff8083048a)) (q (w 0x140c3f1401b8ca2 0x1274252835b0006 0x121c25984bb079a 0x181c3c886db0036) (w 0x11bc37386b5047a 0x1d840e8811d031e 0xc3c1e3401b8106 0x136c28087cb0826))) (q (q (w 0x3f4278800300e6 0x1d437384f1067e 0x181c3c880cb0db6 0x1a840dc81bb04d2) (w 0x1b8c0c780c90d8a 0x9143b0811d08da 0x6c0b4817103fe 0x6e328808303a2)) (q (w 0x1ed2035c43705b5 0x1072041c0a107ca 0x2861d584c90a06 0x11dc35a86e7010a) (w 0x6c1538471007a 0x21a065c1ad0bca 0x11b437382190756 0x21e00d82a70dc6))))) (q (q (q (q (w 0x2141d585030585 0xa9c37380fd8432 0xe520e8c01b023b 0xec2b183730152) (w 0x2dc1e08179030e 0x2a617484e700a2 0xc1ad85010fc5 0x156419b85670faa)) (q (w 0x6c15386e709e2 0x2de27887e88007 0x1b9c24e85011065 0x181c2e68608847b) (w 0x140c05b86db0f2a 0x2de0ff86e70522 0x9161b480d30e71 0x8f43f184930f41))) (q (q (w 0x11bc35a82450db6 0x18242ab870b0b1e 0x1e54303423d83fe 0x2de14880b7047a) (w 0x2a61db80a90fad 0x2a401d83c10fad 0xa9c31c80b70da6 0x18741f6816a8153)) (q (w 0x24404b8435019e 0xa44293821f02d2 0x33e30384e703fe 0xadc04d804101dd) (w 0x10042cd859d0a4a 0xe8c1b78371027e 0x7b40ca84590742 0x1c2c2c78543048e)))) (q (q (q (w 0x179c06785570abe 0x1b4c0ff86c50d42 0x34c1538639016e 0x21c0e880a90c0e) (w 0x106328801b0196 0x1ad41fe83b50005 0x1b4c02086db08de 0x18e404381d1016e)) (q (w 0x194400d82a70196 0x19f418686e68007 0x48c011401b8006 0x8e0d2825d0f7e) (w 0x12b2020c60f0c39 0x11c435a803d0142 0x1b9c15d84770bca 0xc33e801b0c72))) (q (q (w 0xa54020868e8007 0x6e37386510516 0x762020c2a10595 0xcbc39287e30a06) (w 0x1e9c17e4087807a 0x21c24987e30143 0x8642288461091e 0x2a62388087807a)) (q (w 0x19a427486390dce 0x32e2f280b78006 0x143c27f82970d1d 0x4fe13382cb019f) (w 0x1ad20b5c2970595 0x13bc1aa419588e6 0xcfc24c847f08fa 0x86407e84610f06)))))))) (q (q (q (q (q (q (q (w 0x74621e86e708da 0xb220ecc2070a0d 0x744403823d867e 0x19a437380cb04ce) (w 0x11c0df41d18006 0x13a40c2823b0baa 0xc33480cb04ce 0x32c0e886e28197)) (q (w 0x99c028815c8197 0x2d405380130bca 0x10f400186690196 0x4fc05b41d1832a) (w 0x1b6c39385890b7e 0x10d400884870c66 0x6c37387250ef6 0x18741f285d50122))) (q (q (w 0x13a405c86d30166 0x74437184370fe2 0x32c05a80a70026 0x2e42f680030cd2) (w 0x1b8c21b87f109d2 0x2d4053801303a2 0x4e00186690196 0x6e27588130475)) (q (w 0x19a427580a90c71 0x1e2c2ea40a78006 0x614131801b09c2 0x6e05380030cd2) (w 0x1ad407e84ef067d 0x1b8c373847308da 0x8ea00dc6e70036 0x29e106817704c6)))) (q (q (q (w 0x11b41a7819f08c5 0x2a6371801b0bca 0x2ce0bb819f0bf9 0x1ad2054c0a90dcd) (w 0x5f421c80b30b4e 0x1f5a05ac0030cd2 0x5f421b80b50ed6 0xc334801b0152)) (q (w 0x2a623886388037 0x60a05ac46d0dc5 0x98c150842f0c06 0x1ec42e88238816f) (w 0xcfc13e40cb84c6 0x119435a82d30dce 0x169423682dd05c2 0x122c06787430b7e))) (q (q (w 0x181c0b481850dc6 0xf9432882950026 0x1a3c27f801b0da6 0x3f60018669052e) (w 0x175437387590145 0x3f411d84d709ba 0x98c05b861d0196 0x1b8a05bc0030cd2)) (q (w 0x18e4373808708ea 0x3f631c84710197 0x140c0a483a70829 0x2dc07e413f8a3e) (w 0x21e04385e4816f 0x33a07ec60f022d 0x2d2067c61d07ca 0xc33480b709d2))))) (q (q (q (q (w 0xa0c15080ce822f 0x1ad40ea86e6819f 0x1b8c264845d08e6 0xc33480b709d2) (w 0x2dc27485e5022e 0x12fa05bc0030cd2 0x1c0c14a811787ca 0x28c37341498b76)) (q (w 0x112c3ae84d90e12 0x1944243848b0dc6 0x2dc119822f04c6 0x1b9a051c0030cd2) (w 0x3143f1864f081e 0xc8c00e84d90926 0x98c346844f086a 0x1b6c1fc8233045e))) (q (q (w 0xa5c34784ff0e86 0x16241c282dd0506 0x2a405180cf0b7e 0x4c30380b70122) (w 0x19a4150861d07ca 0x2d400d86d30006 0x2a413182ca8027 0x4e00186690026)) (q (w 0x69433e811d0485 0x1b9a051c013031e 0x17f40c1808b0012 0x11540a485650146) (w 0x1b8c14a83e50916 0x194405987310c8a 0x2dc048801b0da6 0x19a414b820b0026)))) (q (q (q (w 0x4c0cb40098006 0x2a617c82108117 0x1b9a045c0090115 0xa5c10581a90b86) (w 0x22c00186690012 0xbe407e86e68013 0x19a414b8009055e 0x129a004c0130006)) (q (w 0x12b432e82bb027e 0x8240d286e70432 0x22e00980030cd2 0x128437181d50329) (w 0x4c04384c909d2 0x28a043c0030cd2 0x118424381490aca 0x1b9c04380b30c8a))) (q (q (w 0x1944045867d040e 0xc334801b0da6 0x1a3c00980b70122 0x40c37340098012) (w 0x32a004c0090026 0x2dc116801304c6 0xe00480030cd2 0x26104825b0475)) (q (w 0x12ca009c03d0a45 0x60424a81e503e6 0xc2fa86e68037 0x22e2818158810f) (w 0x1f40f387890375 0x12743f1808b00f6 0x1f74259875d067a 0x60424a81291006)))))) (q (q (q (q (q (w 0x1ee37380870006 0x1ec37185cf0dcd 0xcfc236808480fb 0x124424b87e30a06) (w 0x1f403d86e30006 0x11b4277407d8dce 0x1b9c03e84730d6a 0x2a03dc07b0dc6)) (q (w 0x11c4230400b8b96 0xc03d8639092a 0xe373807b0bca 0xdcc1fe87b70c25) (w 0x8a41de87870076 0x19da03dc4e705d2 0xa4438386cd061a 0x1af404f87530c92))) (q (q (w 0xfbc365803a80fb 0x1ec1748229077a 0x3ac10d807d09ce 0x1f6001846f0d5e) (w 0xd34018c0310d99 0x1d44249807b0d7a 0x11bc35780eb0436 0x1f400185570b1e)) (q (w 0xc64018803a80f7 0xc61e1805106be 0x1804018846f0d5d 0x11c4318800300f6) (w 0x1ee23686c88063 0x11c431840318062 0x9f43c2851e80fb 0x86437d833f0432)))) (q (q (q (w 0xc18180310d9a 0x139c0c08484810f 0x3c00383008147 0xef400140b58022) (w 0x32e1df8002816f 0xa067c3f10005 0xfcc00140fd86b2 0x4761f780028207)) (q (w 0xa094c35d0005 0x1014001413f8812 0x56620380028293 0xa0c1c40d0005) (w 0x106c00141958816 0x6a61af8002832f 0xa0e8c3610005 0xf0c00141e786ca))) (q (q (w 0x82e1dc800283e7 0xa108c3bb0005 0xfa400142298766 0x8ce1f58002845b) (w 0xa122c4030005 0x107c001425f884e 0xa2e210800284fb 0xa15bc4230005)) (q (w 0x9a40054003884a 0x20e14980828017 0x12ea161c1f304bd 0x4fc2c0430f8352) (w 0x2e4158433789e2 0xc5c18881850316 0x14f4174843909ee 0x11ac366418b816e))))) (q (q (q (q (w 0x11cc36442b188de 0x2dc35782fd0562 0x79c19f43178452 0x864001834d8a3e) (w 0x9f21a7c3170d9a 0x159a1aac129023a 0x1ec1a74359845a 0x1e1c11680b480f7)) (q (w 0xd540d482e904fa 0x1ee03d84e7062e 0xcba1a7c22d0515 0xd3c05a858108de) (w 0x1abc18b83550d9a 0x11bc0cf407b80f6 0x30405781b90602 0x21c33081850442))) (q (q (w 0x21c13186608603 0xc0c1d282b0862f 0xac418b83008563 0x11dc31842b180f6) (w 0xe3a158c2b10603 0x1c9218bc3cf07ae 0xc5c05a811d0e92 0x139c05b82e90f0e)) (q (w 0xd3c15886ae869f 0xd6412f42b180f6 0x16dc188434f8352 0x2dc12282fb064e) (w 0x56405a43278352 0x12e421583e100e6 0x1ec29b831105ca 0x97a172c1a9016e)))) (q (q (q (w 0xc2c18b80b5023a 0x57205ac0b700f6 0x1d5c2728595044e 0x16dc1ec83cf07ae) (w 0x7d41c080b50636 0x6a405b84eb00f6 0x1ee0d484b905ca 0x6a403d83e10971)) (q (w 0x11cc23686310d5e 0x1ee15886c908ea 0x6a4018845b0d99 0x1ec33080870d5e) (w 0x16dc1f0850c80f7 0x13541bb837505b2 0x61436340b585d6 0x89e0d4845a83eb))) (q (q (w 0x6940dc42b18d9a 0x28441342e5830a 0x112c366821908d6 0x1ec01e81850bda) (w 0x1abc043866109d2 0xac435783010562 0xbec105831080f7 0xac423986ae810f)) (q (w 0xbd203dc07b0d92 0xa050c3190e56 0x11bc03d42b183a2 0x1abc348823c85eb) (w 0x1b34131818505ea 0xc7c033846d0bd6 0xc840328069063a 0x1f403d80310cc2))))))) (q (q (q (q (q (q (w 0x145409d403180f6 0xd0c1c487f909ca 0x10dc3bd844f0bda 0x6e40d5820d014e) (w 0xaf415d82631046 0x1960c284e9067e 0x45a033c3d70f85 0x16c14e4069851a)) (q (w 0x1f60e8831280f7 0xbf208bc1a509e9 0x37e28281a501be 0x10b20e8c195056d) (w 0xc4295423d8062 0xb3601882cc85eb 0xaaa180c0310a65 0xc415642ab8062))) (q (q (w 0xc2e0188428855b 0x1232189c0310e01 0x1dc18040318062 0x151440f84690552) (w 0x87c2ab870b0b66 0xcbc2e942a98402 0x1bac24787e48603 0x16218bc4750976)) (q (w 0x474291822d091e 0x9e61f08278863b 0x1004167857d0b39 0x34c1928285031a) (w 0xbe4272431f8132 0x161c18f43218412 0x8cc36c86230822 0x8cc30c43598792)))) (q (q (q (w 0x1644381841106b7 0x180a1acc6d906b2 0xc9c2a5435d8542 0xc9e1b982ff05f6) (w 0x1621afc1a90005 0x1e1c1b0c11d045a 0x171a1b2c2e907fa 0x1faa1b7c375045a)) (q (w 0xac21b8c4e7086a 0xbb402c8053048a 0xbec043831905ce 0x14e0d482790416) (w 0x1a0c33784e90641 0xd641e883d3018e 0x1c92176c03d0db2 0xc6602c866f09d2))) (q (q (w 0xc12f83cf018e 0xbb418c43598352 0xc0c01e86d9018e 0x15e40fd801885db) (w 0xe7406882cf006a 0x163c2978555073e 0x88c2ab855f0aba 0x27c229816d044a)) (q (w 0x92200cc65706d2 0x4c41538091035e 0x104431182a1058e 0x164429880e30e06) (w 0x1a0c06983250b2e 0x6433784e90642 0x121c24a807300ea 0xf6425c84bb0856))))) (q (q (q (q (w 0xc5c1ed815907ae 0x1b8417682b707fe 0x6b40d4827900a6 0xc0c01e86d901d6) (w 0x21a00cc1e108e2 0x6a410582fb0142 0x6600c8482806b 0x6a401e831d04bd)) (q (w 0x11d435d86eb016e 0x6600c847108ee 0x9e418e83590db1 0x14e0d4825f007a) (w 0x97c00183cf0acd 0x1834043c1a903e6 0x9e41b040a18032 0x2840f040d184be))) (q (q (w 0x1cc24f84b28143 0x14e0f9805281c7 0x15a08bc2f9022d 0x14720d7c48f0926) (w 0xd320f0c4f1027e 0x124402b41fb895e 0x8cc15b42cf892e 0xbb627f87148467)) (q (w 0x1b5436c846d0601 0xbee15b83d3092a 0xbea18bc1e70b71 0x1b64167814903f6) (w 0xb3e14f862c83f7 0xb1c19f81e70975 0x7ee0fd829f0db2 0x1b5217dc13f0751)))) (q (q (q (w 0x4fc001431988da 0x4fc17e431d8352 0x160422f819103aa 0x1e0c24c847d08fe) (w 0x1b64197821908c2 0x64618c81fb0f26 0x12640f3833f0755 0x118410c87830972)) (q (w 0xace15982c683f7 0x8642358309099d 0x140c25081d48613 0x1c94184848f00ae) (w 0x7560c8803d09d2 0xbf43d381af08c1 0x1b64235821903aa 0x52418041af8322))) (q (q (w 0x12cc0fb855a83ab 0xa5c38c43098896 0x19415f85aa8633 0x1960c282c9057a) (w 0x194190c4710c69 0x6460c881af0db2 0xc8218ec20b0639 0x6460d7819104c6)) (q (w 0x6be224833d0961 0x29605880a50afd 0x2c6274826703e9 0x17b20fac2670719) (w 0x7d42bf84370dea 0xdf4058818509d2 0x32c110432184ce 0xc8436c833d8172)))))) (q (q (q (q (w 0x8ea190c267030a 0x11cc375434d841a 0xe121c0c32106b3 0x99c0de438787ca) (w 0x158407d438980a2 0x1bac2368389033e 0x7cc13380510642 0x10ba028c3810d76)) (q (w 0xd7438e87290176 0xe1a133c2a104c6 0xf7c33c43218132 0xd7638183850eaa) (w 0x110c26088110615 0x7bc0b486570916 0x24404e8093046a 0x17c4150866306ba))) (q (q (w 0x1c0c028860d04c6 0xc8431140938b46 0x183438184730126 0xd435d409380a2) (w 0x1d54370847308da 0x188a04ec43d06fa 0x98c04e80990082 0x10204ec0510c1a)) (q (w 0x13f4287404184c6 0xb2c243831f0506 0x1aec01a830f0dc2 0xdf4341847308da) (w 0x98c0f7c3e5087a 0x15042c880510c1a 0x188c04e85890b7e 0x12e2049c0930082)))) (q (q (q (w 0xd4370409d8352 0xdf402086230822 0x1c0c21e80510c1a 0x24c17086bb08da) (w 0x1b842c48410846b 0x11b40f780350b7e 0x16442a080410c46 0x24c17086bb046a)) (q (w 0x1834131837d087a 0x1e8c121404180a2 0x1a541038775031e 0x61413184e90f1a) (w 0x121c03440938aca 0x1c0c2dd87750612 0x98c3c686950126 0x99c3118099030a))) (q (w 0x14430686eb09d2 0x188a020c6830082 0x20c42bf4069819e 0x13ac0a0871d0e52) (w 0x15401c813a8127 0x1a3419c819b086a 0x2cc13184eb0eea 0x277))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26297272802366881379311641),(1,14899937488),(3,128657491853445),(4,9002835366219215044756),(5,100616656592998),(7,128657491853459),(8,128657491853475),(9,1062975420436652134),(10,3136315816840481808389),(11,9003042556542897791145),(12,17045987353),(13,1031427680506323113),(15,66800715541046731430125701),(17,110513200898150),(22,73753182891143744275972296),(23,391859898503299079),(24,1837528577391214637),(25,10847144907794861588519),(26,1026938926769184870),(27,13423403111),(28,1144045712696524903),(29,14362927207),(30,15369789542),(32,1144014373058322517),(33,180757381578517295911472930836),(36,8449545644995675234437),(40,139650124816537),(41,1144040212923621478),(42,900803498022609028),(43,1053962173800874068),(44,139653681987788),(50,9408870903073757012071),(51,9076897086833958805682),(52,139652809531420),(53,125909316288644),(57,11678236816),(61,860290344776081549),(62,7969898772232433442952),(65,382851051860410397),(66,140204511314022),(67,1646745),(69,1148553159607959696),(70,100065961246871),(71,7859114700806403817619),(73,9371905359531524661417),(74,414377898989232147),(78,1949897),(80,2080809),(81,8707894644215175782502),(82,1144003376331301013),(83,1098977826223448212),(84,842274297670320230),(88,1031423831812808851),(89,99517145047142),(90,7859263345435784585318),(91,14564368585),(93,1144013822027341973),(99,14831755317),(101,14564368537),(103,14832803997),(104,9371977432520671756390),(106,7969822189595674222739),(108,102815948365981),(109,7010591510957521100953),(111,69218382699329952165290086),(112,7932928714643804110992),(113,129758143955088),(114,74356833941526190025367704),(115,12482740282),(116,963870386419859607),(121,18135842874288826065518600),(126,14027432137),(129,14832738461),(138,986391133604241540),(139,1071982617677865062),(140,959382731590189211),(142,14832804045),(144,1860053722890649650),(145,12819292304),(148,1712333),(155,777463219196383572383053914143),(157,345764938324580713651607995848209007313028),(158,12752216221),(159,17114587351),(162,1099004216314462371),(164,17114587355),(172,14967070879),(173,128451984121095870547787811),(174,101166412488840),(175,619040748739955635969471062170),(181,12550865077),(183,8449410519962276364451),(193,17114587295),(196,9003042556543971688621),(197,1031441426146566246),(198,10330424396301230874644),(200,14228562004),(202,14967038111),(203,14967087313),(204,900820542533476504),(207,92919941062758),(209,96218610196582),(210,100616656707686),(211,130854165962854),(212,1712329),(213,819750800901554279),(215,9003083094439317225677),(224,4482947375374922244462996266098833),(229,12550865053),(231,15772442726),(232,120960709165215),(234,140204511551590),(236,1860040527677186103),(237,9003074083390160969830),(240,140204511518910),(241,7564011842070027411589),(243,1712273),(244,8707921652069984215180),(248,1130529414847176891),(249,14564270233),(250,1031423831812808837),(252,1144045712696664167),(253,140203034771558),(257,983017480915911197966488092676),(258,10404346509172259651611),(261,14564384969),(264,14564384921),(265,101166412513413),(267,186923084324884),(268,17114718310),(272,69218973125745250625945748),(273,486435492557258781),(275,17114407014),(276,14564384981),(278,14832853205),(281,122060489228445),(286,31133492715769044853112836),(290,14967070935),(295,855785096552431766),(297,3383611),(298,84631596599094814731083796),(299,74357387276285060783947878),(303,14765719760),(313,8191340761509711233171),(315,855787295844155546),(316,129207985897574),(317,9224218816401005297808),(318,122060556402896),(322,1540278907021344790),(323,1108016365385072742),(325,14899970264),(327,11363442076524667445268),(334,12819325072),(340,14457078607547908909280440348271869958),(341,14610105065593773359110),(342,2324550987356571828230),(344,122060287844497),(345,12617998495),(347,14899970256),(352,1144019321196298385),(353,120960239345817),(358,462830544142487055252367311834356084015120),(359,12282405037),(360,441397847418904596),(361,905332389907341457),(362,108312768168068),(363,109412279795844),(364,116009349562500),(365,124805442584708),(370,8449437548707872841830),(374,3984911084076289925140),(375,1053968221517553861),(377,954878033391034500),(378,1841997538375368710),(380,16577388646),(381,9408947481861890392262),(382,14362935495),(383,16577650790),(384,140204511576166),(388,9372044997511271997604),(390,17114259625),(391,1933513),(393,262470491963644302907209203716),(395,14027260087),(396,102816686727349),(398,17114521801),(401,129757741613220),(402,12617996332616766644249),(403,118211795820646),(406,8191327264458147430550),(407,17114783846),(408,120407396073604),(410,15302459433),(411,17114685655),(413,1053962173263708200),(414,8449568153646822359193),(415,17114325136),(422,9002839869818506862740),(423,14497259721),(424,13423149159),(425,1053962173263970376),(426,122060287942861),(427,1144013823168233604),(428,17047519305),(429,14832853020),(431,14899937481),(432,139653682012373),(434,9372044993662042153161),(438,92919873961993),(439,1031444725688344777),(440,1031448574113259684),(449,1031426580591124525),(454,1031425481080250501),(456,990910679573102740),(460,10330559516384881221640),(466,122610110759111),(469,140203504681062),(471,125907236135081),(490,549711573879821040705686708372),(496,16040943718),(507,120409074098333),(520,1531271707766267929),(523,1144036915530088606),(524,139651466797159),(533,16040452198),(536,15053020601789300105250),(537,131404995551334),(538,134156191047844),(541,9003074083387744739430),(543,995415378645057565),(544,169328750534692),(550,1878047777414684692),(553,139649519951925),(554,3984911097820252364820),(557,17114464358),(558,134701919838310),(563,15839617126),(564,26297272793356932942602248),(565,140203102093414),(572,25691961333322227715981337),(578,1099008066819752038),(589,135255702159462),(593,1108011415703437414),(597,74357387343840704529055846),(609,17114579119),(610,75566313294082264026914918),(615,1099008066820014182),(616,1099004214770999398),(625,7859263336088862007444),(634,1108016365586137190),(642,1031433178601300070),(648,1148555909528281296),(649,1071982619825324134),(655,140203706269886),(656,936841641494454412),(659,1387138925357015076),(660,15089733908562725355524),(662,3449141),(663,3514709),(664,3547417),(666,11363577188362718978073),(668,1878068121400131634),(669,131403183644834),(671,1387138925356883993),(673,3514649),(675,3219739),(679,3514711),(681,3350823),(691,995415378913525961),(693,16624574865259053319356424),(694,3416379),(695,120409074065540),(697,108314177724548),(698,1053962173263740972),(699,2287662006658077589530),(701,1031423831544315944),(703,139648849559684),(705,12617965737),(708,3449173),(709,7416419880579332604062),(711,3383639),(713,3449175),(716,1144036915261628574),(719,1053962173935091798),(720,954852191243370580),(724,1053962173263806516),(726,1053962173263822902),(727,1053962173263577112),(728,73752592536779443454361757),(730,1396149973036736534),(731,1053962173867958469),(732,12349530256),(733,3416445),(734,936841640957542533),(738,9003078578194030895252),(748,604180331256179953477579325604),(749,8191345281055680061594),(750,1144052309028421790),(752,26296424243129542303260697),(753,905319193217540233),(758,73752924623208216073109636),(778,1540159),(779,60452969431751204641767452),(780,1277980),(781,101166412267559),(783,8154447273364238590130),(790,12617965749),(801,1531332185201221714),(805,1062944630822379665),(813,139650460254269),(814,1148519072331612310),(828,139652741382216),(831,17047027785),(834,1053967671761666148),(836,9371936884178422046868),(837,954846687443263509),(838,1031425481885687944),(843,75566940623001157109194899),(844,26296350433634148407255060),(846,12349513901),(852,8080529691580627656851),(854,1031427680908943508),(864,11400511223751936237593),(867,9002839869818506780819),(869,9003002018649968648388),(878,18135842811238431282331656),(889,12752101533),(890,905324691513966745),(891,3416373),(899,1387141674270367764),(901,3383607),(903,8707894628272794050705),(905,169328750534676),(910,9002857885867424686243),(912,12752216237),(914,1099004218328064201),(917,13960323269),(919,2793781),(921,18135916674775919785852948),(922,1031441423998886021),(925,9076798002144061595846),(926,3547445),(929,36876222386826011943870489),(935,14020074994553131016221),(942,135805525598372),(944,1396149973036736550),(947,788222854529573000),(948,8043699253277296402579),(954,125906229469350),(961,1949901),(963,134156191047876),(965,1031448573777354885),(970,12752068761),(972,8707786544080223502493),(973,12544168821175362166809),(974,10330505466592283009044),(977,1507391),(978,1067481769849749549),(979,140203706245335),(982,1396146124611698710),(985,129758144364715),(986,27808430166957159992410132),(990,10330568524683177787400),(991,905324691513983121),(996,9408970009754893353000),(998,12752183465),(1004,12550856873),(1005,17114267831),(1014,15369633997),(1015,15302459495),(1017,8117526762518536757381),(1021,8449581680390435315910),(1023,11363577188362450542621),(1025,15369633965),(1026,1112518865701937321),(1030,11363577188362450542617),(1031,1540314091527774278),(1035,936859234754240652),(1036,12618577296968697438233),(1037,69219342056131921282629764),(1038,130307430506668),(1039,26297272793356932942659609),(1043,130307497607301),(1045,8117409660680814149772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2445874,get4 s2445874 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2445874 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4ec0a0c46d0dd5 0x98c049822b045e 0x3042bf80b300a2 0x4ee02086d9015e) (w 0xe2c23681450dd5 0x8bc27580b30276 0x3042bf82630126 0x24e02086d9015e)) (q (w 0x61417883570475 0x2dc35d84730dd6 0x138c27583970726 0x4ee0c284348167) (w 0x2dc0a2c1a90acd 0x4ec37584730d76 0x2cc08e822d00b2 0x13ac04980a704c6))) (q (q (w 0x1dd2020c0410db2 0x1b62049c1850612 0x126437085c50e86 0x8bc11884d509f2) (w 0x6842c582510eea 0x7e401c82c500e2 0xc3c25c848708f6 0x14430680230352)) (q (w 0x1c6020820904b6 0x122c37584e90125 0x12043d94093890e 0x15403781e703a6) (w 0x67426981b702ce 0x304057857f01ca 0x82412d80510012 0xd62004c4eb0082)))) (q (q (q (w 0x1d0c36c8009030a 0x1aec028860d0736 0x195c04984ff00e2 0xd6435d40098d2a) (w 0x66401c84b88127 0x24c274813b05ca 0x1c4020825b00a2 0x79c0cc80e08127)) (q (w 0x82412d80510126 0x2437080710082 0x196c27f8041059e 0xc62004c6230d2a) (w 0x26004804104b6 0x10400482a10b05 0x10606386d88013 0xfd4020405187da))) (q (q (w 0x2ec337805100b2 0x36414c812d1056 0x15fc0f180588083 0x10413a810b021e) (w 0x36414e805b0532 0x1c624881e880a3 0x24e05b836104bd 0x162053c1a90585)) (q (w 0x1740e6857f0d52 0x3643cc81eb03ca 0x42c00f857e815f 0x7e087805901b2) (w 0xa6413b81dd0081 0x2ba028c051003e 0xa64028864b053a 0x7c093804080a3))))) (q (q (q (q (w 0xf5403d812c8083 0x1641e883cf0082 0xa6400f8051068a 0x1ca020c689003f) (w 0x7ac0e4834100fe 0x15fc01481e3003a 0x17c099810b020e 0x15bc13d405181b2)) (q (w 0x43c415805b00ba 0x10402880590a12 0x1c200fc299003e 0xccc3b4857f00ba) (w 0xa6406c801f0656 0x63c3d18760803f 0x119c02c40418426 0x12542594051904e))) (q (q (w 0x17408982a480bb 0xde408483b10866 0x53415b812900a2 0x162028c2ff032a) (w 0xadc1a4805d848a 0x79c03f82790976 0x68c0d9805100e6 0x1cc25781d080a3)) (q (w 0x10ac01080450646 0x1b8402885130376 0xa9c06480d3058e 0x19bc0ff8761048e) (w 0x116134860d030e 0x144c12284af056d 0x11a419186e1104e 0x63c0dd803f0042)))) (q (q (q (w 0x155c3858187008a 0x19bc134860d101a 0x974341866f018e 0xf43c586d90012) (w 0xa9c23c8682808b 0xb240c781a50c1a 0x19bc0228213071a 0xf43c586d90012)) (q (w 0x1a5400f8622808b 0x146144829308a6 0x116004866f008a 0xda429484310a71) (w 0x1b840b88155038e 0x844220826f0db2 0x35437b856d0196 0x15fc03985650102))) (q (q (w 0x63c0cf81a30ec2 0x19bc0ff86ab0be2 0x1b62038c4ff0012 0x32c2a38121040a) (w 0x3dc2a885530862 0x7140198157038e 0x16d413780c90272 0x155c38582530ec2)) (q (w 0x5e410e8577014a 0x13fc03881b902d2 0xa8c34a82c10cae 0x6b421e811b0396) (w 0xb2415382cb00a2 0x19bc34181ff04d2 0x28c17940338012 0x1c624a83af1006)))))) (q (q (q (q (q (w 0x1fc25d834900c5 0xa9414e81e70096 0xb24165803300e2 0x2413480530016) (w 0x1dc156400b808a 0x150c0c680ef0e66 0x7b404b87070abe 0x69405440338482)) (q (w 0x98c2fb404584ba 0x5940dd405384ca 0xcc42b7815f04fe 0x2b405e805b00f2) (w 0xccc08781310266 0x79c15b84170bba 0x33c16382b3053a 0x9ac05f813080e3))) (q (q (w 0x97c20b80cb021e 0xb1c14e81e7056e 0x1c40e580cf0566 0xadc0a5841680e3) (w 0x97a03bc3290252 0xf1203dc0b70352 0x28e15b828b0352 0xbea054c37705b1)) (q (w 0x2be114837309e2 0xb22059c0fd04bd 0x12c09180bb84c2 0x2fe1258794817b) (w 0x18c03bc34700ed 0x98405e81be8183 0x12c091824e81ab 0x36606a82610362)))) (q (q (q (w 0x14840ef81250181 0x3d40148583062e 0x48c06a826101b2 0x36613080f48183) (w 0x15fa070c1c104bd 0x98407c40e5861a 0x2fe05f81bc81df 0x32e065826101de)) (q (w 0x57206dc2b901b5 0x2fc06c40f584c2 0xa606a82610052 0x85406b865d0db1) (w 0x3d406580290b42 0xc5c290402984c2 0x2fe06a826103be 0x29406a822f0549))) (q (q (w 0xaec091819d017e 0x160c06c80bb055e 0x9601285bc814b 0x984052824b0591) (w 0x16e40f38024814b 0x9613080d501ca 0x13b415b8067082d 0x148403b80630256)) (q (w 0x3042c18123049a 0x58c18682c9062e 0x5840ba817902ee 0xa41be80d5000a) (w 0xa6052826101b6 0x197405280c1049d 0x9410a826101ae 0x84407740258052))))) (q (q (q (q (w 0x9605e802501ba 0x3ec070812704bd 0x203a014c04b00fe 0x178c03e80f905ee) (w 0x1efc091404b80e6 0x122c3a1406784ba 0x207423d85b680ef 0x6a418784b90622)) (q (w 0x12ec23d81f880fb 0x2ee0f380a58972 0x48a05ec363102d 0x2dc03e40bf8832) (w 0x62c01d87fa80fb 0x1b2a060c1a9016e 0x11bc32340cb8452 0x2dc239864681ab))) (q (q (w 0x124c1a18653071e 0x4a415b84db0a22 0x33c03d40d7823a 0x19e0d2806681b3) (w 0x134025864301f5 0x12e1b481f300de 0x11dc23882270c8d 0x15d2026c6250cae)) (q (w 0x11bc10c87a70f06 0x36e19b831d0c8e 0xbf4237846b03f5 0xa40f980dd8c8e) (w 0x9a4164833f03ce 0x192014c04d01b6 0x28c063864104c6 0x194c24985750292)))) (q (q (q (w 0x116c25c847b08da 0xdf406e81a9061e 0x37640c80a280cb 0x36c026802900c9) (w 0xf422740298cae 0x140c06b8574809b 0x19604283ab0992 0x176a042c22d0ae9)) (q (w 0x8a4122832d011a 0xa6c038408d86ea 0x35e05b836e80e3 0x36e1b982290725) (w 0xcdc1aa808504f9 0x2161da81a9027e 0xcfc070c1e70971 0x195c06a821900ca))) (q (q (w 0x124c01d801280cb 0x2140d485750ff6 0xba405b80d70f0e 0xec03e401389ce) (w 0x19432b80850026 0x195c032801303f6 0x19605b834e8027 0x4e00980290c99)) (q (w 0x4a014c2290e75 0x694255407d8532 0x604009408581be 0x1c00782d681ab) (w 0x5ec00940df8022 0x3be24a801281cb 0x6ba07ac13f0601 0x82c01d40f78926))))))) (q (q (q (q (q (q (w 0x2fc03340f98636 0x2bc18e803680cf 0x2fe0c88664815f 0x19ba07dc69d0025) (w 0x1eb412482a703c2 0x41e0c2822081fb 0x1eb2042c2f90109 0x42e01985570e16)) (q (w 0x4a087c29f0025 0x5fc00941138546 0x48624b8012823b 0xa92092c4910025) (w 0x17c009412783ae 0x4ae0eb81d280bf 0x18a030c1d700c1 0x16c009406383ae))) (q (q (w 0x4b60eb853a80b7 0x4a09cc6f30025 0x1344009413b8312 0x5561d780128297) (w 0x4a0abc8030025 0x6c009415d8fe6 0x57e0eb81fa8037 0x4a00fc01f0025)) (q (w 0x201400941618e42 0x29605282c88027 0xaa20b1c10d025d 0x17642274165813e) (w 0xc617a803082cf 0xa4c1c2872f1019 0xd920b8c09f07ca 0x364311417589ce)))) (q (q (q (w 0x124c0ed40d9812e 0x5d43c380590076 0x139c17487fb01ae 0x17a06bc0b70352) (w 0x7406186dd02e6 0xe441a583770122 0x3ac1b08059071e 0x12c200ec03f0436)) (q (w 0x35c375801d07c2 0x7605b81a90636 0x24404b80690721 0x484092805880bf) (w 0x7402f86dd02e6 0x2dc0d4831b007e 0x12d200ec0d70dd6 0x69c05484e508fe))) (q (q (w 0xf840e782f90ae6 0x2d4034839280bf 0x1a6431f8091012e 0x16dc02f868308ea) (w 0x2dc0d4801d05d6 0x7637080d70dd6 0x1a6202fc0d70281 0x11d431f406981b2)) (q (w 0x1a434181a5016b 0x1a606b86eb0936 0x1a41b080b300b1 0x2dc02f801d098e) (w 0x6a4049401d8dc2 0xc9a00ec01d0666 0x35c375801d08da 0x17e0898134803b))))) (q (q (q (q (w 0x74034c4730d75 0x1cc00d826a8167 0x4c402d81430246 0x44c165813900be) (w 0x39423784848037 0x57400d80ad0afe 0x86c07580cf0226 0x18fa00dc0ef09ce)) (q (w 0x150c3ce846f0296 0xabc0b0405b8abe 0x1c4c38386950d06 0x6c311809700b6) (w 0x1bac273801d0d76 0xfdc038405b8166 0x24404b80db0c46 0x18fc237804480bf))) (q (q (w 0x1c1c112868302da 0x23434c86e0808b 0x18fa046c0eb0d06 0x23415787cd0086) (w 0x123c1b0805900be 0x139c00e86bb0926 0x17e02d80b30dd6 0xbbc08a856f0501)) (q (w 0xf843c5812d03e2 0x11bc01e843b099e 0x12cc25d81e7053a 0x7435d80430c7e) (w 0x16c05986eb09ce 0xabc09e404380be 0x188c06780db00e2 0x139c0218091012e)))) (q (q (q (w 0x38a021c0b30dd6 0xbbc15b848f03ce 0x1543b3405f882e 0x15fc0f3817900e6) (w 0x17c1ed810d0466 0x36c39a8119072e 0xdc2046c4e7019e 0x4142bf843702f2)) (q (w 0x23639a808d0212 0xe8a061c1290fd9 0x150c2a780f1060a 0x63c06987ad0ad2) (w 0x111c26281bb0d06 0x177424783970072 0x12ec25c83ff0b32 0x1b40f38079056e))) (q (q (w 0x234097806100de 0x33c39a80db0dc2 0x3ac04880970c46 0x11dc31f80c309ce) (w 0x141434140798d76 0x23637082fd0d32 0x1cc02c81a30935 0xcb40f38195048a)) (q (w 0x8a41b982ff01a2 0x3b423780c9011a 0x1e410f855f0a86 0x11dc100863f0186) (w 0x1bac02d80430d2a 0x7600e86bb0166 0x10e21581a309e9 0xb408684c907b9)))))) (q (q (q (q (q (w 0x126c257825700b2 0xbfc01e85130376 0xa9c084814c80b7 0x1a0c247876100b2) (w 0x63c21981a50966 0x65415b83b100b6 0xada03cc2ff0186 0x1760f3827900ba)) (q (w 0x188c021807900e6 0xbfc1b383df07ca 0xc1c046879b070a 0xfc06186bb08de) (w 0x155c385820101e6 0x150c07680c90a5e 0x1b6404f85350abe 0x8f40114091803a))) (q (q (w 0x33416880150d06 0xf8c33c836902ca 0xbb406382170e9e 0xc0c187848709fe) (w 0x14bc2df80ed0122 0x3cc2af852d0a86 0x27c2f882010a6a 0x1a0a00ac01d0db2)) (q (w 0x8c33c8091903e 0x2ce35d801d0db2 0x11540b4836d01e5 0x7dc31183e50446) (w 0x2cc0fc8039027a 0x12e4243848f018e 0x27c35d81a9061e 0x5434a801d0db2)))) (q (q (q (w 0x4f402e829c8073 0xe141ef83e50c46 0xe642378307011a 0x27c2af85430a5e) (w 0x1a5400e86d90186 0x17601c8303002a 0x114341807d0b05 0x1a5401c805d101a)) (q (w 0x7436c809f002a 0x8c04886e0802b 0x11cc35d846d006a 0x7436c80150dd6) (w 0x5b400f8694802b 0x7e00c863e803b 0x1c4c00e4015802a 0x14400a401d844a))) (q (q (w 0xd6004801e802b 0x5600a80398cde 0x1aec247846f08cd 0x31c36c80d706c2) (w 0x2433f40398072 0x10e0218072808b 0x2840f382ff0c7e 0xf6c08482330146)) (q (w 0x1340158027025e 0xf401c80eb0bda 0x123c02c837d0606 0x9141e240278926) (w 0x10a015c25f056e 0xaa437082ff00f2 0x1a0c14d80890d2a 0x18408b8133025e))))) (q (q (q (q (w 0xac0f384af00aa 0x61c2bf837b021a 0x1c2c050863f02f2 0x9c0b482250aae) (w 0x3ac249848f00b2 0x27c02880390be2 0x4ec31180350cde 0x9e1be8303007a)) (q (w 0xf401380c30059 0x18fa013c30306fa 0x7434186950fb2 0x7602887070e26) (w 0x186a016c25d04a9 0xa9c160876100aa 0x1060e582c90082 0x16c064818f01f9))) (q (q (w 0x65415b866f00f2 0xc8c25785128087 0x1540da81b30042 0x1cc0ca82b70086) (w 0xac02c40218186 0x374370404384f2 0x10402181e70042 0x1174061802d0d06)) (q (w 0x18fc01384c9099a 0x163c2a180a108de 0x742ab855f0e16 0xc0c01a866f013e) (w 0x188c1be803901d6 0x86360880c803b 0x8e011825d0149 0xffc0108683003e)))) (q (q (q (w 0x6a433782b700a2 0x7435d8679006a 0x8c31f401d8072 0x163c19280a10d06) (w 0x104415b858507fe 0xe435d86790352 0x64c0ad4023803a 0xc4c16681690386)) (q (w 0x143c24384890646 0xdac29785bf02aa 0xb8c16f84bd0982 0x157c2ae852d05ba) (w 0x7fc40681710106 0x11bc31f802d0d06 0x113404a854108ee 0x8c022866f00a2))) (q (q (w 0x53c0a8809907ca 0x5435585f1003a 0xb1c0a3808e803b 0xf74093838b09ba) (w 0x4440ac85db0516 0x10ac0f3800f00e6 0x12ec2bf80a907c2 0x24267843b0966)) (q (w 0x1e2c273814b0186 0x5641394023807a 0x1cc2bf80c9054e 0x68c0cf87ad0ec2) (w 0x9e02a81bb031e 0x8a401f87bd0dc1 0xe40f3825f00fe 0x49a016c01d0db2)))))))) (q (q (q (q (q (q (q (w 0xa9c01982c704da 0x1b8406985e10f5a 0xb401384470196 0x18c011848f00b2) (w 0x11bc01e814b0f16 0x155c2af870b0a86 0x17c408d80970e0e 0x35c35d84e70072)) (q (w 0x30c075801d0db2 0x8e004866f00a2 0x6ea013c0ad02c5 0x17a016c179033e) (w 0x8a41cb812f020a 0x2a42d880ad004e 0x154030802d0afe 0x1cd406180d709ce))) (q (q (w 0xaac09b8152804f 0x1c1c04d82030a9a 0x1eb42b286f70ada 0x23c26b84a3031e) (w 0x13fc0ff8081015a 0x5bc26b84a2805b 0xb42bf8179033e 0xf6c06986950256)) (q (w 0x105c370807101d2 0xadc13c8229074a 0x1bc03681e704be 0x17c4075802700ea) (w 0x8fc01c80150d56 0x188c00d873500a2 0x1b6406b86bb0046 0x11bc004866f003a)))) (q (q (q (w 0x7436c80d70d76 0x2ec0424015803e 0x18fc12e87cd0246 0x35c00a86830032) (w 0x1a200ac01d0db2 0x1bac12e82c900ce 0xffc0104019802a 0x1b6406382b70cf2)) (q (w 0xc3c25c847b0126 0x1a0c03483030352 0x14400a86eb0032 0x1bac05a80090cde) (w 0x22c1fd4009802a 0x26004860c8033 0x2200dc0a10c7d 0x28431f8683004a))) (q (q (w 0x7e0678618803b 0x11cc375846f0015 0x2400d80870d76 0x18ea005c1d50013) (w 0x18bc239835108d6 0x79c09480188037 0x844001828b0986 0xc200cc4f1027e)) (q (w 0x143c0e2810101fe 0x15c42df826f04e2 0xbf400d402189fe 0x16242c9804b0037) (w 0xafc19f80750042 0xa0c2e4862b054e 0xb2431b820707ca 0xdf43ed86270032))))) (q (q (q (q (w 0x18a41508619021e 0x14c2fb8009052e 0x140c07b833a8033 0x86431d84d90992) (w 0xcdc1a8847301ea 0xc7431780090c6e 0x6a010c6370012 0x121c31d8015061e)) (q (w 0x841cd874300ee 0x186431484ff0032 0xa0c08782a1052e 0x661508618802b) (w 0x7611f87db0039 0x6c004402184b2 0x5431a8229016e 0xc041aa87c88047))) (q (q (w 0x9609f8337015e 0x2401283030035 0x6e00a86350046 0x30431d846d02bd) (w 0x24012801b0c5e 0x8c08780150c6a 0x6e0a48008802b 0x27c1b484550f69)) (q (w 0x11b4238863a8047 0x1b44069867a804b 0x82c1228002804f 0xb609e86188007) (w 0x1caa018c13f0011 0x3bc00940358252 0xe60f9835e8027 0x59a01ec28905d9)))) (q (q (q (w 0x13cc004404189d2 0x11627880088087 0x22025c5010011 0xcbc004404d8a06) (w 0x15628b800880a3 0x2202cc5150011 0x1274004405b8432 0x17e252800880bb)) (q (w 0x22030c2bb0011 0xaf40044067856a 0x1b615f800880d3 0x22037c1830011) (w 0x146c00440718a3e 0x1de28e800880eb 0x1862004c5190011 0x2ac30c40798212))) (q (q (w 0x1fe081861880fb 0x312031c11b00c5 0x46c09340818236 0x21602e84b68107) (w 0x12e2044c03505a5 0xd407c408b80b6 0x6a40398089009e 0x13e0378072806b)) (q (w 0x12c044c0df050d 0x23602884d9009a 0x23e021806100ed 0x1ca048c0190595) (w 0x54165406980d2 0x10e02180088127 0x23400580510111 0x240cb84b88113)))))) (q (q (q (q (q (w 0x1b4034409580a2 0x6143d2811c80d3 0xcf4035881a80db 0x6fc37a86c7008e) (w 0x11c402d404789d2 0x11ec03680468137 0x11c04d8092808f 0xd1423d80fb0f4a)) (q (w 0x16c238857a808f 0x1c007806b06e2 0xd1407d87a5045a 0x10fc048400788f6) (w 0xcc40be834c80db 0x52040c4e90102 0x16c0d5877508e2 0x3ec3d2801d00be))) (q (q (w 0x8dc00ec47b068a 0x11ec07d87a509d2 0x36107800d068a 0x111434b80590591) (w 0x3ec3d284e9001a 0x11ec003806d07a6 0x74165400d868a 0xd6c0068081000a)) (q (w 0x1e94023800700da 0x1623d834501f6 0xd42003c47100a5 0xa3400086370006) (w 0xb1c15380670c52 0x189a000c471002a 0x16c003800108e2 0x141318259095e)))) (q (q (q (w 0xcea000c19106b6 0xd1400080078136 0x6002826308f6 0x98c000822d000d) (w 0x61a2847b000a 0xa2002c46f06a5 0x5aa003c031008a 0x114004400d84c6)) (q (w 0x12c1a9401d8062 0x31c32f4029809a 0x16c0468094808f 0x11a029c3450fde) (w 0x11e02d800108de 0x166358822d06a5 0xd1402d804708de 0x2a023c053091e))) (q (q (w 0x123c02c83d308de 0x222036c34500a6 0x4400782db08de 0x164023806d104e) (w 0x1661a28053091e 0x143c27f80670d0d 0xb7400b835080db 0x16243ff837f0cbe)) (q (w 0x1b42e085bf0e7a 0x11bc33a86b306d2 0x7426984c7052a 0x2c03880090086) (w 0xf7c1e783d306b6 0x11c02980ef090e 0xd14002800980b2 0xb6c0448053091e))))) (q (q (q (q (w 0x244138011001e 0xd14029848f008e 0x15a004c09d000b 0x159c2d480b7018e) (w 0x11ec00281a9068a 0x91a005c0090002 0xa1414a845908aa 0x19ac385858f01de)) (q (w 0x264208846d0b0a 0x199c32c85f901a6 0x3e24383df018e 0x9c2f0803d0215) (w 0x1814149868b0a7e 0x1b4405f85df0cf6 0xf7c0478003001e 0x402d81a9090e))) (q (q (w 0xe41ad822d07a6 0x24002800b079e 0x2602d80748003 0x22005c03100ed) (w 0x14402d8069011a 0x940d4808a8013 0x22007c1ad066a 0x16c25c878303ce)) (q (w 0x3e007863a8013 0x23a008c055056d 0x1a403b40178036 0x9e033802c804b) (w 0x1ada016c0610f99 0x28a01cc00908de 0x1a1400d800300f6 0x409281210586)))) (q (q (q (w 0xe01c830f0352 0x1e9401a806f056d 0x6a4000847b00be 0xe4004830f013a) (w 0x72001c00f0006 0x592007c04b00ba 0x16a200ec09f005e 0x154070402f8036)) (q (w 0x11b4004403580d2 0x5431640038006 0xf602f809c8073 0xf72005c0450015) (w 0x25c147404380f2 0x3ea023c5ff0cea 0x17c259405184c6 0x134122807680a7))) (q (q (w 0x98c0484055808a 0xa4c30a85e080b3 0x5e026801680b7 0xa026c4e70005) (w 0x13a4001406185ce 0x1b60c2800280cf 0xa03ac0ef0005 0x124c00140798896)) (q (w 0x206227800280f7 0xa044c48f0005 0x1ab4001408b8e4a 0x23e1c18002811b) (w 0xa024c0490005 0x1dd400140918eba 0x25e2f68002812b 0xa04dc70f0005))))))) (q (q (q (q (q (w 0x1a34001409d82ae 0x2860588002813f 0xa052c1f50005 0x35400140138026) (w 0x2ae08380028153 0xa020c0410005 0x10d400140ad8186 0xe0358002815f)) (q (w 0xa2a035c1a90139 0x8e2058c01b06b6 0x22a03ec20f00fa 0x1ca045c4d90992) (w 0xbc15b405380a6 0x6a4000808900f6 0x6c02b402f861e 0x4044807b056e))) (q (q (w 0x15e032830f0352 0x16bc2d6801d0b3d 0x82c013801b01ce 0x22403d82b704be) (w 0x31c148830f0352 0xcea00ec06b00ae 0x5c18780ad0112 0x5e017801d005a)) (q (w 0x5c00ec4710011 0xd601a82c6802f 0x41ad80850675 0x6a401a82b700fe) (w 0x5c00e801900b2 0x7cc0a280a6802f 0x5e00b81f30162 0x12c1d4808b01bd)))) (q (q (q (w 0x1a402a800b09b6 0x82c01880450562 0xadc05e804e803b 0xc3c024807b00c6) (w 0x6a40358017007a 0x8c243830e8063 0x11c401886370bee 0x7401d802f018e)) (q (w 0x1ac14a805707ca 0xc2011c009002e 0x10fa000c30f0002 0xa9c07380610c3e) (w 0x9240ec831503fa 0x115c01f80a3048e 0xe843de83ff08b2 0x1c2c2c78531064a))) (q (q (w 0xda406985850b1a 0x18dc00a86270822 0x1ac14a81a90072 0x26400e803b0002) (w 0x11c400480170322 0x11c42fb40158012 0x7401d8001002a 0x21c03280230012)) (q (w 0x4237865e8003 0x132403c40158012 0x14c037807709b2 0x4c05481e700d2) (w 0x18ba009c075013a 0x24009800108de 0xadc25780908027 0xd4c00d807100ee))))) (q (q (q (q (w 0x10c0394017815e 0x17402f81e706a6 0xd9c1ff8071056e 0x1eb422c83a10746) (w 0x2c359870b0b1e 0x5a00ec0090052 0x742ab852702d2 0x594358804d003e)) (q (w 0xa4400586b301a6 0x4200bc0290bae 0x79c25d84b9000a 0x1a1c00b800580d2) (w 0x4600080ad004e 0x1eb4041826d0065 0xa44069805b0bc2 0x31c0f3802a802f))) (q (q (w 0x3c358806906a6 0x5c35980070016 0x4402385570e16 0x17fc2eb86750052) (w 0x240568001006e 0x160008004801f 0x4c00a846f001d 0x41a8802d0012)) (q (w 0x3e00484710012 0x9a4002c0050591 0x3c004800106a2 0x1c7403e8616801f) (w 0x19c0008263011a 0x102008c00f0032 0xb5405c80ab041a 0x2940018081012e)))) (q (q (q (w 0x28403680670002 0xe00782650126 0x4600080110c5d 0x4317800d0d0d) (w 0x26c0124013801e 0x3c131806d0122 0x34c00586b2802b 0x2e1218247054e)) (q (w 0x34c078811f0ad5 0xf940c880070d66 0x15a42dd85430a1e 0x54243800b0aca) (w 0xfc01483530036 0x2b410384ff031e 0x25404f8051011e 0x1b40068263015e))) (q (q (w 0x18bc2ff80110026 0x40078067006e 0x98c00240078012 0x11bc0034005801e) (w 0x1e00484710012 0x1600380050c4d 0x400384770ce9 0x242388003000a)) (w 0xf0042 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h52 h56 h58 h59 h60 h62 h64 h80 h88 h96 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2445874 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),(R (R Z2406 u48 48) u63 63),Z3949⟩,⟨Z387,Z1499,(R u101 Z2736 101),Z4045⟩,⟨Z609,Z1817,(R u121 Z3142 121),Z609⟩,⟨Z903,(R (R Z2140 u44 44) u58 58),Z3665,Z903⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1312 u28 28) u58 58),(R (R Z2484 u80 80) u128 128),Z3975⟩,⟨Z459,(R u96 Z1538 96),(R u120 Z2837 120),(R Z4089 u48 48)⟩,⟨Z687,(R u37 Z1880 37),(R Z3262 u128 128),Z687⟩,⟨Z948,(R (R Z2194 u44 44) u59 59),Z3774,Z948⟩⟩,⟨⟨Z152,Z1358,(R u52 Z2553 52),Z3999⟩,⟨Z486,Z1605,(R u57 Z2926 57),Z4116⟩,⟨(R u71 Z742 71),(R u101 Z1934 101),Z3433,(R u71 Z742 71)⟩,⟨Z1023,Z2264,Z3879,Z1023⟩⟩,⟨⟨(R Z296 u69 69),Z1428,(R Z2641 u116 116),Z4023⟩,⟨Z538,Z1726,(R u121 Z2943 121),(R Z4146 u63 63)⟩,⟨(R u65 Z845 65),Z2055,Z3570,(R u65 Z845 65)⟩,⟨Z1122,(R u62 Z2335 62),Z3922,Z1122⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1265 121),Z2414,Z3954⟩,⟨(R u65 Z415 65),(R u62 Z1507 62),(R u62 Z2762 62),Z4055⟩,⟨Z629,Z1845,(R u121 Z3150 121),Z629⟩,⟨Z909,Z2152,Z3710,Z909⟩⟩,⟨⟨(R u65 Z69 65),Z1319,(R u57 Z2493 57),Z3983⟩,⟨Z470,Z1564,Z2847,Z4094⟩,⟨Z697,(R u101 Z1891 101),Z3327,Z697⟩,⟨Z964,Z2217,Z3830,Z964⟩⟩,⟨⟨Z183,(R (R Z1366 u28 28) u59 59),(R Z2588 u116 116),Z4006⟩,⟨Z493,(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R u121 Z2931 121),Z4120⟩,⟨(R u71 Z749 71),(R u101 Z1941 101),Z3446,(R u71 Z749 71)⟩,⟨Z1051,Z2276,Z3899,Z1051⟩⟩,⟨⟨(R u7 Z316 7),(R u96 Z1437 96),(R Z2645 u116 116),(R Z4027 u48 48)⟩,⟨Z544,Z1752,(R u121 Z2981 121),Z4153⟩,⟨Z864,(R u57 Z2067 57),Z3578,Z864⟩,⟨(R Z1126 u88 88),Z2356,(R Z3926 u48 48),(R Z1126 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1274 121),Z2424,Z3961⟩,⟨Z440,(R u62 Z1518 62),(R u120 Z2783 120),Z4059⟩,⟨Z638,(R Z1865 u116 116),Z3251,Z638⟩,⟨Z926,Z2165,Z3718,Z926⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1332,Z2511,Z3988⟩,⟨Z477,(R u96 Z1581 96),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4105⟩,⟨(R Z701 u80 80),(R u101 Z1898 101),Z3339,(R Z701 u80 80)⟩,⟨Z999,Z2222,Z3854,Z999⟩⟩,⟨⟨Z187,Z1389,Z2592,(R Z4010 u48 48)⟩,⟨Z500,(R u37 (R u1 Z1677 1) 37),(R u121 Z2935 121),Z4132⟩,⟨Z769,(R u101 (R u71 Z1988 71) 101),Z3500,Z769⟩,⟨(R Z1072 u69 69),(R u101 Z2307 101),Z3906,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z330 71),Z1470,(R u60 (R u52 Z2656 52) 60),Z4034⟩,⟨(R (R Z571 u28 28) u44 44),Z1758,(R u121 Z3037 121),(R (R Z571 u28 28) u44 44)⟩,⟨Z881,(R u57 Z2080 57),Z3593,Z881⟩,⟨(R u71 Z1169 71),Z2368,(R Z3937 u63 63),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z1280 121),Z2462,Z3970⟩,⟨Z453,(R u96 Z1528 96),(R Z2804 u126 126),Z4083⟩,⟨(R Z651 u69 69),(R Z1869 u116 116),(R Z3258 u128 128),(R Z651 u69 69)⟩,⟨Z940,Z2169,Z3752,Z940⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1337,(R u121 Z2525 121),(R Z3992 u48 48)⟩,⟨Z482,(R u96 Z1585 96),(R (R u120 (R (R Z2910 u88 88) u116 116) 120) u128 128),Z4109⟩,⟨(R u7 Z716 7),(R u37 Z1910 37),Z3385,(R u7 Z716 7)⟩,⟨(R (R Z1018 u88 88) u116 116),Z2254,Z3873,(R (R Z1018 u88 88) u116 116)⟩⟩,⟨⟨Z285,(R u96 Z1421 96),(R u52 Z2604 52),Z4017⟩,⟨Z523,(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),(R Z4139 u63 63)⟩,⟨(R u1 Z830 1),Z2048,Z3564,(R u1 Z830 1)⟩,⟨Z1083,(R u101 Z2316 101),Z3916,Z1083⟩⟩,⟨⟨(R u71 Z361 71),Z1495,(R u37 Z2719 37),Z4040⟩,⟨(R Z597 u80 80),Z1788,(R u121 Z3041 121),(R Z597 u80 80)⟩,⟨Z894,(R u121 Z2102 121),Z3644,Z894⟩,⟨(R u71 Z1175 71),(R Z2378 u126 126),Z3942,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1244 57),Z2409,Z3950⟩,⟨(R u1 Z389 1),Z1500,(R u101 Z2742 101),(R Z4049 u63 63)⟩,⟨(R Z621 u5 5),Z1818,(R u121 Z3143 121),(R Z621 u5 5)⟩,⟨Z904,(R (R Z2141 u44 44) u58 58),Z3670,Z904⟩⟩,⟨⟨(R u65 Z66 65),(R Z1313 u58 58),(R (R Z2485 u80 80) u128 128),(R Z3979 u63 63)⟩,⟨Z460,(R u96 Z1540 96),(R u120 Z2839 120),(R Z4090 u48 48)⟩,⟨Z688,(R u37 (R Z1888 u5 5) 37),Z3319,Z688⟩,⟨Z950,(R (R Z2195 u44 44) u59 59),Z3776,Z950⟩⟩,⟨⟨Z161,(R (R Z1363 u28 28) u59 59),(R Z2566 u58 58),Z4000⟩,⟨Z487,(R u96 Z1633 96),(R u57 Z2928 57),Z4117⟩,⟨(R u71 Z745 71),(R u101 Z1937 101),Z3437,(R u71 Z745 71)⟩,⟨Z1024,Z2267,Z3881,Z1024⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1431 96),(R Z2642 u116 116),Z4024⟩,⟨Z540,Z1727,(R u121 Z2944 121),(R Z4147 u48 48)⟩,⟨(R u65 Z847 65),(R u120 Z2056 120),Z3572,(R u65 Z847 65)⟩,⟨(R Z1123 u88 88),(R u62 Z2346 62),Z3923,(R Z1123 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1268 121),Z2415,Z3955⟩,⟨(R u65 Z418 65),(R u62 Z1509 62),(R u62 Z2771 62),Z4056⟩,⟨Z631,Z1848,(R u64 (R u62 Z3161 62) 64),Z631⟩,⟨Z910,Z2158,Z3713,Z910⟩⟩,⟨⟨(R u65 Z70 65),Z1320,(R u57 Z2497 57),Z3985⟩,⟨Z472,Z1565,Z2850,(R Z4101 u63 63)⟩,⟨Z698,(R u101 Z1892 101),Z3328,Z698⟩,⟨Z969,Z2218,Z3833,Z969⟩⟩,⟨⟨Z184,Z1384,(R Z2589 u116 116),Z4007⟩,⟨Z496,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R u121 Z2932 121),Z4121⟩,⟨(R u71 Z751 71),Z1957,Z3469,(R u71 Z751 71)⟩,⟨Z1054,(R u37 Z2285 37),Z3900,Z1054⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1444 u124 124),Z2646,Z4028⟩,⟨Z546,Z1753,(R u121 Z2982 121),(R Z4157 u63 63)⟩,⟨Z869,(R u57 Z2070 57),Z3579,Z869⟩,⟨(R Z1128 u88 88),Z2359,Z3927,(R Z1128 u88 88)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1276 121),Z2427,Z3964⟩,⟨Z444,(R u62 Z1519 62),(R u120 Z2791 120),Z4060⟩,⟨Z641,Z1866,Z3254,Z641⟩,⟨Z928,Z2166,Z3719,Z928⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1333,(R u121 Z2516 121),Z3989⟩,⟨Z478,(R u96 Z1582 96),(R (R u120 (R (R Z2907 u88 88) u116 116) 120) u128 128),Z4106⟩,⟨(R Z702 u80 80),(R u101 Z1901 101),Z3373,(R Z702 u80 80)⟩,⟨Z1004,Z2250,Z3861,Z1004⟩⟩,⟨⟨Z188,Z1390,(R Z2593 u116 116),Z4011⟩,⟨Z503,(R u37 (R u1 Z1678 1) 37),(R u121 Z2936 121),(R Z4133 u48 48)⟩,⟨(R (R Z782 u32 32) u48 48),(R u101 (R u71 Z1997 71) 101),Z3506,(R (R Z782 u32 32) u48 48)⟩,⟨(R Z1073 u69 69),(R u101 Z2310 101),Z3908,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1475,(R u60 (R u52 Z2661 52) 60),Z4037⟩,⟨(R (R Z572 u28 28) u44 44),Z1760,(R u121 Z3038 121),(R (R Z572 u28 28) u44 44)⟩,⟨Z882,(R u121 Z2093 121),Z3610,Z882⟩,⟨(R u71 Z1171 71),Z2370,(R Z3938 u63 63),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1288,Z2463,Z3972⟩,⟨Z454,(R u96 Z1529 96),(R u120 Z2833 120),Z4084⟩,⟨Z652,(R Z1870 u116 116),(R Z3259 u128 128),Z652⟩,⟨Z944,Z2170,Z3753,Z944⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1338,(R u121 Z2529 121),Z3993⟩,⟨Z483,(R u96 Z1586 96),(R (R u120 (R (R Z2911 u88 88) u116 116) 120) u128 128),(R Z4113 u63 63)⟩,⟨(R u7 Z720 7),(R u37 Z1912 37),Z3386,(R u7 Z720 7)⟩,⟨(R (R Z1019 u88 88) u116 116),Z2256,Z3874,(R (R Z1019 u88 88) u116 116)⟩⟩,⟨⟨Z287,Z1422,Z2632,Z4018⟩,⟨Z525,(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),(R Z4140 u48 48)⟩,⟨Z833,(R u120 Z2049 120),Z3566,Z833⟩,⟨Z1102,(R u101 Z2317 101),Z3919,Z1102⟩⟩,⟨⟨(R u71 Z364 71),Z1496,(R u101 Z2729 101),Z4041⟩,⟨(R Z598 u80 80),Z1799,Z3105,(R Z598 u80 80)⟩,⟨Z897,(R u121 Z2109 121),Z3645,Z897⟩,⟨Z1183,(R Z2380 u126 126),Z3944,Z1183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1245 57),Z2411,Z3951⟩,⟨(R u1 Z392 1),Z1505,Z2748,Z4052⟩,⟨Z626,(R u52 Z1828 52),(R u121 Z3144 121),Z626⟩,⟨Z905,(R (R Z2143 u44 44) u58 58),Z3707,Z905⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1314 u28 28) u58 58),(R (R Z2486 u80 80) u128 128),Z3980⟩,⟨Z467,(R Z1551 u126 126),(R u120 Z2841 120),Z4091⟩,⟨Z695,(R u101 Z1889 101),Z3321,Z695⟩,⟨Z952,Z2201,Z3778,Z952⟩⟩,⟨⟨Z179,(R (R Z1364 u28 28) u59 59),Z2574,Z4004⟩,⟨Z488,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4118 u48 48)⟩,⟨(R u71 Z746 71),(R u101 Z1939 101),Z3439,(R u71 Z746 71)⟩,⟨Z1025,(R Z2273 u124 124),Z3896,Z1025⟩⟩,⟨⟨(R u7 Z306 7),(R u96 Z1432 96),(R Z2643 u116 116),Z4025⟩,⟨Z541,Z1749,(R u121 Z2945 121),(R Z4148 u48 48)⟩,⟨(R u65 Z849 65),(R u120 Z2057 120),Z3574,(R u65 Z849 65)⟩,⟨(R Z1124 u88 88),(R u62 Z2348 62),Z3924,(R Z1124 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1270 121),Z2418,(R Z3959 u63 63)⟩,⟨(R u65 Z424 65),(R u62 Z1510 62),(R u62 Z2773 62),Z4057⟩,⟨Z632,Z1849,(R u64 (R u62 Z3162 62) 64),Z632⟩,⟨Z914,Z2161,Z3715,Z914⟩⟩,⟨⟨(R u65 Z71 65),Z1330,(R u57 Z2499 57),Z3986⟩,⟨Z473,(R (R Z1577 u32 32) u63 63),Z2858,(R Z4102 u63 63)⟩,⟨(R Z699 u80 80),(R u101 Z1895 101),Z3333,(R Z699 u80 80)⟩,⟨Z970,Z2219,Z3835,Z970⟩⟩,⟨⟨Z185,Z1386,(R Z2590 u116 116),Z4008⟩,⟨Z497,(R u37 (R u1 Z1666 1) 37),(R u121 Z2933 121),(R Z4130 u63 63)⟩,⟨(R Z754 u80 80),(R u37 (R u7 Z1971 7) 37),Z3471,(R Z754 u80 80)⟩,⟨Z1058,(R u37 Z2291 37),Z3902,Z1058⟩⟩,⟨⟨(R u71 Z320 71),Z1447,(R u60 (R u52 Z2649 52) 60),Z4029⟩,⟨(R (R Z569 u28 28) u44 44),Z1754,(R (R Z2998 u124 124) u126 126),(R Z4161 u63 63)⟩,⟨Z875,(R u57 Z2074 57),Z3589,Z875⟩,⟨(R u7 Z1146 7),Z2362,Z3928,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1277 121),Z2430,Z3967⟩,⟨Z450,(R u62 Z1520 62),(R u120 Z2792 120),(R Z4064 u63 63)⟩,⟨Z644,(R Z1867 u116 116),Z3255,Z644⟩,⟨Z932,Z2167,Z3722,Z932⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1335,(R u121 Z2519 121),Z3990⟩,⟨Z480,(R u96 Z1583 96),(R u120 (R (R Z2908 u88 88) u116 116) 120),(R Z4107 u48 48)⟩,⟨(R Z704 u80 80),(R u101 (R Z1904 u69 69) 101),Z3382,(R Z704 u80 80)⟩,⟨Z1010,Z2251,Z3866,Z1010⟩⟩,⟨⟨Z189,Z1391,Z2594,Z4012⟩,⟨Z520,(R u101 (R u65 Z1692 65) 101),(R u121 Z2937 121),Z4134⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1999 71) 101),Z3531,(R u1 Z817 1)⟩,⟨(R Z1075 u69 69),(R u101 Z2311 101),Z3914,(R Z1075 u69 69)⟩⟩,⟨⟨Z334,Z1487,(R u60 (R u52 Z2662 52) 60),Z4038⟩,⟨(R Z593 u80 80),Z1763,(R u121 Z3039 121),(R Z593 u80 80)⟩,⟨Z891,(R u121 Z2096 121),Z3613,Z891⟩,⟨(R u71 Z1172 71),Z2373,Z3939,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1310 u28 28) u58 58),Z2472,(R Z3973 u48 48)⟩,⟨Z455,Z1534,(R u120 Z2834 120),Z4086⟩,⟨Z659,(R u37 Z1873 37),(R Z3260 u128 128),Z659⟩,⟨Z945,(R (R Z2191 u44 44) u59 59),Z3754,Z945⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1340,Z2541,Z3994⟩,⟨Z484,(R u96 Z1588 96),(R u57 Z2924 57),Z4114⟩,⟨(R u7 Z722 7),(R u101 Z1932 101),Z3390,(R u7 Z722 7)⟩,⟨(R (R Z1021 u88 88) u116 116),Z2260,Z3875,(R (R Z1021 u88 88) u116 116)⟩⟩,⟨⟨Z290,(R u96 Z1425 96),Z2637,Z4021⟩,⟨Z529,Z1712,(R u121 Z2941 121),Z4141⟩,⟨(R u65 Z840 65),(R u120 Z2051 120),Z3568,(R u65 Z840 65)⟩,⟨Z1108,Z2325,Z3920,Z1108⟩⟩,⟨⟨(R u71 Z367 71),Z1497,(R u101 Z2732 101),(R Z4043 u48 48)⟩,⟨Z599,Z1813,(R u62 (R u57 Z3111 57) 62),Z599⟩,⟨Z899,Z2117,Z3647,Z899⟩,⟨Z1235,(R Z2381 u126 126),Z3947,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z1248 57),Z2412,(R Z3953 u48 48)⟩,⟨(R u1 Z398 1),Z1506,Z2753,Z4053⟩,⟨Z628,(R u52 Z1834 52),(R u121 Z3149 121),Z628⟩,⟨Z906,Z2145,Z3708,Z906⟩⟩,⟨⟨(R u65 Z68 65),Z1317,(R (R Z2487 u80 80) u128 128),Z3982⟩,⟨Z469,Z1553,Z2843,Z4092⟩,⟨Z696,(R u101 Z1890 101),Z3322,Z696⟩,⟨Z958,Z2214,Z3823,Z958⟩⟩,⟨⟨Z181,(R (R Z1365 u28 28) u59 59),Z2586,Z4005⟩,⟨Z491,(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R u121 Z2930 121),(R Z4119 u48 48)⟩,⟨(R u71 Z748 71),(R u101 Z1940 101),Z3443,(R u71 Z748 71)⟩,⟨Z1032,(R Z2275 u124 124),Z3898,Z1032⟩⟩,⟨⟨(R u7 Z315 7),Z1434,(R Z2644 u116 116),Z4026⟩,⟨Z543,Z1750,(R u121 Z2980 121),(R (R Z4152 u48 48) u63 63)⟩,⟨Z859,Z2064,Z3575,Z859⟩,⟨(R Z1125 u88 88),(R u62 Z2349 62),(R Z3925 u48 48),(R Z1125 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1271 121),Z2420,Z3960⟩,⟨Z436,Z1517,(R u120 Z2780 120),(R Z4058 u48 48)⟩,⟨Z635,Z1853,(R u62 (R Z3183 u58 58) 62),Z635⟩,⟨Z917,Z2164,Z3716,Z917⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1331,(R u57 Z2503 57),Z3987⟩,⟨Z476,(R u96 Z1580 96),(R u120 Z2888 120),Z4103⟩,⟨(R Z700 u80 80),(R u101 Z1896 101),Z3337,(R Z700 u80 80)⟩,⟨(R u52 Z980 52),Z2221,Z3841,(R u52 Z980 52)⟩⟩,⟨⟨Z186,Z1388,(R Z2591 u116 116),Z4009⟩,⟨Z499,(R u37 (R u1 Z1672 1) 37),(R u121 Z2934 121),(R Z4131 u63 63)⟩,⟨Z759,(R u37 (R u7 Z1973 7) 37),Z3483,Z759⟩,⟨(R Z1070 u69 69),(R u101 Z2304 101),Z3904,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),Z1469,(R u60 (R u52 Z2655 52) 60),(R Z4033 u63 63)⟩,⟨(R (R Z570 u28 28) u44 44),Z1755,(R u121 Z3036 121),(R (R Z570 u28 28) u44 44)⟩,⟨Z879,(R u57 Z2076 57),Z3591,Z879⟩,⟨(R u71 Z1167 71),Z2366,Z3930,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1279 121),Z2434,Z3968⟩,⟨Z452,(R u96 Z1527 96),(R u120 Z2795 120),Z4080⟩,⟨(R Z647 u69 69),(R Z1868 u116 116),Z3257,(R Z647 u69 69)⟩,⟨Z935,Z2168,Z3724,Z935⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1336,(R u121 Z2523 121),Z3991⟩,⟨Z481,(R u96 Z1584 96),(R (R u120 (R Z2909 u88 88) 120) u128 128),Z4108⟩,⟨(R u7 Z707 7),Z1905,Z3384,(R u7 Z707 7)⟩,⟨(R Z1017 u88 88),Z2253,Z3868,(R Z1017 u88 88)⟩⟩,⟨⟨(R Z269 u5 5),Z1392,(R u52 Z2597 52),(R Z4016 u63 63)⟩,⟨Z522,(R u101 (R u65 Z1698 65) 101),(R u121 Z2938 121),Z4135⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z2000 71) 101),Z3563,(R u1 Z823 1)⟩,⟨Z1076,(R u101 Z2313 101),Z3915,Z1076⟩⟩,⟨⟨(R u7 Z339 7),Z1494,(R u60 (R u52 Z2667 52) 60),Z4039⟩,⟨(R Z595 u80 80),Z1765,(R u121 Z3040 121),(R Z595 u80 80)⟩,⟨Z892,(R u121 Z2100 121),Z3620,Z892⟩,⟨(R u71 Z1174 71),(R Z2376 u126 126),Z3940,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1311 u28 28) u58 58),(R Z2482 u128 128),Z3974⟩,⟨Z456,(R u96 Z1537 96),(R u120 Z2836 120),Z4088⟩,⟨Z665,(R u37 Z1879 37),(R Z3261 u128 128),Z665⟩,⟨Z947,(R (R Z2193 u44 44) u59 59),Z3763,Z947⟩⟩,⟨⟨Z141,Z1341,(R u52 Z2545 52),(R Z3998 u63 63)⟩,⟨Z485,(R u96 Z1589 96),(R u57 Z2925 57),Z4115⟩,⟨(R u7 Z725 7),(R u101 Z1933 101),Z3432,(R u7 Z725 7)⟩,⟨(R (R Z1022 u88 88) u116 116),Z2262,Z3876,(R (R Z1022 u88 88) u116 116)⟩⟩,⟨⟨Z293,(R u96 Z1426 96),Z2639,Z4022⟩,⟨Z535,Z1723,(R u121 Z2942 121),Z4142⟩,⟨(R u65 Z843 65),(R u120 Z2054 120),Z3569,(R u65 Z843 65)⟩,⟨Z1119,Z2329,Z3921,Z1119⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z1498,(R u101 Z2734 101),Z4044⟩,⟨Z602,Z1814,(R u62 (R u57 Z3112 57) 62),Z602⟩,⟨Z901,(R (R Z2138 u44 44) u58 58),Z3663,Z901⟩,⟨(R u57 Z1239 57),Z2382,Z3948,(R u57 Z1239 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
