import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2449341 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 123156845821996) (lf 286727) (lf 286727)) (lf 8781505959783715651750) (lf 16846151899) (lf 17114783959)) (node (node (lf 11879456909) (lf 15435874383) (lf 11879456909) (lf 11879456909)) (lf 69823350956079) (lf 53332555735073) (lf 141304291885280)) (node (lf 6375612447) (lf 8560226109437932765320) (lf 132506789388489) (lf 3309885)) (node (lf 22542538801160) (lf 132506252353681) (lf 69826438324327) (lf 15301640199))) (node (node (node (lf 319495) (lf 126456320278586) (lf 319495) (lf 319495)) (lf 62125695639569) (lf 12839492374438441812044) (lf 16980599019)) (node (node (lf 151734215417874) (lf 138552693194836) (lf 151734215417874) (lf 151734215417874)) (lf 35738221944865) (lf 9445746396616225063072) (lf 3326217)) (node (lf 53328528793625) (lf 1925327) (lf 16040943843) (lf 3342663)) (node (lf 128654538801323) (lf 51132995510293) (lf 62129856946225) (lf 15033171992))) (node (node (node (lf 112710479126669) (lf 16912449600) (lf 112710479126669) (lf 112710479126669)) (lf 12819161239) (lf 139103053652125) (lf 563017030879117372)) (node (node (lf 18143619768329) (lf 131956697071716) (lf 18143619768329) (lf 18143619768329)) (lf 11953940561512800755778) (lf 59930162274341) (lf 3277079)) (node (lf 3422855203) (lf 15906480325) (lf 62129722466349) (lf 3244381)) (node (lf 130304007577771) (lf 531476438915268630) (lf 141303419314353) (lf 14362574934))) (node (node (node (lf 1433759) (lf 117661166649416) (lf 1433759) (lf 1433759)) (lf 104466155389082) (lf 105785658228184424664121374) (lf 572022031244836926)) (node (lf 121506840682651) (lf 126458200178887) (lf 531485236082262086) (lf 3227943)) (node (lf 15369347237) (lf 62127843418185) (lf 132507057823917) (lf 3342703)) (node (lf 7449485359) (lf 123159866687688) (lf 549504032302579762) (lf 14362001448)))) (node (node (node (node (lf 1220745) (lf 11543707692) (lf 1220745) (lf 1220745)) (lf 62125695688749) (lf 9224371956933029675162) (lf 2023639)) (node (node (lf 14027071633) (lf 983119) (lf 14027071633) (lf 14027071633)) (lf 11732696719620923834398) (lf 53332488618016) (lf 3187075)) (node (lf 6375596055) (lf 630851) (lf 131957033566408) (lf 3277119)) (node (lf 32438747504683) (lf 5704933395) (lf 110621361578709332567638062) (lf 17046683655))) (node (node (node (lf 40133852274697) (lf 139650460008506) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849709) (lf 139103053766869) (lf 17114816731)) (node (node (lf 1745045) (lf 126458199326806) (lf 1745045) (lf 1745045)) (lf 35738289045536) (lf 6778806307) (lf 3326221)) (node (lf 53330676293657) (lf 5436448837) (lf 1941613) (lf 3260747)) (node (lf 59926403964965) (lf 414377900465750036) (lf 62129789829168) (lf 983064))) (node (node (node (lf 112711552966797) (lf 14227767363) (lf 112711552966797) (lf 112711552966797)) (lf 34638710399019) (lf 9298167940976408625308) (lf 140754468946156)) (node (node (lf 17593863946248) (lf 15436021862) (lf 17593863946248) (lf 17593863946248)) (lf 14295834821) (lf 486444291670442020) (lf 3244315)) (node (lf 6644097059) (lf 8707854109071898083468) (lf 68726792233005) (lf 3277151)) (node (lf 130304007577765) (lf 9076798002144061571270) (lf 9445818464107209818288) (lf 16107405424))) (node (node (node (lf 1187857) (lf 131954818023496) (lf 1187857) (lf 1187857)) (lf 1126004372998013082) (lf 140202833862871) (lf 9445881521099734106334)) (node (lf 88521223348365) (lf 44535120453641) (lf 131407277777063) (lf 3195179)) (node (lf 56627600613411) (lf 62128917192777) (lf 139104127590605) (lf 196615)) (node (lf 4228243495) (lf 6241869907) (lf 2056419) (lf 16107044904)))) (node (node (node (node (lf 1351821) (lf 12482797626) (lf 1351821) (lf 1351821)) (lf 35737416605737) (lf 68725718605909) (lf 8389615707)) (node (node (lf 1812111379) (lf 17046683727) (lf 1812111379) (lf 1812111379)) (lf 17114325179) (lf 141302345490641) (lf 3260675)) (node (lf 12819112095) (lf 876623) (lf 7315742763) (lf 3178821)) (node (lf 32438747488291) (lf 14430150867) (lf 140203907735783) (lf 12482723864))) (node (node (node (lf 9740205152083120300038) (lf 1695808) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 131953275027600) (lf 139103322218709) (lf 2072701)) (node (node (lf 47830836387863) (lf 139652339056726) (lf 47830836387863) (lf 47830836387863)) (lf 680003) (lf 106993846205060452603936802) (lf 3260687)) (node (lf 123705863954589) (lf 6241755205) (lf 68726792478821) (lf 3211601)) (node (lf 33538124849165) (lf 990910679573217428) (lf 141303419363565) (lf 11544002604))) (node (node (node (lf 253959) (lf 15435874371) (lf 253959) (lf 253959)) (lf 2287666513556575436826) (lf 53332690034719) (lf 2089087)) (node (node (lf 1270046982769172498) (lf 138554572243056) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 1630279) (lf 1062977070778040484) (lf 3211553)) (node (lf 24741763391523) (lf 778319) (lf 110016824868412175078228012) (lf 3228003)) (node (lf 8707655931444491223180) (lf 9076798002144061472918) (lf 974931) (lf 11543085096))) (node (node (node (lf 2214731785) (lf 14227767375) (lf 2214731785) (lf 2214731785)) (lf 68723839311917) (lf 8265145767599913156766) (lf 9445881518900173848766)) (node (lf 990879889489084564) (lf 43985364631560) (lf 9076870068535266394278) (lf 3178801)) (node (lf 10847144907794593103878) (lf 101553310987325458780586000) (lf 8855504637150434525356) (lf 12482723847)) (node (lf 11879702695) (lf 8255168603) (lf 2023543) (lf 102266124582956)))) (node (node (node (node (lf 1613989) (lf 116560715481146) (lf 1613989) (lf 1613989)) (lf 62126769446957) (lf 68725718556749) (lf 8523833403)) (node (node (lf 5570256915) (lf 125358553464916) (lf 5570256915) (lf 5570256915)) (lf 17114325151) (lf 9445746397716005191888) (lf 3350935)) (node (lf 14966579355) (lf 1695949) (lf 16040960235) (lf 3342661)) (node (lf 10994736881380318601250) (lf 1744981) (lf 9372026984762365821102) (lf 647192))) (node (node (node (lf 147339658756109) (lf 15301640256) (lf 147339658756109) (lf 147339658756109)) (lf 1378133375235407890) (lf 139103322218653) (lf 68726792364093)) (node (node (lf 14429708439) (lf 15033368672) (lf 14429708439) (lf 14429708439)) (lf 55530505183301) (lf 128658297356515) (lf 3227925)) (node (lf 123156108132496) (lf 7315496973) (lf 62129722662989) (lf 3195219)) (node (lf 3984712917445207425036) (lf 1761367) (lf 141303419363505) (lf 13423050824))) (node (node (node (lf 9961593105864873607174) (lf 17046683715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4501275802401721630746) (lf 69825364451415) (lf 572024230805094494)) (node (node (lf 120409073901723) (lf 139654889193596) (lf 120409073901723) (lf 120409073901723)) (lf 98531217821735768159698950) (lf 1892455) (lf 3227941)) (node (lf 1315075283132653602) (lf 1827023) (lf 139104127639781) (lf 3211631)) (node (lf 1433647) (lf 123709622509769) (lf 1007667) (lf 13422362664))) (node (node (node (lf 5436088337) (lf 15033172047) (lf 5436088337) (lf 5436088337)) (lf 1564735) (lf 1843297) (lf 141304358904033)) (node (lf 1302559) (lf 128107668906183) (lf 9076870067985174806694) (lf 3178813)) (node (lf 26940786647049) (lf 132506252353741) (lf 62129856929839) (lf 1695751)) (node (lf 16040452267) (lf 14832853203) (lf 8523800679) (lf 11543371820))))) (node (node (node (node (node (lf 286739) (lf 125355869110316) (lf 286739) (lf 286739)) (lf 1450033) (lf 14967070875) (lf 2089207)) (node (node (lf 10805715081) (lf 15436734566) (lf 10805715081) (lf 10805715081)) (lf 69823350956063) (lf 53332622934096) (lf 141304291786976)) (node (lf 2080595991) (lf 8560262142083443769480) (lf 131957033582820) (lf 3326269)) (node (lf 26391030841352) (lf 1728595) (lf 69826438324271) (lf 16107044871))) (node (node (node (lf 581639) (lf 131953878499386) (lf 581639) (lf 581639)) (lf 62126769446929) (lf 123709890978005) (lf 16980599003)) (node (node (lf 1286293) (lf 139652204838996) (lf 1286293) (lf 1286293)) (lf 35738289143856) (lf 1859683) (lf 3178765)) (node (lf 53330676293663) (lf 1925339) (lf 16040943787) (lf 3162443)) (node (lf 128655344124075) (lf 50583239802948) (lf 62129856716849) (lf 15301640216))) (node (node (node (lf 11611119757) (lf 17046683712) (lf 11611119757) (lf 11611119757)) (lf 135252682260630) (lf 9298167940976811344076) (lf 68726725247036)) (node (node (lf 18143619751945) (lf 15301804132) (lf 18143619751945) (lf 18143619751945)) (lf 125907840344261) (lf 59380406698052) (lf 3326231)) (node (lf 6644080675) (lf 13758931085) (lf 68726792429645) (lf 3277149)) (node (lf 130303739125925) (lf 122610110881943) (lf 9445818464107210014928) (lf 15033663584))) (node (node (node (lf 1695903) (lf 123158724870216) (lf 1695903) (lf 1695903)) (lf 137451705688234) (lf 105785658223678075989245982) (lf 140204578824415)) (node (lf 86322065875085) (lf 1646665) (lf 531485236082262054) (lf 3260711)) (node (lf 1876133) (lf 62128917192781) (lf 139104396091597) (lf 3252619)) (node (lf 3154468903) (lf 123159866671304) (lf 2056439) (lf 15033172008)))) (node (node (node (node (lf 1351817) (lf 138550008840236) (lf 1351817) (lf 1351817)) (lf 35737416622121) (lf 1810525) (lf 2056315)) (node (node (lf 14027202705) (lf 1695864) (lf 14027202705) (lf 14027202705)) (lf 11732696719070832476190) (lf 123710025212121) (lf 3195139)) (node (lf 6375858207) (lf 745549) (lf 1925227) (lf 3309887)) (node (lf 32438613270563) (lf 6107619411) (lf 110621361574202983892762670) (lf 1277976))) (node (node (node (lf 40134926016521) (lf 548928) (lf 40134926016521) (lf 40134926016521)) (lf 132503030833297) (lf 121510733455517) (lf 17114816699)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 35738154827808) (lf 7181492323) (lf 3162383)) (node (lf 53330676293649) (lf 6241787981) (lf 62129722712165) (lf 3293515)) (node (lf 33538393350181) (lf 50583239688212) (lf 508967238280806448) (lf 16912449560))) (node (node (node (lf 253969) (lf 14362001475) (lf 253969) (lf 253969)) (lf 34638710399003) (lf 1826911) (lf 140754468946140)) (node (node (lf 17593863929864) (lf 138553901154406) (lf 17593863929864) (lf 17593863929864)) (lf 14295867589) (lf 59380406452260) (lf 3277083)) (node (lf 6644129827) (lf 1695823) (lf 110016824881924623630630988) (lf 3318163)) (node (lf 130303739076749) (lf 8191327264458147414166) (lf 9445818464106941382832) (lf 1278072))) (node (node (node (lf 1140957193) (lf 13422755912) (lf 1140957193) (lf 1140957193)) (lf 35738222026797) (lf 140202833862815) (lf 9445881521099734106302)) (node (lf 121506840682637) (lf 44535120437257) (lf 131407143526567) (lf 3244331)) (node (lf 56628003282983) (lf 53331750363153) (lf 139104127590573) (lf 1277959)) (node (lf 7449468967) (lf 8255152219) (lf 2056403) (lf 983080)))) (node (node (node (node (lf 1613965) (lf 109963645616186) (lf 1613965) (lf 1613965)) (lf 26941055115281) (lf 53332555767885) (lf 8389615675)) (node (node (lf 1812127763) (lf 17047347326) (lf 1812127763) (lf 1812127763)) (lf 140200551866543) (lf 141302345490593) (lf 3285391)) (node (lf 14966595743) (lf 876611) (lf 7449960547) (lf 3195205)) (node (lf 58827831861283) (lf 14698586323) (lf 140203907735727) (lf 524312))) (node (node (node (lf 13490069641) (lf 14227767360) (lf 13490069641) (lf 13490069641)) (lf 131953275011216) (lf 123709890928797) (lf 68727732019293)) (node (node (lf 10256524826167014998022) (lf 125359358771296) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 811075) (lf 15504023779) (lf 3293455)) (node (lf 123705863938193) (lf 7315497029) (lf 59930565189677) (lf 3244369)) (node (lf 59927477723173) (lf 972894631594852500) (lf 141303419363561) (lf 12483526714))) (node (node (node (lf 385055) (lf 16107044931) (lf 385055) (lf 385055)) (lf 4501284810151336230954) (lf 69825498701911) (lf 69827243663455)) (node (node (lf 1270064574955216914) (lf 139654083887216) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 56630687899719) (lf 1044961022799544484) (lf 3326241)) (node (lf 55528088969251) (lf 909391) (lf 132507057873125) (lf 3178861)) (node (lf 1062946280693907596) (lf 9076798001593970114710) (lf 974899) (lf 12482723880))) (node (node (node (lf 3288473609) (lf 14228774996) (lf 3288473609) (lf 3288473609)) (lf 1423172670715281452) (lf 9371954918371161129118) (lf 9408965512754617893054)) (node (lf 990879889489084556) (lf 43985364615176) (lf 8781695141208057757862) (lf 3309873)) (node (lf 15503581351) (lf 101553901283135817486237712) (lf 9298226494919463764140) (lf 524295)) (node (lf 16040468655) (lf 6376087579) (lf 8523817079) (lf 11543248940)))) (node (node (node (node (lf 882795696851353736) (lf 117660227125306) (lf 882795696851353736) (lf 882795696851353736)) (lf 62125695672337) (lf 12839366271999406669900) (lf 8255266875)) (node (node (lf 3025491222364862709779) (lf 126458065109076) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35738356260913) (lf 8302034753247350751392) (lf 3178761)) (node (lf 14966579351) (lf 1794253) (lf 15906726115) (lf 3211591)) (node (lf 102816082665643) (lf 51132995625029) (lf 9372022478413690945710) (lf 1695768))) (node (node (node (lf 10537279629) (lf 15435874368) (lf 10537279629) (lf 10537279629)) (lf 1351829) (lf 139103053717709) (lf 68727664902236)) (node (node (lf 14362591383) (lf 138553498501216) (lf 14362591383) (lf 14362591383)) (lf 55531042054213) (lf 1876069) (lf 3326229)) (node (lf 123156108116112) (lf 14832771277) (lf 62129722662957) (lf 3293523)) (node (lf 3984766962290204688396) (lf 531476438915366982) (lf 141303419347177) (lf 1278031))) (node (node (node (lf 1302673) (lf 13422420040) (lf 1302673) (lf 1302673)) (lf 4501284809600976371738) (lf 52232909938719) (lf 572024230805094462)) (node (lf 119857371906203) (lf 127008023060679) (lf 61029808365639) (lf 3309861)) (node (lf 1315106069726666786) (lf 1958095) (lf 139104127639725) (lf 3244399)) (node (lf 3288719403) (lf 123709622493385) (lf 811091) (lf 647208))) (node (node (node (lf 5436219409) (lf 15034081376) (lf 5436219409) (lf 5436219409)) (lf 35738356244527) (lf 53332690051153) (lf 141304224686305)) (node (lf 2214846491) (lf 128107668971721) (lf 132506789404901) (lf 3195197)) (node (lf 216195324652584968) (lf 132506252353737) (lf 69826572574823) (lf 14227767303)) (node (lf 12819226791) (lf 16846135515) (lf 8523800663) (lf 13892943916))))) (node (node (node (node (node (lf 548883) (lf 126455380754476) (lf 548883) (lf 548883)) (lf 26941189365801) (lf 14698569883) (lf 16577781975)) (node (node (lf 11879456905) (lf 16107044943) (lf 11879456905) (lf 11879456905)) (lf 69823216705583) (lf 53332622934048) (lf 141304157569248)) (node (lf 4228112411) (lf 8560262142083443753096) (lf 128108541542600) (lf 3211583)) (node (lf 26391030824968) (lf 5839167571) (lf 69826438291503) (lf 983047))) (node (node (node (lf 1122313) (lf 12483231802) (lf 1122313) (lf 1122313)) (lf 91882494582086001678942224) (lf 139103322218715) (lf 16980598971)) (node (node (lf 14295474325) (lf 123159664394326) (lf 14295474325) (lf 14295474325)) (lf 35738289143840) (lf 6913040483) (lf 3195149)) (node (lf 35736342700049) (lf 128657491869900) (lf 15772442795) (lf 3195211)) (node (lf 1417261) (lf 50583239802900) (lf 62129722499121) (lf 15435874328))) (node (node (node (lf 13758603405) (lf 13422362691) (lf 13758603405) (lf 13758603405)) (lf 1531963) (lf 8265136760400524181660) (lf 141304224653533)) (node (node (lf 17593863946260) (lf 138553766936676) (lf 17593863946260) (lf 17593863946260)) (lf 13758963909) (lf 59380406698020) (lf 3162395)) (node (lf 2886000675) (lf 15906611405) (lf 68726792429613) (lf 3342685)) (node (lf 130303739125901) (lf 122609976631447) (lf 9445818464107210014896) (lf 15302099044))) (node (node (node (lf 1695919) (lf 125357748158536) (lf 1695919) (lf 1695919)) (lf 137451705688218) (lf 123710025195735) (lf 140204578693311)) (node (lf 121506572230805) (lf 44535120453701) (lf 531481387455791142) (lf 3309863)) (node (lf 1368103) (lf 53331750395921) (lf 139104396091565) (lf 3187075)) (node (lf 4228243499) (lf 1794139) (lf 2023651) (lf 15301640232)))) (node (node (node (node (lf 1613961) (lf 139649520484396) (lf 1613961) (lf 1613961)) (lf 62125695688745) (lf 53332555817045) (lf 8523849851)) (node (node (lf 7674638256168252833928) (lf 16912449615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819325103) (lf 141302345490653) (lf 3227907)) (node (lf 10805829787) (lf 876621) (lf 7449976939) (lf 3326271)) (node (lf 58826892337187) (lf 5839151123) (lf 132507192090855) (lf 327704))) (node (node (node (lf 40134926082057) (lf 13422362688) (lf 40134926082057) (lf 40134926082057)) (lf 97318457409680) (lf 139103053766813) (lf 16846250171)) (node (node (lf 17044108140563) (lf 14362280022) (lf 17044108140563) (lf 17044108140563)) (lf 565315) (lf 6913024035) (lf 3211535)) (node (lf 10625756950164884619280) (lf 7315529805) (lf 68727060930667) (lf 3342667)) (node (lf 59926672416805) (lf 121510599237843) (lf 62129789599792) (lf 17046683672))) (node (node (node (lf 385041) (lf 15033172035) (lf 385041) (lf 385041)) (lf 67624193466427) (lf 53332690034775) (lf 139105000063196)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (lf 15369609413) (lf 130307497435301) (lf 3326235)) (node (lf 3615787041520735256611) (lf 663631) (lf 110016382146554406048989228) (lf 3342687)) (node (lf 792728653582860428) (lf 9076798002144061571222) (lf 1007735) (lf 16912711804))) (node (node (node (lf 2214731789) (lf 138551887888456) (lf 2214731789) (lf 2214731789)) (lf 68723839311931) (lf 140202699612375) (lf 9445881521099733975230)) (node (lf 121506572181645) (lf 43985364631620) (lf 131407143297191) (lf 3309867)) (node (lf 10846892702916925472774) (lf 62127843385361) (lf 139104127393965) (lf 327687)) (node (lf 7449600047) (lf 6241869851) (lf 1859795) (lf 16912449576)))) (node (node (node (node (lf 1351829) (lf 12482895930) (lf 1351829) (lf 1351829)) (lf 62125695672361) (lf 68725987057749) (lf 8523833451)) (node (node (lf 3422740499) (lf 117661971955796) (lf 3422740499) (lf 3422740499)) (lf 140200551866527) (lf 141302345474265) (lf 3293443)) (node (lf 10671579287) (lf 876635) (lf 7449960491) (lf 3227973)) (node (lf 10994736874783114616866) (lf 14698602707) (lf 140203773485287) (lf 548888))) (node (node (node (lf 1155085) (lf 14362001472) (lf 1155085) (lf 1155085)) (lf 3959840803) (lf 139103322218701) (lf 68727732019261)) (node (node (lf 10256777031044749778950) (lf 126458870415456) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 1613893) (lf 15772459235) (lf 3326223)) (node (lf 88521290514576) (lf 5167947789) (lf 68726792478765) (lf 3293521)) (node (lf 2213825486369090469900) (lf 990909030104334484) (lf 132507192074449) (lf 1278016))) (node (node (node (lf 647199) (lf 983107) (lf 647199) (lf 647199)) (lf 4501284810151336230938) (lf 53332690001951) (lf 69827243663423)) (node (node (lf 102815008792731) (lf 16912449656) (lf 102815008792731) (lf 102815008792731)) (lf 98530627489893313900199942) (lf 1062975421309026468) (lf 3178789)) (node (lf 55528357404707) (lf 1712335) (lf 139104396091627) (lf 3195245)) (node (lf 1062944631225090188) (lf 123709622509781) (lf 1007715) (lf 524328))) (node (node (node (lf 5435957257) (lf 14362001487) (lf 5435957257) (lf 5435957257)) (lf 1423205656064114732) (lf 9371954918370892693662) (lf 141304359002353)) (node (lf 990878240020267148) (lf 114912455614661) (lf 9076843046387410583718) (lf 3195187)) (node (lf 15436464295) (lf 101553901350691461298487312) (lf 1957999) (lf 548871)) (node (lf 11745452199) (lf 4501428942933745877018) (lf 8121147495) (lf 11543273516)))) (node (node (node (node (lf 73735) (lf 123157785346106) (lf 73735) (lf 73735)) (lf 35737416572945) (lf 12839492374438441861196) (lf 8255135803)) (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 35738356260897) (lf 9445746397716005191840) (lf 3211529)) (node (lf 1318945) (lf 1925325) (lf 16846266603) (lf 3227975)) (node (lf 129205167038635) (lf 51132995624981) (lf 1974385) (lf 14227767320))) (node (node (node (lf 11611021453) (lf 16107044928) (lf 11611021453) (lf 11611021453)) (lf 1343636) (lf 121510330736797) (lf 68727664902204)) (node (node (lf 18143619768341) (lf 139653010145376) (lf 18143619768341) (lf 18143619768341)) (lf 55531042086981) (lf 59930162520133) (lf 3211543)) (node (lf 2617548835) (lf 15906513101) (lf 68727060930637) (lf 3178845)) (node (lf 3984766960640735870988) (lf 531476438915366934) (lf 141303419347153) (lf 1695900))) (node (node (node (lf 1433745) (lf 13893173320) (lf 1433745) (lf 1433745)) (lf 105015911211163) (lf 69825364418591) (lf 572024230804963390)) (node (lf 119859250970779) (lf 117661570236615) (lf 61029808365607) (lf 3326245)) (node (lf 1417381) (lf 1712209) (lf 139104396091621) (lf 3285391)) (node (lf 3288719399) (lf 123159866687700) (lf 811059) (lf 1695784))) (node (node (node (lf 2951695242168969035784) (lf 15301640271) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35738356244511) (lf 53332690051105) (lf 1157564759124345056)) (node (lf 2214846487) (lf 8560262142083443769540) (lf 128108608659657) (lf 3244349)) (node (lf 26391030841380) (lf 123709085524113) (lf 62129856897071) (lf 14362001415)) (node (lf 16040452263) (lf 14832853147) (lf 7986798679) (lf 116559775957036))))) (node (node (node (node (node (lf 1161964990027153414) (lf 131952938975276) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 35737416622125) (lf 16846119067) (lf 2023655)) (node (node (lf 11879587985) (lf 16107823216) (lf 11879587985) (lf 11879587985)) (lf 69823216705567) (lf 53332622835744) (lf 3162371)) (node (lf 4228112407) (lf 647245) (lf 131957033582792) (lf 3244351)) (node (lf 1400875) (lf 6107603027) (lf 110620845065368920025317422) (lf 16912449543))) (node (node (node (lf 22541666230281) (lf 138550948364346) (lf 22541666230281) (lf 22541666230281)) (lf 91882494649641645491191824) (lf 123709890977949) (lf 17114816747)) (node (node (lf 14295474325) (lf 125358687682646) (lf 14295474325) (lf 14295474325)) (lf 292768064666468384) (lf 7181475939) (lf 3260685)) (node (lf 53328528744465) (lf 1679437) (lf 9224444023324234498218) (lf 3244363)) (node (lf 59926672416811) (lf 46734747664404) (lf 62129789829200) (lf 16107044888))) (node (node (node (lf 13758734477) (lf 1695811) (lf 13758734477) (lf 13758734477)) (lf 34638710399027) (lf 9298167940976811344028) (lf 1153060609606910172)) (node (node (lf 13745371906056) (lf 139653278580836) (lf 13745371906056) (lf 13745371906056)) (lf 125908377215173) (lf 55531914428452) (lf 3195163)) (node (lf 3422871587) (lf 15906480269) (lf 59930162339885) (lf 3211615)) (node (lf 97318390243469) (lf 122609976533143) (lf 8892402629997261095088) (lf 15436316774))) (node (node (node (lf 113261375897744) (lf 126457259802696) (lf 113261375897744) (lf 113261375897744)) (lf 137451504222362) (lf 140202833862875) (lf 140203773386943)) (node (lf 121506572230797) (lf 40136939708425) (lf 531485236082032678) (lf 3326247)) (node (lf 25841275035683) (lf 62127843418129) (lf 132507057627309) (lf 3219847)) (node (lf 7449468971) (lf 6376104027) (lf 2023635) (lf 15435874344)))) (node (node (node (node (lf 1220749) (lf 12482773050) (lf 1220749) (lf 1220749)) (lf 62126769446959) (lf 68725987057755) (lf 8389615723)) (node (node (lf 1543675923) (lf 16913129596) (lf 1543675923) (lf 1543675923)) (lf 12819325087) (lf 123710025179297) (lf 3252619)) (node (lf 10805829783) (lf 745551) (lf 7315742819) (lf 3350935)) (node (lf 58827831877675) (lf 102157552558725185994768402) (lf 140203907735787) (lf 11543085080))) (node (node (node (lf 9740205143287027277830) (lf 647232) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 131953275027628) (lf 123709890928845) (lf 16846119099)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 581699) (lf 7181459491) (lf 3244303)) (node (lf 10625756967207516225552) (lf 5436448781) (lf 62129722712109) (lf 3178833)) (node (lf 59927477755949) (lf 990910679573217476) (lf 62129655382064) (lf 1277992))) (node (node (node (lf 647185) (lf 15301640259) (lf 647185) (lf 647185)) (lf 67624193450027) (lf 69825498701915) (lf 140754468831452)) (node (node (lf 50031738707987) (lf 16107110512) (lf 50031738707987) (lf 50031738707987)) (lf 15369674949) (lf 1062977070778040516) (lf 3178785)) (node (lf 1351717) (lf 647239) (lf 110016824881924623630434348) (lf 3195235)) (node (lf 1062946280693907620) (lf 9076770979996205891734) (lf 974947) (lf 17046929534))) (node (node (node (lf 5435957261) (lf 139651399532616) (lf 5435957261) (lf 5435957261)) (lf 68723570860077) (lf 140202699579551) (lf 9445881521099197104318)) (node (lf 720662262378037388) (lf 40136872591368) (lf 9076870068535266394310) (lf 3326251)) (node (lf 10847144907794660253702) (lf 62128917192721) (lf 9298240007368016167116) (lf 11543085063)) (node (lf 4058562945784431853606) (lf 6376087635) (lf 137455464104146) (lf 17046683688)))) (node (node (node (node (lf 1613973) (lf 13893058618) (lf 1613973) (lf 1613973)) (lf 35737416605713) (lf 68725987057741) (lf 8523833435)) (node (node (lf 5570224147) (lf 123159530176596) (lf 5570224147) (lf 5570224147)) (lf 17114325167) (lf 141302345441441) (lf 3326211)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 7181459499) (lf 3293509)) (node (lf 10994736881380318609451) (lf 119861130461395) (lf 8855513644349823500462) (lf 13422362648))) (node (node (node (lf 147339658526733) (lf 15033172032) (lf 147339658526733) (lf 147339658526733)) (lf 3959840787) (lf 123709890863261) (lf 68727731888189)) (node (node (lf 10256777031044682629126) (lf 131956428636256) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 46734412161093) (lf 15772475619) (lf 3178773)) (node (lf 123156108132508) (lf 7315628109) (lf 68727060930661) (lf 3342673)) (node (lf 3984766962290204688420) (lf 990910679573102740) (lf 141303419363537) (lf 1278019))) (node (node (node (lf 647215) (lf 16912449603) (lf 647215) (lf 647215)) (lf 4501284810151336165402) (lf 69825498701855) (lf 69826438225983)) (node (node (lf 120409073885339) (lf 17046683768) (lf 120409073885339) (lf 120409073885339)) (lf 98531217785703672605851654) (lf 1062977070777794724) (lf 3195173)) (node (lf 55528357437477) (lf 1695943) (lf 132507057873069) (lf 3309933)) (node (lf 1062946280693858444) (lf 119311441764553) (lf 1007699) (lf 548904))) (node (node (node (lf 3288604689) (lf 14362992726) (lf 3288604689) (lf 3288604689)) (lf 1423205656265465900) (lf 9371950412022486253726) (lf 141304359002337)) (node (lf 990879889489035404) (lf 119310502125765) (lf 9076870068535266164902) (lf 3227955)) (node (lf 26940786663433) (lf 132505178579145) (lf 69826572574827) (lf 13422362631)) (node (lf 12819226795) (lf 14967087323) (lf 8121147479) (lf 109962706092076)))) (node (node (node (node (lf 188423) (lf 125356808634426) (lf 188423) (lf 188423)) (lf 62126769446953) (lf 12839492372788973043788) (lf 17114833147)) (node (node (lf 46730922074131) (lf 14228062292) (lf 46730922074131) (lf 46730922074131)) (lf 35738356162593) (lf 9445746397716005126304) (lf 3227913)) (node (lf 35736342749209) (lf 1794255) (lf 15906726059) (lf 3260743)) (node (lf 129205167055019) (lf 46734814781461) (lf 62129856946257) (lf 14362001432))) (node (node (node (lf 95118293082253) (lf 983104) (lf 95118293082253) (lf 95118293082253)) (lf 1564839) (lf 139103053717661) (lf 68727664771132)) (node (node (lf 13745439023113) (lf 126459138850916) (lf 13745439023113) (lf 13745439023113)) (lf 11953868503918762827842) (lf 55531981545509) (lf 3227927)) (node (lf 2885984291) (lf 14832738501) (lf 68727060930605) (lf 3195229)) (node (lf 3984766962290204639244) (lf 531472590289027094) (lf 141303419347121) (lf 14228357204))) (node (node (node (lf 1695889) (lf 116561655005256) (lf 1695889) (lf 1695889)) (lf 138001260044443) (lf 105784551419033653416149022) (lf 572024230268092478)) (node (lf 88521223397525) (lf 126457663258823) (lf 61029808136231) (lf 3211559)) (node (lf 15369347237) (lf 53331750395977) (lf 132507057823949) (lf 3309935)) (node (lf 4228259887) (lf 119311374647496) (lf 679987) (lf 14227767336))) (node (node (node (lf 10805715085) (lf 15302516836) (lf 10805715085) (lf 10805715085)) (lf 69823350956091) (lf 53332689952801) (lf 141304291885296)) (node (lf 4228128799) (lf 7969930299079227113608) (lf 132506789404873) (lf 3277117)) (node (lf 216195324652584968) (lf 132505178546321) (lf 69826572574767) (lf 15033171975)) (node (lf 16040583343) (lf 14967070931) (lf 17114783975) (lf 117659287601196))))))
set_option maxRecDepth 524288 in
private def p2449341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16221b9c34d06e50b0615682c08b0f0d4c2c3458b86a6162a231c35108c5117e1a8845e88c30d4423042bf855a0afa018c01d006100be00e802e85b3008c16c42d780460b5a16ac02305a90dc61a6837086eb0d341ba40b7803e02da05ac01f0169166e1ad859a94cf0a4453341f386b607ca2cbc35b0b2d11ce1ac847288ef0d6423b447186b211c223ac35908e9289e0fc8a26936b03944da4a6f8af612942714a6d93fa18fa535c60505b613ba534c6c10d631ac402c4993800e264c35e4a678c0618ac339492588be0c5c49287468d171a2c0034a658c0e17ba531c57509c5298620a863a89db13b41214a5f845608a40334a5d81a60962392c3170b0e1c943b3875894b70fec1fb866c94b3205c0334a578c5a06741314a558b1e19aa529c60d0c752946042801a949f158426b4a4d8c5a147c1314a4b88ba116449346cf946e0e8a1e8c0590d561d9436743cb8796179c1e846d78ece1b5a524c8051372200a358c75d0d61291e294863a948b0d142214a4387f60ff41324a41903a20a4229881a9217242c3d94a3f89fe16442e54a3d8b1e155c2e44a3b804a0c0a4afc60108d20f644af866c94730e141d14a378bb60e7c26343f987f20fdc1e448f38bd619a2338c29711e519be33885e30cdd28d61ad83550b9528ce31f8a318bae0e8a517c385077d28b6191844294570da42d744498a02133a223c4490636111a514c60d0c7d166e25984b50b35289e29181a0944b13fc2784a23871611341dd4a218c1a1972343c7650d0e001a38ac7630e29287e27e84ee8d3f1d8c34f4a1d852219aa50dc5ff0b2213ba50cc43f142f0ed41db839107c11cb63968316942b05941214269834209a2509c5290c9928460ba8242941f0e441eb83b0941b10cc1ed83b69417002c11e4a0983ea090a503c26d11d128160ab8994940727a44064a01895612b447549ff882a0e924fec5d70749278615d89e093f70ad429484d493f305a427249f585a61392473c8e700b1271610c82aa8d5b1ab402c495785a6129427041f783ee187c4e241f78c3e1fbc421889312ae189431186210bc627d446e823b13f2080c10f821111a620342b1804901ea23ec0e989c303ea07dc12149f98c3e210c312882913f209ac0ae880c93f3187c42189f9023a0aaa4fcc23b13ea187c310889311ba255c4fbc04501ed27d630f87ce93e70dcc4f8c0590e5e1d9435549ef867a0cec32749ed870a0e924f5c15f047927164e2823c93d3084415549e789f613424f2c02d0309278e1b484888e4f1c9c18b49e1894a130a4efc2bb099527760b2817c93b704a406249d9898e176c1d349d7843e0aaa4eac2bb1261274e15d83aa93a300b406549cf809203da4e6c219139709ac15147298e861a4e18b86930e51272602481d6938f07d40d149c581461f3a4e1c11501b9270601680c6937f19044dec5d5098926ee1b482f0937312cc30282db09fa13d24dbc4c50baa18f2391c36306de0c5c01b87230eca1a8a4d6c429135926d61fe80da8d1301e40be818503d2016435586890d9e1cbc096802d06e126ce02c828b0d621d7438449b18a6e18f24d7c0a9076926b61c983b4935712cc16384fd09a526a62b185c2934f15542e149a58b1a12dc27749a388ca0e541e449a1823a0a924cfc393075d26762a984b5099d251e30f8946933715544ccc563064907ce04381f300cd265e3448723062d265625284c493271d9c34549918446263e1b785ae931b0994201867292ab183431e45998a3216640ff81f904c504ee327864b0aaa158c4aa4137826e016c09d498b80e601c415449898a1a144c2614987870a0ef24c2c2ef00ea0bb2330c5df074d197e33085cd0cbd260e44e867b112d260633d893492ff176431f497d92ee019c4bdc0d512f30a3c1324977833625aa4bac2c7099d25ce2bd85a692e317a4326496f85b60f4a4b6c725062d25ae146826292d309ac4134967917609c440049658a2e096a4b1c67712c311a4300866c92bf17ac1e6495d887e0e441d8495b8c4a18ac46c495188a61972088c26504ce04444a84959836a06fc288819892af18844aac6230649254e20a848892a307dc033494f8966133a4a6c341067e191a4a5c59300cd252630f8646928f1644335471f8eba1c7a4a2c62b04d1250e16d8605079d2506306893f8a8a18f249ec6130c7d13b627686729277129426349398c0619aa49bc35506ae0c0a49ac5650c9124ce1c983b092630e141d3492f8c020f32363c7670d8d1ba63b386e8925b17b41d7492b8cee20da371c75d0dc524362ac890c9253046406d492780b20c5c35689258ece1c92491c391056a0eca490c4330761247e21f864a923b0b3c1da491b8c4a17ba48cc2cf09a9245e2bd85a8922b04a4489c45309092446054823c921f10fc326490d8ad20c92485c437084e0c92484c2711059241e1c883c8920b14a431e490380b200c435587650d352406053823c91ff00fc0eb46b58e421a6602c86990d6923f62b0815f09a123ee0d181d291f304a415248f78702127a47ac4b90bdd1a3e00380590d161d9c356468d800e1a3c34648f38532019a478c3a511df027411e48ed857a23ae00383170d1a1d8c39348e98c2618f2473c6ab0eca1bc2472c15f0a09238e12e81d291c304cc098806691bf204c40f881905760e8a46ec42d08820c9246dc2c7075d) (ReplayFast.packedGroup 6 0x20ec4dc883913b20af426285330e712d760c58145044e05f2598cb0116ae2ca41d285e1082611f439c85130cb112462f98b57050e2b7430c8b290ca22c7c3568b5d16c603144e880cb004a2c7435886c10d561c44356859d16ae1a0c24880b70d1627b44988b5f1661124641680ab16ae000c1c480af16660e9c2f08835056a12941ec883b05b60bfc24883ca96c717cc143861916522b7458f8b2c96c32cfc22f4b5f96ae2c5c25483870bc12d762ce8b5b8ca22d6623c868296af0ac415683a69627274456e86ab0e221ab430c85f316722c544f68b1312612d5608f827d05492d4e43c867b11092d4656e86ab0e220b025a7c20b04f60a8a5a6c8430cea20f25a5c80d118e2cae2b5864c856f2c045938add0d5a1a54599868b0e3a00b44e0836905e60bc41c480af056e0b6459585e096931d1c22f4b4781a62a22143c619165e0a1c0624b45843a04941544b43823e04240624b418e721d2422f89ed066224c259fc38707ce0e9259ec27f0c322ca4328847902522b444ed868313a20aa42ce820b0d621b0405b8003046e0e240498b330bc212945444b3b9672027c591868a96732c0458b4b37870e103422783f4966b08d40a8813f04ee09624c9c3850712264c05b42878c3204241434b338d561ab4388868b07120e941d38b3186620b02597c0ff02021972596c3d1025d2cae255873896530d4c1a88658964f0ac415985e0964708d45914b15818a2c0454e86ad0d621bec58b86c1162a02da592c61908ae0a1a591c153095228dc2f04b21842a2ac429785410e712ac62d785a906c62ac258fc619050a15fc32d4b17962e2c7611a82370d152c5e58d8b03162e276258dc1530d160e242f084bf074d2c6658184cb162f0af439c4b1587120e941d38b1388260b024b8c97109a92a8e55187ea96231f741924aa395462352587c373090d2c3605187cc9617087c0be4b098dc205c2583c57b0bf21962582c4870b46197a581c52b094e1312580c387081a0e9257fc5ad08fe197a575c5770a5616a2143c2870cb9112616184488277222c09d4aa3904a2bac32581f71546202441f8af384fe272a575caeb107d2bbe16184fd099d2bae41287a915de233c579880904222baa57ec23d15f7004407b4af38aca1f2c326862111162bca577c7a9104a087c5778af10f9502060b2817302fa068c0a781cf03aa02041184af98bf622b257bc4c502fa128c0b284f095eb018402d8230957f09fc55f4af38c460c94543c049150d2bc60518a9895df2bac4044aed8c42156432644d3802e134a575c26b13960aac13f812911ae19dc45c4ae9802e1352573c64f0c9614a448b81f695cb0594571c0ab04852b86418832495bf15944438a8295bb007c00e80c695b70b442ba84ee95b30a04141869495af0dcc56ac9970e5d2b4e4e180f295a3186413f8950959f055c2624acd8a32165a565c2bb05e52b2609487c2958f087c562c12905512b0e0b184d2958318644a84abf8c322ab255ec2150a7628aa55dc40d1573104c3964ab78a5215d42d44ab586ba127a559c36b06be2a7a558c5770e712abe0b184d092a317ec4a84aad8bf215ec32d4aab8d2a1c7416b4aa9894a1392553c2bb13b12a962b2864e9547222c5414aa180b21ac437686cb032a034c12d4a9f889e115c4934a9d804e049c0654a9b814608f254cc04301ed2a5e0c584ad02992a563fd8999100d2a4e1c483a4952320c45414a8f87e6034a546c81715052a2e29d89de9513186432d825b03ce145402c875f0b0d2a1e05180f6950b0d8c4934a838c96193c31086230ada0c92540c0dd01e529fe016836913a20bcc1d08488939708444e549bb805a26ea53ec2150b5d29ee1a786b505b129e610c85ae94ef14a42624a758f6229ce13587b294e3055c0c2496d8fb61f5c34749458bd60ec23b3c84d10f21dfc3474765841e14b449347638c1a288415282a30c7e04041f3845f00ee1a643a6475d8c5e10223aac4b50bdd1d4614889448e9f127424d837b0cfd1d2e1a2834107691cfe148862b04c51cee25485e089ef1f9429b87e889e713cc2f284f68e1f21cc0ce83248d1303fc34442e186ae0b8216ec35705b90b7e1ab82de85b30d3c16c42d7869e0b5a16ac34f05a90b6615782d885af0abc16b42d5855e0b5234bc70f0d2d1c36387870c8e071c3c38146ef8e1e1bba373c70f0dcd1b7638786dc8da71c3c36946cd8e1e1b32361c70f0d851aee38786ba8d531c3c35446a18e1e1a821c7c74b071d0c5e3a5831680b31d2c02c40078e96001a38bc74b0e2d1cd63a587348d231d7434846a78eba1a9a11cc763047112c63b184b08dc31d8c37046d98ec61b6235fc7630d7d1ae63b186b88e3b1d8c38e46af8ece1aba37ac7670de91ace3b386b28e731d9c4b6468b8ece1a2a395c7670ea91c4e3b3873e8df71d9c38946f78ece1bea352c7670d491aae3b286aa8d8b1d9436244b18ea212c237ac74f09610e3e39d838e8d671ce41c743178e560c5a11cc6f704711abe37a823880b31acc02c46ab8d56016234ac6af00b1001e34a80068d231a4400346978d2e001a344c34d0d1129962598a648e470d34391472586a61c92500c2b3140116661ad8598931b18bc4c64903803a240a485c817121505c6010817082db00840b640b3803e02ca0b7c02102dd0e3e158838e89630acc258458986a6)) (q (ReplayFast.packedGroup 6 0x9dc3af802d057627942c5818302d2056a5bfc21f04f60a7435580590d5a1b543728277005a0aec4f28183027a1a2c0b8815b046e178412c84dd035216a25bec21f16f212fa344cadd043e2d5c0fb85d30b9a17442fa83a5074e2d9c38c86890c9a14a42d48b79062a0fb412d81e700b21d7c2c54b79883a1d0c35885790d251a2610f827b053a1aac02c873d0ea61d7c20e831507da162c12c85a90b5a1a2426081a90aa11c6656e821f13a22db413d86ab04ef1934397852906e216ba0a1cb6903ee2d5c58081430ba617342e785d1074e2d9c13b805102422de45a680c5020e02b4081825504b62744065864d16e614a438c872d0582145458181790b512dee2b588c096f3048413e8b6d03ee048415489d101962d0c0bc84870c9a0dcc2948733098a2dde38a82c096db087c1544b69905e0a260948b3884ef050c2e88b67074e17dc5808b5708f209dc0948289166a2d7e3c486750f052cd609489d113772db4385c6ab0d621cbc3a483730df3118c24342898bee173c2f881f70b3a087c34180c50556007c135864d05522744294827904f62d4426285a90d5a053c2ba87390ce6142c144831b0ada0d1c53a87ff01e611bc06e42898bee0d6411e80a3064a11b43e04277828617445b383a7074a17d42fb85cd0ba62d345ab81f716be09dc1068b3484ef2b7435580590d5a29ec37c87110e160a2413b89bb058109de56e8b030a56054c0ab868b04ee094c12a8515012616a40bc80c696bf2b745808b570e721cb44cb86ad0e061c445b482c116ea12040628b5f16ee096c12a818904ed2dde10681e903da05f426085a896eb08342d685af03d60946260817c82872c045ab8add0286015409089d1018a032c0838109015a040c243848508260944154821f16e30dcc39987310d1a1ce4380c2350c36064c12d425196ae2d3438085d90baa175c30d83a70e5a265c38186970e220b040a984c50b4a14ec0be8277028a0942380cb5716e2177c12d825516e61cb40c7819304ee001c3804b738e061a5c0c5827696e32d5c1d38b6f12ca08d434686870dfa1c441608b030a56055c13b825702f214542d4496592ca17825b7c72d132e1a5c38884b1846a1cec1604143828604a42588b6d84162dae13d82a8896304a459c89d113b62b740fb84b10a2d2ce61a68351090d145e0948b0116ae1aac35686b10d2a1c4439787490d822c545b385170c361ce258ac385071202da28bcb0116ae0e9c5b3873906e60b0424384a708c6178405782350d1912c609489d115ba2d5c10f82ab0552093432685290b5216bc1a983630d561ab458a871116720b04498414396022d5c0fb882f169a145c1068b3502861ce40f1c363082616bc19983aa82872da41068add16022d5c38d81430bb217542eb83a716ce1cb44cb8711058212c40f185a90d2e13040c8c19102ce05325b4c20d005a0da40c18b4783d616b20f1cb0116ae2d9c4cb87110e5a1c0c10683a7074a0b0425885ad0b521204260853b018a05f413b809303c607a412844b196022d5c5b389970e220e9c10682c10e5a1c0c1d281ed0afa079c0f582d702fa13040ab85af04ee11ec240825107762d7c06241438e8e083456e8b0102860e141c48463168e12c259ac579097f284c2d444b196022d5c39687030d9a2c045ab869702ce05f40698b348287083456e8b0116ae0e9c5b384bf0286178411a868d0d0e1c9c38885790b5a16a41b4852b0581050e10684b102ce050c0be44bf841a000c11b85e1096312c4289850f0b5112c610689970e4e1c4425885ad0b520da425e82c0896308342be81eb096212fc0be451795ba2c045ab86ad0a2e175c30d8b1d96ce1ce228bcadd0d621d2435680590e161aac37c8b5716722c7428b82350d15145e5ab8b010a2e0e142318b470e721b1c56e8b0116ae1a2c0c980d30512096a5a3c3630826120a28bc6c716022d5c2f08b6701a61ce428985170a1e09642d4821504ed2c760018237056d12462f9861916522b741438b57092209fc32e865b168a2cfc58e8b3d168216142c18b6508be1d1c363873916ce177c1c48b4696cf0e9419883a696cb2d5c1c28931074a0cc45b1c6930e8610725a0cb3f0d561ac439e874908be0e1449883a50662107259ec27f168a2d5c1438add16792c762f98619165219442ce8b1f0aee1a0c35686b108f22d02248c491153a2ae4362c5f3004e032c03c8077009a2d5c56e85af030616b40c2850d0af604f4362823716391b1609e8b570c321b1458ec68b0deb1b7c0b846c5827a0e241d385e102e2130437a86de892312443628ab9906e19ec41e46c58be62d5c1438add0c322ca458086c513a2031458e82850cb62b040f3858316be096c2ef8235046e0e9434b8ab896bf2c0404980b70d7a1b1c0694b1d96ae186459486ad163a2d7659486950e3a1ac43608b01166202dc1c284530776178432c84db05ad2cc63568b5700060e2459983a70bc20af4364c4a70e711b162f98b0116ae0a1c56e861916522cc4142865d0cb611f42c281e70b0607841d583a50bbe0e24544825301a61b2436586c50d261be419a833304ee1a340a881b8966317cc5ab828715ba186459486ad163a17cc143861916522b7435886c10d5a1b1c35586f90de22c045ab8b310bb60e141c480d3016e2704345882d106a2cd45ab8b5d04b2053413b816502d2) (ReplayFast.packedGroup 6 0x187c33b86751066225c44e821f172a04a40a4826b16da1ff413c827b0c9a180c294856d0ab626442d785a90d5a0d8c2ba87130ce6112c242841f07ca0c92040c08105f21e445ae879b15061e3c57987928d8b188c310879b06490be60408aa30d8a205c32585e90bc6187c310862303ee0c942f9864f151a27bc29485630ad21fc4411881f042a055c57385a913ca05f426288210aea204c0b285db15ee13e416882db05f2206c2508a4107752b7e2ae86468d8b1b1456f8b5c93332e644cc4adf8c9e192c56f86210c462a545798b9c973f084c0c24b9d95c2158c41e4b9b86f2127a5cbc5650ada2e5a5ccc55d0ad22e5e44383249333230443f899896f715945bd4b5f8bee261a590c37b093d2c76403855d10052c4e1ec88348d8b2d745af86c49523009c0c246c58be61864594828715ba2c7c36286990e9a1ab45898b1d04fe193c2948a9116412c765ab8b290cba196c59f845f0aee0e1458e4a91952202d2590cadd0d321cdc2d78a6906e22cb44e84b138be62c7c56e82870c322ca436286ad16ae2c045898b2102522a443f94b95843e2e4609482aa96bb07dc32540b5842a087c3f94081954602d4040880e92e3054c26246c98242050e08380c481031e440a18081013a08f457d87b2839709e450a40818be60204411867b103a04a44e888130196276c4118b31102e072c10881790fe2159432685e90c42188c19283770892207c4ec82b5069201243d941cb81562c0440a8771055209e4140828315b21ab40e5864d0bc6182c1218b5d02ca025411c814102f9072e40a88110a5215942ae87f1103e055c4ec82bd0d921312040cb310be6194440a88110ee2167410f868308f202045b6811f039614a4326860b0cba196c2bf8b40839717cc2d785a914d215dc2bf86ad16821ce430b865c8103087c59888150ee209e4140828315b21c540e588170a5219343118621064a0c9c30585e30ee22054356859d0be620443d98b410cb215ec2bb88210e720e1c1d382b501021fc429d881f058225c4569c14f13c90206040804915a6090a0e5c281043e16bc2d48a690af6072a598c02704ed072e141821f15b21a64370873706e200b44f28b310305050e41486770cea20744118791043e04a45b681f7102a20443b8864d0a5226442d481ed0286027404f823d0f66053c07b817d006a072c3f881b9028a145434686eb0331050e0628107136502d65518143016a1e4a558c5af15620dbc35640b5816a2bcc5c8878e9727027454c4b9195e21e2a5c7c237071217841d28b670a2611f439c82a9043a082c3564b63830a060c3708b31827a05c257ecb3f074a2ae65b38b62816b1eb40fb86770cea1e4c3d087a7043e1e2c05a809d0f26193411e80f70a52053c01a81cb0f1e09ac0df40b58f26087c3c581490f321da43ca8b01016a19342948ab9132216bc2d4836304952ae629480a3047a03dc0a78035039605f43c781450371092e345868d0d5a15e439340b58f321da450980b4829309f40918b6c816b087c2d7836913222c0411b8389074a12045b682ab04f6093413e824b16621ac404d85f70d8202d20a1caa3028602740a48afd16be08f45c78af315712e3e5c7867b02ba201a5c7c15d10012e36400815f11652e2e0c280c305512d7e04e8b8b013a09fc10f823d16da053c061818495fb2bf43e186770f9d05260a48b5f013a2e2e57e87b49713078432d4b87805a06025c2c40d09092d7e2f9861916522c9404f827f02522b4432e8b4516da0aa4227820b164e1ab436380d316bd2dce05b80c896bf18645948b270d2a1c7435886c100b21d7c356865b013e02dc064802d02ee0b545af868b05660c4c272858696bf18645948235151212b42724b27803e00740644149813a07dc0a48b4d0c9a14a45af82150b5e0dbc5934b5f8f6a08f43f981cb01ed2c9e0a48b69013e02745938b4b818624aa593cb4d03ee193429485af0b520d8c29487730f6a20ac11e80f7029e00d40e5817d0fe607ac0dc81bf0a2a2dcc0a2872d0d1a103434a8a4988a212120a4c09d0292009c10e892b830a12460a7823c8293027404f81f716d205245af812912560844326823d0a52053c52485cf0baa0acc2488b2309961a341d082bd05761ccc532c37309111246248864c9493193411e8529098a1242495cb5f03ee027c04e82ab055209ac123827b049a09f4326823d0d5a053c0be818502ca00b44958b270d162c8c248c491169619d440341498252087c5be8b6d055609ec126826b048e193453f8529132208f40a7817d00420594356892b164e1a2c59d814902d212442f08803100a0e0c532492b829e14a42e785f70bea131424887f714921ffa248c15f039603dc3e24143954612440a18027153a24ac13bc1250195050e0a18b8304ee24ae495884297072e04469867b11792e0633b8675116d09de10f8b7d04ee2dfe1a683530b592df613e811f16d909de10f81f704ee19342948b158b5e29a6195832907551c660a2817c8d132b740628b6d04f629a458a42778d122b7410f8b5703ee1c645be85df0bae0e1c1c4827704f6193429485a90af2079c396825b0d9a034a13bc21f15ba1aac35882770d822c544e04b7d843e2d5c0fb83a5074e2df418a861d07da2dfc4e5864d0a5216a45c081e703d6096c0c18235046e00b43438276970307dc35580590daa))) (q (q (ReplayFast.packedGroup 6 0x62c0db81b5067200da0f3c787111a209c2ce818f03ce22ec46c8b31111e145c24f824b03b209ec4e587cd09ba202a28bc35d06f621b40168aca89bb11ac2338067007e2a02125c88d10ae1e1c34c86950d5a1c8415b8bb5154e21b41bd849f089611a445783850776261c05782d70d1a129411a85e083cf2cc409489db13a2145c1058b6a831f223c2f885d10be617dc2fa8b6711b222bc4658591031e274409488bb03c711a447b86710cdd063e46c8591115e2cc42ce888d0f0e21b427f82db09de17a43348469117604a458089ba819f1eac41388d10f9a033c04e80f703c6063c46241e3813a087c3d5823d029e057c0c2880b018609ac4e2418f91a21f345be888d10ae1e1c59d8bb6819f1eac41388d116fa223442b87871662033c2f98619163e09fc0f18b3c819f1eac41388d10f9a223442b878711b2137406788c51772223442b87870c06063a067c1e303ce087c5be80cf1382279415d815313260e9a067cb31043e2df40678b030e7a05f2067c21f02a6092c1858387074e2dd426085a913e2033c0c1424b96f2092a0f3cb3116fa1a640f382b78bae186c30e8b670e59079e5988b7d0d5a1a540f18ba9176a079a0f1cb31043e2df40f18129172a2dac5808b6d0d12091c34c86ad049a17843968b17095e0ada26ec8d91662087c5be888d10ae1e1c2e685d10bee22bc53f88bb08d2127c24e835d07b216b42d7886d0a1a00b426e818294ff1e1c42b888d0be2063c40585d1074e0ad45b38b31043e1f345be812914fe2dac58080cb0d5a2d4458c8025029e028c021801a963715d453588ae9413061409e8182883b2a8c04088a1104e107442087ab16362dc404e87cd01ee09f44e58bb692cb1ccc3938bc508260e8a375c80b0406027c42b878716461a34375873312ca17743018297178a131c261814f02f214a406481cf015628225e2c2bd05760e84532496584b6065428884a712ca0e7c2614201911e174c2e685f30bea096c46c88cb030e19c42c9817304012dc602588d1111a215c3c3828711b219e445d884102422c0436489db16862e8c4e88103090a121c1958b70850f17cc1434b3584fa047c1544b1b8f562c6c59a809d0f9a2f1407b4bc9842208f40af880a978b2f143e64bc7843a082c5dd4bc5908208445db4bb3898e064c15e854e966b234459a8bb2978708444054bb3911a1e1c45d867910822364598820b0be6186413f8b3d9682197259ac88d0f0e2a7459a8841153a04a44ed820b167a274428b4b1b91a21eac58d88c5176602745e188bb0cf2210411e88d9029e09fc5c54bc3813a21045e0c7ab025208f4155815f04d6202a5d9c8d10f562ecc45d8679108223645798bbf8f9a2ee6573880a963723443d5888d10ae1e1c58d809f177222ec33c884111b217cc30c827f168a0aa432d8bbb01862ef60f58182977302743d587cd177203da5b5c12916d52eee34c86950d1a12a40a98b23098e186c30e82bd0e592ee64208129055609ac5dbc04310152d960b881829637234444688570f0e2ecc45d86791082236459885f30c3209fc32e865b167e2d040f5858316ca05f457e845f0bbe2c6c3a34bb3911a1e1c54e8b35176621025dac15315062c6a5d9ca9d02522cf44ed82a913a209ec28b4b35960222343c385d10be617dc5b38b3510812d2e0248348883b02044508827083a202c5a58840975b15e42d44b3b842a14ec0ab85a913ca05f40c284c5099607ac01385cf0baa0af43568b3b13e12d2e10a859d0f56223442b878704d619fc1558603031e2c5604e8b4a831f09ac10a82ab024a2d3c5be86ab0d46063c57980590ebe2eb43888699139609e458a872d070e0e9c1608bb1805a2704572cae503052c562a08b14831f0854186852f031e2ebe01b81ba975b085429d81570b522654581858a883b020420e8840975717d42704ba98d2a1ab458b8ba7813e2c8c3464b1996062c6429c8738974b024c12c4ba3813e02b4062441d81021f3420e8ba1918a2b9e0af8a9a8e7b1cf40f3c38715cd033e30e830b005a009c1b887330e5e1a343558237019e09ec0f3825a96f314e429584c10e5a1a5c1c4809f074d10760408aa30f56209c45087cd0b3a19fc328868508f22df444688570f0e10741c38ae7168f053c54d4ae78c3a0c54185821f13ca05f40c2802709ba16b41b887330e5e1aac13d816705522e2c34680c1046e033c04d44dd83d6016434a875f0b1617d426e81690bc22a0e11b868c93e316a42d781eb13df27c41b8441d843e107458189e502fa0614013873d8e7a14e439c87310d5a0dc45a3473d8b522c640f586ac883b087c0a78153047a0274598824b0a7214ac260899707561cf420e424b8b5216bc5348b791526092a0a4c88f064902660ae8a9a81032a8c04088190f3a02645ae883310e62a0c57987fc813320640a4809913dd29060ae89c893df20644f787fd10662bcc45149ef8c9a188431187bf150e0be204cc1491146026444c856b13dd02660a488a3013227be3fe8af3106502660a488a30a5221c4424877b034a159444e809910650be64398324813317cc58f861904fe087c55f868305522d1432e85af15d611e408f86ab0e5e02644f284cb06520dc204cc6b10e921ab437486950dc21c7430c81530d1a05c40ca82370306096c01680c1019e026416b83bf08bd052643888730ef6) (ReplayFast.packedGroup 6 0xfd415d844b08b220b4589874e979f0e941c383890e5a2ed434b8027141201dc0654bcd905620bc23c86810ca22e4c5dc4bc7870e0e8a5dccb0113da2a744e987390e621d1c1b984890906048423146dd84de1fcc3b9882b105e20f4309863b082a104420c88370cf2210c2f9892b0a2f145c39687390e4e1b745da804d004e032c03b8a09030606140ad86f58d1a08dc1c485e1094a1bd25dac7390e8e1cb436982870be61bac097828513a2031432e845f070a24c40578b6e925720bc04e809f074227ac49545178f6a1dcc415882f0a2e009c0658077165b2d1c0c24517850e17cc28b82850b07160c32d4517965a1ab434a89d1018a1bec35f8bb516660b040018516976b129c5da84c4976f184c1368b4f0c7a18fc20a833708222edc5aa8bb9177e1bac1ce8bc1178e19e45e485f304fe0a9432e80bd1796008c3ba83bf12492f2e4938763055e0efa5e4c78910b2249a5e3c78310a6249a5e0c77f109a249a5dfc21d177704941554bb986a621e44428b7d0cf222425dbc6130a6a14342988b7d171e2ea45db880d15ce1f3a5dbc6790f922ec6573880697532e345d0cb7104792d465988add0ba617442fb85f504a60e9c13e86ab16a229ec397802d06ea0bc25c7c8c1116619e44634b7d8be609fc32d4aa3819e1b645514b6b8896148c33947298e52106a551c613154626c431e853f16d620e2361cb570e5a265c361871105820e9c49885df071202dc083810304a92dc605187c296d71fcc59ecae70f6925c60618a08925720ac3b9883912ca25c426145cf8c262cec41788390a6e24ac31d84110b9d2cee20c853d0c752cd61a6835109051b4615882ad0745173e4b28add16ae1b441068221165a03f407d89c1018e05e42628b03099617742e785db01362dba58bc2c107552b5639783709257184c29b863b082a104420c892b15970d341a985a692572594593892b013e0e8426182b312e3129c475492b92ca2c9c5ab892a92cb12a44b846d18b5e16a403c86d101fa03ec4e0896506e12a8e13787f312de29fe0ae823c92df028c3da49658e661a3411b838901351b460978b2d0da215e439c492b93a2031406580270e7a08340bc84c51606132c2e785db124e2e8c5b7473d8b5e16a41b887330e621cbc3468739015a15e435546f9896613f426846d9827a09b430989b111321efc31e853f15ce1ff209ec26d043e184c4d88b7d055604945a7863d0c7e14fc29e852d08222dfc37580c303060614010813d0d2a1b640ad46eb95ba2d5c49346d58ff21dbc3fa8926883b21f44278781124d033e5518081019e1f4a13bc3950bdd033e06787ed04ee1fa4327864b0ac615543118b1084ef033c3f687d50c9e192c310862303ee2c4413f856d139a1f42067c7df0f1a1fb4067867b0cea1f543f187ef025209fc15287af04d61072067c0cf0fa90806302896e819f1fa43c6876d019e027404f87af153203dc11e87d1006a053c10c826b166a0aac0da81250312062c4b640cf8fd21fb43b687db019e19442f98619163e09fc14386830cba11e45a0898b04ed033e3f781f70cee1f8c10086d5019e2cd410c841d0f5d033e06781290196276c58087d70eda1f6c35686b10d321d2415b890306d2278c243841308c61ce41c280af12da08d425785e08dab284c4c84517926202da100c0cf0252032c58081f70eda1f6c2e885f7074e1ebc32685291322080459a8219083b2bc43e8420192061ac417587490df1033e1078b6a810302040678840839708d4541418f8daa056a067caa301021eac450841d104e223c067818f013a1f340e58053009603e413e811f166a272c101880b01e203dc5e480cd007e231403382010dd6236430c8b250cba22ec2258517093d1bae40587cd013a03dc02480f1019a080c2ce86eb1176145c24f8a3d08ce0522375c09f111a215c3c386eb0baa175c30d861d12ca1a340a984c7057a2b545e241cb8f56027c04e888d10ae1e1c0e588d90be609fc39e809d0f56079e2488b8a83971eac04f809d111a215c3c381e703961cf65e38bc91189072e3d5809d0e7a22ec0e5849f06f621b4016892a9377049434a41cb889611a44578987015602fc05e81830552180c0e5473d8f56027c04e888d10ae1e1c0948b6b055209e45e08603118a2eec013833995ca03220f3c7ab0f9a027c04e859d111e223442b87870be2173c2fb85f5115e232c2c881e3117604a40f3821d04161aac34a872f0d1a2f244628153178a131a0f3c2a9055609e4135866f0cd603dc405846d0c4e01240a4418f95460204450841d019e1eac4138b31031e03e45a1827d023e2cd414389d1018a032c10188d90f9a21b4058810302f205dc0f38339118a028c5e44339915e27444ec82bd0672121c45d85170e4311a424f433990da16741ae8373147e1ccc465871d094a0b5427241e7911e17d44658a3f06fe0804033418f95460204450841d019e1eac413888d10ae1e1c0c781e70c3209fc32e865b08960ce410581eb16d6060c45d802d093e0dec43643398c3209fc32e8b3f0cb62cc43588b410d82276c5688b8f016d079e551808111421eac413841d019e23640f388c5067209ec4e58bbe867322844628339040608445e4880b0ac2057c344c00f03ad0ce63d58b31111a1e1c35586a310ae1f345d0880b04d6272c13c860304962ec4599424b82a2)) (q (ReplayFast.packedGroup 6 0x2df42e986d3813a27aa2e9c77b10e22efc5aa8b4f0d621d0c20d88710ef604a415580cb02ee00b442f870b0df217dc271889a89bb1dec43880590dda1a5419b826d1092184c2988545124e103c1f483ed112e13742e986c3846a1cea2e9c1951506096226ec8730be617dc2fa88a3112a2cf444d44b5846e0e242f0428783d607840be425382be1352106c0fb04a906460f08724831f129c261413d8d0e063a082c20d1759000606786130af2137409e80010c7e09b4137883d0f6a1fcc57388390a62150c08283e5070e0e8c1d282bb013a20b407b80f10092033457083f508962c8441b844f089a210c41a8601025f163c3138668820b1dcc41786d10e4e1afc082812f0096009c0c8809f0d1a2c8c50485f700ee2dca0c8c0270756032c2608077030904be368882f0fe61dcc4938b93107a20bc368828710862ee425a8836820b1b44082809f0d1a08d40a984a90321041636883a50756177c2ed8389098206443464001819e13743098639082a104420c80010a8a14d42e9882f10561dcc3968105025e009c1098a09030a06a434b8237013e096404980c6820b1c9c361809f0d1a08d40c58259020a094a361c72d0d8603fc07d825704aa062c11b8696825f1cb436986a90e4e1a6409782050d86027c125868c8d8703144e886c28ba72efc5a78b55042210742e982aa8deb0d4c1a784a309662eac44045d3962a1bac3dd81cb8146071e0b1823c8003033c20c8411082a137431c813d0c26071c000882f10561dcc3da87f3108617cc0e58b130e4e2e9c37a41cb8a621d3a000c6130ba604f431c8bbf169e2d540e58a5d0001174e1a98b7d112100065aa8b4f177e106420884150c262d1c3758bc9013a0e742f9827f01e20a9406680bd00021dd45e541c7819e1064208841509ba04f42bc81c7105e20ac3b9883d0f6a20dc3f984b5013a027c1d089eb047a20e40a78531098e173e39384a90d19071e31c813d177e2d3c5aa81c70397106420884150c72184c3fc876f0fea1b5434a86b10a1e144429886cb0396027c34680d31255071e31c8bbf169e2d542e78419082204f43098a5d0ba602741d089eb083a1c841a6834f110a1eec176823d01ee216c0a781c706f624ec51f88808e4327ac20e8721168f1dac3db89268e4303c40668001056612442634001924e1cb400e802100022c9c3778183032a0a7c12b45d38dd622143dd85d315ce10722e9c5d307362d1c4ec45d386a20d2c1a9834f074e1c8425e85d309c20eec4408875167b16440f14721874e12f415d85e110b617dc1bd872110e9297620c8411082a18e430983110626143c28885310396027404f89eb0f8a1e0407886950d1a0334495c23504b1072e56e8b510d2a1ac43658517039617822e7c4190822105443c8bc10a622ea228bc5df0712297209ec13d0a7e1fcc29b8b3d1071137606786130af218f431d826d04de10542088419105e20ac3b987f30f6a20dc49585cf107a12d442185f30a2d12d64188bb50aae13741ae837b105a00b417982b5057620e40af84b509a9137624f8a3d045213725dacbb5093e12741ae837b06f20f7c4168ae10c0200b44e082f1072a02ac16883d2976b119c2358ae100922a022e7c6130c7a09b431d841904de1fcc208892b082a1ed457385ce8d9b105451445798af21b3440787911032205440880cf176a2f1440f8bd10b3a2f3c514863f146620a43078611066619e4589881d17a708445c84bcf901e1e4440c83370f662f3c57385350fe12f46411853f0fe2057c54d87b2978b2efc40a88110a6e14c42a18823179e28a431f8a331052184433c8739103a1cc40948bc517712f3e5df881510221dc420a8411103a19e44148bcd976e249c08f828305492ede1058281054515e63668819019e15e44118bb512aa190c41484150cf220725dac6cd019e203c13889898f662bc43f84579901e1e4440a88110ee2087c2d485790c6f2efc31e864305560a8c30786110832047c0f689268af31e44407821f0b5e205440887710af2175c31b860f0c220e8c1d28329013e1cb439386970e2a2594504802d058115e640782710fe21ecc318859d0d0a18ec59d84110f22203c23c881510221dc42bc873d95ce207a2bcc21f0b5225942bc809f07421a5c4c4872c8af3259410f85a90b5e2cc45da873d06e203143988737023e1ce42bc8698976b0aec4e089d1074e03f44c946cd819e1b343ce879304da1e643b487950c262d3c31e863f082a0cdc20887a1176a1e9c33c87ad0be609fc5be82a505461434597821d124d2ed63c9826d0c261e2c31e853f0a6e2e963c78ae70f452a8e2ca86728d9b033c55186cd113a21c4424877b0c2620cc1368b4f16aa2efc31e863f0d320cdc5d2872d081e0f9c44b8679114617cc13f8a20974b20cc13686130c7a14d429887fd1132057c54d87be9627153436ec3170ead1b363098bb7107a20bc41587730dba18f431f8415066e10443da88370cf2210c2f98b130e5a1b3437a809f073a1a5c11a85e102960964129810501a51bd618b87570e4e1ce439685f3176a013401380cb018e01dc5048183030a1bd42a681a90d2e08dc5d24b138a6a14c43f9874f95ce20e236ec773105620bc41e86130c6209bc3f987b50dba18e457388390a62150c5e688370cf2210c2f98bcf013a027c59180f10d2e033439683870746) (ReplayFast.packedGroup 6 0x3221e8c55f0aa60522096c3d1025931de0fd824298eb159c2ab814898e7035c07a4c71833a155c2c6852698bf035c3ae4bd7869a2f5a4f8c02113e12bf65ab8afc8a2f0e1c28b4adb855e2b6a4c9c2b1132513ce31586270c5231b2119c35706b613ca117c22f00ba08ca5eac45317a92dbe1568b6e97d3088c5f44b3396ae2cca4f8cb7f13e12d061a88b4095fb0d4457e45178bae145a62ec2ad18bd2ace1a88ab28bf717ec62e4be386a62f8a542c34d15092fce1a88bf28d1f007c3474a4b86a2292a54fc351153d2b6e1a88ada984f17b452e4687855a1a1a4ffc2b113fd264e00f8992968f1eec5a3496d8eda25b254bc6110e7524de11a8a96801b003449b4c1d8c0230724f3c4b313cd2cde30b8b3695df12cc57744498abe112253dc02314f52a565cb8a94984713fc6114b998aba309a5cbc55b172d2dee2ac8b98963b2dec58e4c6f8ff60c92636c817064931ae4458324987318b461c4c6991260c92633c19d04cd0f1e44f839111590f0e1e383c305fd31962f284d095b7114c2278ada841314ec10485a898c70dac095848898c312944fa4c5f857223aa62ec45312a2175c1dd4c5b8c1a196262cc0a30f8928763158a1c98af148462ac3970bdd314e29f895498a317e414085850cb5313e29b8954989b289c3394c4b8c4a0992624c2711281311e41982190ff931162fc8a6e98870d6c1ac8668801b0d541ab800c98831ac4365892701a6186c12a4115822a02ea61fc4670c5219b261ec4b70b1a13e23dec7bd064930ee1ea843114b92436445890c9337222c4cd4c398c4a18bc0a448f386ae0d641ad860111e60f4a61bc9fd0c7530d630785310c7930ce1d38c318bb6130a617c3690905173e25385ce985b17ac1da46878d0e1c4415f4c2b8dc21a52614c1e103ba138a4a3c6750bfe251a613c4fb129d0fb627d83ec984b11042b1864c9847163425b8a6a9843163425b84f091bb205c46e49b99372206a60fc07300ea16ba60ec4690cf219a260dc07500e2121a60cc3db0001305e3458c158dbe05b2609c60f0a6a18f2608c6930e92118a3b2c2230a7a1d92607c12101912fae2058bea981b04a4605c41509093026298815311d524860538920980f02740654c05903e300e29b85a89803027c3454bff8822249a5fec329124d2fee2f383b297f3103c308863e97ef04ac4934bf5843a04ac1554bf388aa11344934bf197be130a5f7c183177e0aac15181e9023e26ca5f6c2810506249a5f5c2b507692f9e2968be697d3083c3b2892717cf183c31e4be585920eda5f1c57f0aee249a059c08f0165255e2fd857b12ad2f86205863e97bf175431d4bdd84e20a8a5edc64b0b7619325ecc369090d2f5e2d18a850c2a196a5eac2a90cbe2544091812b0afe15dc30b892715622a1419b848297a31aac3518036978b18545e24bcf870a0eea5e6c281041e0aa25e5c391075d2f262bd8aad0cbe185454f4bc58c2e249a578c4c7004a2bc25e0c4b70bdd2ee621483b0976b185c32c4a8586de2a125d6c17901952eae16984e0975314ec2d44ba78c4610a43254a8d951a1fc25d2c6210c91133e00c84ce972704a44e84b7d872217ba26bc33f09ad2d4610f89e4967b205c4864b23876a133432641fd82460a920fdc1fb03fa19aa590c71b05a92c560fa81a095e30ad417f4adb85aa2a0e38e87268d6b138c270816b0d6a0b5252ec3af14ab005c1d8424b8a66092a4ffc38b071a23aa347c0b1015e1a3a4c4c62d0cf20a443018a548ddf14dc37782bb0baa130a4b8c5fb08a619624a9c5fb07762b6c32c494b8a8a2b3a3abc4c30bb60e8a39dc4110c7d1c8605187c68e170dbc09389528d2f105434b46ef8a6e298236cc415070a17ec22989ff077a02f424246978c2609b431f42fb893e0bec24e400d801a0bf231bc6990a9214d4208872c8c67105431f45d390f22f022bcc52902c61be21f6c4b311f906a6094841509120e8c194837281f7057c37c4001819e0fb4308860f0bae000440781a90f22206440a88110ee215e43198a33074a0ccc04f872d0d2e03ec3f8821112e20aaa2bcc001019e0fb4308860f0f2206a440c880f177e205440887710c8610644cb86a301f61fc410882ab0546047c01b892703ca06ea26ec21f0c6e16a21f6c0011032033c3c881a90c7e1064208863d101e2efc40a88110ee203ec3f882110a6a151415582a3132e1cb408f8711124e2c540f4818302fa00b40a882c10d2e0e241d34257977e2f32125c4a7159d083601f80f683c7259447641a98002033c40782710002262207dc00115e21eca000c0cf0af2000407d419581fa042424240fb8f3a1e4c13686130c7e106420884150f1618f40d487a704962d3c3cc87950e5a1bbc0f1827d041a272c1528235032a03ec12b41e38f321e5439c87470f422d3c3b4892700d2087415582a300e209e413f81830f5a11840b2879b0c06090c0558b5f0f3e078c05c894a841b09f410682a4849714c429a8ba483531e2c3c9826d0c2626c429f8ba4800300042bc80cf10661b64419826d113a2d543bd8871177e2d3c35586a30c2618f431f83370d5a212426e85d30a6a084449382ab07d20fb412582370e16096406181a88497092c345470b846e026c12c80c1035306a40c245d3913220cc5aa877b10e22efc5a780590eae14a419b87fd0a9a057c18a850d0a1e)))) (q (q (q (ReplayFast.packedGroup 6 0x3b4006888706aa0d6c2e385c30cf621ec41882030c4a1e6c09482a904f2098c116806506420682116c62504ca0034031864d136a29fa076c831045a223c0768355001a0d6c443867b0b92080c18f83210632125444985bb18da170631286488b770c7c190835506b20c6413f82a9023a127c21c87bc81db08b441885bb110e223c24a80ed11251256301849481db223c43d800d063e0194031805f06420c642e0881704fe1ef40ae823d12021e6c09c8ac5019e080c07688fa8b83003444386250c9217040ae8689047916ee418822d111e21ec18f832106321fec2dd826b18da18943cd812911ca09e415482110fb92396032832111c916ee41887fb10f616ec3ee48e58342098a12bc35706b20f5465b422d845a20c418f83210632095c13887fb05f702643de425784ae1f720e2c5f3038a19e44494257997a21ec423877906960c7c19083190c7a18fc19b82fb1126239443984110f7a27743fd8c1304ad277643d82fb112632f431f8337108e1de41a58ae710fe14c412bc2570f35239665e863f081621ec18f83210632239410887fb0f7a23ce0ae890091cb0c7c190835506b20c64155811d09360f6c3cd885d005a06143de85f1829e240217dc00d110e0d541ac835b0cf21724337820304f20a8a116c83106b20d6c116889305f6180c2f8867304f20a94094879a8be317ac65e831f06420c6431988730c7e102c3de85bf814e11fc48045bb97a61e6a2b9c12b0d3111fe00c83b485f70c7c190835906320d6c1194241882a0aec519423384da327a116c479106218c4006888706aa0d6c32886810b92222c032805f046621fc28084fb0fba08b442e88e5047a02746604233840631243fd87dd046609040ae879b11de2a72120c321063e0c643de8c490ff6080c30688470ef20904154828102ba240465d88730a8614c454f8c0a848318342f988470ef20d2c14e81291442254432d844f08fa11fc52985430a622a7c3938c51050e07ac38e869f05b213040c182ed005d08ce423877906960aac5db812b024631ea0e0c35706b617a42f184f8801b221c18f85290fba00342dd81c10ac22dec3fd888f10620844138857283831f7443f883103821fec0ab823283831f74418887f110e00342dd81c10a520c7c5cb8c7513ba053c0a98241110616fc17d8892848327740a788470ef20d2c27f885d0482224c306863b197221cc15d84190822063c61987270d1a027c3cd4241863217fc621860b09e609b431e41c586ae0d641ad85f10be617d42fb8893110621dc33781c511e617a412084f893bb265444184ff10ba277c439815d197108ce43f852906ae0d6c1088995110605f456781650946181c27c400d8fba330c43f81c10a52221c1ab831f06b20d6c4ee8b9718ea003444985bf1106286c11985ff0bd208fc33945bf906226540a78cbd063e0c841aa8359063218f431d8cbb04da102c43d8c6d09e61ef433c8267093e072606f823c801b221c18f87dd198627745cb8c75106221fc294884706ae0d2c1908355063218343de89650c760724252899518a2130c0a782b51976240443d887313c20e8442e800d07b20c0443b80250f36031c598868e8393221c3ee8cc313ba0d541ad85bf0b96072465f45bf910614a4443831f0fba222c66189dd172e31d4306887f106217cc31d863d06420c643de81c1108e16fc662820b05360a8432e865b07ce331c26284cb094e0cc40c84cc7910e0c7c5cb8c750fba330c43f8529108e053c0bc890110e61064392818f0742032c3cd4cc5846605940be814f008607324eec83110fe14a43fd81570422265444189dd0465330e2948887063e15845bd87fb111e20c41388cbd0c7933065c9879a997b0c7c190835906320d6c309860d18da299c4494cb78c12241a64fca6718d928d610b89268ae70d641ad82a312aa09e43378892892b187c33a8c42838b180c62141c1863e019419081c1172e06820e0c065064206842b98887193e070451a81c5038632dc48885610a5221fc43984a506ae0c7c190835506b20c641ad89e10986217415a800d060200245338681092e125407b87bc993f223c4438561038632dc2b985290b760d641ad8a67112620c417dc7dd0c1a21fc25284d9108e0d2c1aa83590a0a32e44398c510986259431d8cbb08160e8443d82fb09320f6408e88770f362cc464f457386420c644438883197a15cc0e18cbf863e0c8418c823d01461ef265ec3210ac213ec58a8232997729844398cb9863e0c8418c89010f7932de0328321034532d613884150c85245e3f787e7122e1fa20e9ca5f0ace074a659c11d055132c60608182995f18b428c85ef09f20b6c1cb4aff95fe0aa2584cb0915b132b615d8ad5932e2b52655c43d069132a646188cf0a6e2352653c625123d32963f1821f116d328e3068950994314dc2654c9f8d1e031264ec649068a192a516c8d7117219e4467431d863a28b264dc56b0c461932549c09f1525326630b844f0cb2167c241409b815e026a616cc2d0c992d7621c8b5c8e471c8c0dc4c978092074a64acadb09c1324e2e5833d0b890f4e16f83d29923057c4804c8f857630ca646c5550c9d322e32e81ed0cb1322609380270191321e02c875e990b18bc641c0d704c9320601d80f698ff15543244c7d8d621b0405b4c7b8c1a30d44aa863f0a86103c4934c79805a) (ReplayFast.packedGroup 6 0x339e2f18ccc99cb0aa40d18487043a2b5a5eac21f17a902ce59a828308a627b45af8485016604ac35f8ad899c7157428084d099c310b4078411786b6045c0774cdf8486098c66ec1f502e9336e2298b5e99b312140d1840d0e7107f614181fc99af114c5e74aab869e2aaa66ac2af0bf6212a669c01f004628bc3be4a8388a625442fd8a390906185430b82d706522a0a668c69515b2082c1544ccf885210ec1d68cc106493336666864a977b114c6318483090a0d7c1508123053a25442fd865f178a0ba45de4ccd8c9a159434149f7888227da367c2bb0d9e274a665c123090933265cc855d0032279a663cc8b0e4a1962662ccc312f6019a661c60702e60a341214cc18c422f0265fc00b00320c024aec0a712b92be657c88d6997b102c242474580421d1265dc62908da19ca65cc33f0885094e1678252996f20242b3855718d516562ca832490bb1ebc42e87d08b8b173431945c385920eca045c5c30116171264fc44b0cdd31c62388672988714340c8456f8c96327432487cf0ade2032615c50b124d30662ca84b709f12fde08589b2973b10b42208c6a963b2c742fa85f711512c7645685fd11912b8e2ba8a1c8eab189c3aa42f787620bdc1da4a5f8cea192a528c0d70649287e1488242943715642b4832493c3045412149dd82e62b8a4c3c37309050d5621e835492fb0dec4494925804a0bfa472c6770cf22342470ca3d18d5224e2c884ff0b85223e31585ee911720f42aa8b9c910f19d456f48838b26019a43fc2df079107ee0fd817490f707dc48f4877912e10e43df4873917a10e43e7485d885a156c5884847820e0322418c5fd1129205e2c884f08ff7189c0a447dd8252032218fc74d08c5074e1c8831e801b00340e94325801a0c92338c00d0ce11e6e0068a5e822300340884779801a25f2033c00d00cd1b6e00688e08be3103c39c456f885a156c634435b81de03dc1fe80dc86b3294447f4355814a0b2c1db434b801a290c1924321896e18b4638431f87ae236a18cc40b0c990bee1ca8c5e84af04cc07b4231963a202c2b088d083a3227c3e5843f11a9068e242832b090d058621f842908761ef20acc1291389036e17384e0800f001c36d8158801b00343ee406585a60eea031c53d0c85017e051804301e90036418806304ae0c8417d824501b6017c006859d00ca08c42f48cbd0c7a14a429b853f10fe1fec0b084d50346004c0e842fb81b6003410f806304ae32f4318859d108e1de41a5835506b20c6427988930cfe18f429e852d05460aac5db863f05060474205849f10f6103c5fb40db80be00342ce8065046215ba031c2570c6200342ce831f00ca017c1908319106208c406d800d1062087c031835906b60a8c13c8265102e09fc17d88928adf095c318831f06420c6406dc27101b61ef226ec21f054507060f4817c81b71fec0ae856e80c70c7c03180db01b9038e29f863c81b709143cd831901c61374279889301b62a6c12b800d029e05743fd82150a7e05f42d481650af6070444140db863e018c06d44dd84c6019419084dd02ba068226ec831001a087c02f859d00ca08c40c382570c62211c3bc834b063e018c06d856f0ff614fc1388c13037616bc321863d1722137419786110e5115be006859d06420c6402180a303ae27ac2b740e3801a1674032805f04f209744188231001a087c12b831f06420c645ee87fb0f7a057411e80e3039912562058a1284af095c41843578a5206e212bc88f063e0194190831904ae09e424a889304fe31b43128263034209e4190831f06321254449827f18da189413280630132036a12bc88f04ae11e4445800d043e211c1a5831f06420d541ac831906b617c43128a67112617cc3cd8b6d023a047c09287bd0872126c472887306ae21dc1ec885d005a060c50488870cb616a42d6865f0c2a185c1968924910f00343bc834b110d2396006877906960f6c326885d0a5200b42d481831412221e2bd857f0e8b30ac0b8435787720d641aa800d111e17c45b6811d04ae0c6418f83210f7a10e424d835b14ce224c312821f06ae0e641ef874510fe193429485a90af6220c30384b3143d1d16447825706320c7c19085f10f3600345b687bd0872049408f835b06b2299c44986251426222c00685f3111e095c23c821f108e1de41a585a912ca15fc34786ad130e30045a045f1911e095c445800d063e0c841aa835906322db408e87bd0872126c60c885d0f3602042f88b50892b0d641ad849484af003443d821f06b20d6c3cd8ac504f2095c24ac61f05f7180c3394257801a087c43d879b158a09e42ce831f06420c64449868304fe31b4312826504c61894031864b0c9223944da81c3047908ce4b28170845b12a40a641c5823a033a076c0ab07810036116835b06aa003444380ed0b86171c0e2887b0f36223c101831f06420d6418c835b10621a041198b90838b1e6c116888f06b60d54006888701da170c2e382031116211c3bc834b038a19e441888930c1a0bec3fd8271092a28a41558125023e2f744aa8c1305021524493869908221d143b0847910e6106c12b83db062a0fa41f3887710ba19641dd82d30b0d0bee18c831f06420bea2ddcc010d5912561aa835914520aac205811d093508b6076800d110e0d541ad85c70b8619d433d887b112620c4101822d102e09fc562879a845b)) (q (ReplayFast.packedGroup 6 0x34161088a70861302cc0948b39164e18c447c82a90422082c10e83090816104c6ad8d8d0896115c22986b10d321bfc5de827510fe04a4593859d0c62196c0948b3908ae01643af86ab0ea6351c544c65b02522ce422b86b10d961a5435f86ad08a62e1454f8d050a2612d40698a89046a02dc60080c490ff33b457685e90bd6178c311887f0a02112447e8c6e90ff0f8c3fb886107da21fa6c6cb390b3a18c424383730e621cbc37b86ab164a09d26bec50b11f5356e059830902520aa410888f91672356c23d8d75805a2e4c1d082f29ab718c46ad865d0c3209d26adc7030cba2ef6205860b0c2a33343fa8aba861304a4154821d0416084447c8b8516722c9c2ce86311996121424486950d621aac35684530e3a1bfc39782750c322ef41b982d506120c341948d3d1a9e196a69ec3ab074630042ed89f8977b186409482a906ba0b8c016835f07c62ef41af861902522c9c10e820b00b21d7c355875304221674318865b1a7a351e189884f0b0e153c4ca4d3d8c32196c0168129164e087410586950d7e114c5598d298a2612d45b94bbd88a604a4154821d0416084410188f9164e1574694884b0ffe34141f68bbc9a53112c094865b0aea171c27d82df079602ac0644bcd850604a45e6848509122a4c4f1845306de2b64672c6bf016e330e48180c8960b0aa41118b0485f710b417d4aff872e04546608cc303412a0e02e813881671e342a080b28b7b1434392454181461e2a059c5410f4e2a0c13c827f0f22189462580b3081619343c585550ac62942059c7a90f4209e413f87910c4a08f40b187a31896033459b8aff05020a0c3b48ce501661e7c69484ff05b6308c65f83770b7a0d2c3264d298c4a1da43ca87990f4a26540ae878f0422092c69e818499cb1e5c36781630f452a0e3d087690f2a1e64318823d038e1e8c6a3840b0f1634a43cb8ce50f4a2a0c27f879f05b60dfe0088cbf01ea03dc1bf810d027134a615d8d29098e175432e4d47838e1e8c3d0823d0ed21e543cc86310d9e1e5c67287a5150613fc3cf8c2305b6057465f878f06ba0ddc5798489064a1e2c6ad879099cb194c67245418b3a1e843b487950d062bfc2a0840b08261034325864f0c161b146ba856d192a1e3a57fc27904fe1e4431283fd989619243258c9d07fa293419245418ed21e546ae854116020e941d585d71aea0ccc6c6878c8a83357466587690f2a02742a087a3146e2c0c1d182bd1a8e113c54f8be31af915066ae8ccb0ed21e543c6821f1b1a08f457f8c9902be2f8c2a0878e9b1b332c10f817d15fe0a8c2d781eb0aee33dc54249878d322a7c39b89869b1714f45f14d8983d2138a6c3c5690c9936161d58489019601d453482eb06e600c4350873695c311042168ae09b0718943254d758cb635d432e4a35982628d22e9c4110ba536062f48779045623fa6bfcb33000602dc229893103460b026bec20f15fd35163128d449af71c5415f4d798c96327452184449aef0abc0028cd7016d239e47382249a93104c1b18488960b2f341548d4908ae2c126bac45717c535ce3128d7114a133fe2208cfe9ae311046b7c56d0c9935b6345869d006135ae5eb865a95fb175c30a8afc9ad3185c227865c9a630cc46984cf78c2e113c67b865c9acf259425486350bc126ae0b189aa9acb1a0c6b1c5631aa92ee61c98bb89ac309c43664d5f8a760da453c4ccb88ae332a5ebc2a9091207845eb4d5d82560aa403d84889ab704746704d5986a60d4432f4d57928a33326aac5550649354e15a84ca9aa324ec41d4d4f950a161c392876106ca1a626a6c80b04da1fc236ec32d0db9352e2ea84c69a4715ec6914d4997c62f1432d4d478cbe197430b8be29a8b192c64e8649085a350e2aa82f89a830e8469cc5cf098d2f5e03d805917ae1bcc1124653894a113c49d82bb057a194c32d8aad1a0a160469c8c958256085c15446538c2a194c64a4cd58c6215ec4ca8d390a52151c326872d081615cc2424bd584e229fc4044bbd99aa22a4440886708a625445ea8bbd0cbe185430b84130e4934fe0358bd09a7b14a42a3864d0e5a249c205857300ea122269cc99512760af436ec6dd0a9d339632e865f0bae185430b85850af633940918d388ae7048c2b9491d99da17ac48e4d3b8c1a2cec5f14d3982561a645e28abb090634de19483a29a6b08445ee4d33857a28e4698c3370995338606b8ce0825b01e40964d2f829e131a696c5551621343e03b8d0e8d730e8c39383890d720282541c3b919aa335c4a8834f05ae185430b8a830e36104c39c4cb9808603dc077801b07fa32e2695c80305761fda694c457089e0aec26386cf0baa129c209847d0cb61ce41548287043a1ab218cc3190909349e15d893a9a4b00641d94d2389c617545834d218c9619245268b9c9a3f0e0c1dd4d1d820e0ef268dc405072d346600c83b69a2f084c67a4d15894a252a689c2c70a020bf2688c43f128a1932687c07b090d34361ae8488970b113c5c24d0b98720442684c7590b11341e1c6808f077d33e62298cf89a0b196c6288581153d340e2ea865309c5340664e88b70aaa33fe216832499f31b3420a8cf899fb1e6c0eb4cfb85460a9410e812c99f3288467bc29d090933d660d818499e70abc158884b19e3114c1dd4cef978a1782676c64d0c9615743414ceb80e204b2674c2d30f71) (ReplayFast.packedGroup 6 0x1da43d5878d0c1a10543668a610f1609c43c78cf70cb635746658d8b0a1a028c4f587a30d9e150c143898685d3332c6b540b38882361a014c02901660ba43f1836504222bcc13c82830502207423d8b310efe18c45a08c4b019a1f8c426887916e208f40b188b30496276415e8bc50dd62f441c383f50816063223dc7e30efe213443c809d013e08f40b188b302fa061451b80270ece259425481470a8e33ba1b2c77f109a21e431887e304220aa4092811f06be0d940618afd0402196a1b2c1850fc50d7e32e85d70c2a185c0c280c306af2ae44fe42e9805206f44004201830a0a1c0618b40837b2dc453f406b9ab22e2201cc0a30f5d00d62928b14805308040598129164e00a401c841308160a04141827f04f204a459c80350536085c1088bd10fa61894131864d030e14a40de40358816069413c812905560ba401a809d019601ac0c680a314e900d613f8279025200d454887d2806b01a40d28625031a098c326803500de01ac526848701922c540d084530156018409c80f70f82182412142e982522ce4206841308160a04141827f04f22b6438a86bf05d21bac5e8818d0fa6031459c824b13a235fa174c28305021aac35186ad0d32102c13f8279073a00dc0c688110e5a2f1460084af0bc21f4c0a3817c831b1894131864d030e0d5a01cc029016608040948b2705020a0c3688a9316722e14242848908a6195c01c8c6306ca085c03a806f0196032405b86bd0d821bec39c8c010dc61c7c0c684af05aa06e429982c10746177c0a6818509c205ba01cc129090a195c229848916722a4c368828105062b6435686bf0dc202dc4ed80c918020d7c108890305d62acc17483a3031a12bc01c435f82522ce414182810d5a1b44549848508a62b6435f80b713b6300406486ab0d461a6439b86e10cae122423d835f065e0cb448187190371168e312826288f71b4454f8037031a12bc0dc852f06e600b417582e9074600e627085df02de0532014c20104fe2f5c2058a8d0d0616742068413016604a45938281050618c459c85a3177a00a403d8d0f00e6112c22980cb013e0e84179887f0072333431287d280731fd43f886250e4900a631880b30252080413f828305022c9c5eb840b151a1a0c2ce8b390b462ef420982ab04ea194c37e87030e2a1afc01c8b57018a032c55d80291836114c05b8095071217841d384a7058100e631882750dfe1a9c37e86bf0e3a1c0c2058b390826194c5468683081a2c9c04f83a1007211ec243807d0896114c014887f19a911ee23d807506d619640648d77016e2aec66b858105ad2ef635888e70dfe09d415545a38166356c2d14a8d8c96189454645a3816604a45eb8631040209fc593828305022ce435886ff04ea0aac34c8bbd15b21afc38a840d0826087c67280c501961bac4e885a3090e35fc22984a713b202dc1cd8ce7812a1782672c0b302522f5c318820104fe2c9c141828116721ac437f82750556087c34c8bbd15b21afc20684130816027404f83a1047a32542438d750896114c66a815f10fe201a66accd5199a189440f88111a7133563fa8d39100532561ce8b390d5a1034209847b0b46196406481811aee249c6008513028e17825ebc0b302522c9c1008631032f04a4242845309122a4c141827f032e01d403d80c9055602dc13a86f70d79065e094848508a6122459c8a930da20a04141827f15b21ac402c86ad0d7e1bfc37680b704ea276c06482ab18022f5c47385a302ee0c3419481970746177c2ed814c97af04a44eb8bcc8b471a6439b88e7005a0dca1f1c21f0fd508060598129055208041f182110f5d0f8e0598129164e080409b86310b06102c3d88ccd0c4a033a100c0b304021a0c09482a5164e0aa45c283e30816104c3258d830c9e188c31085a3043209ac41145a39ab22a545b687d716090f8e09482a9054a18c436884850912112c229858304220864135820711560f8c4118ab30d9e189417d850b133219222c1c129090a114c2448ccb0da235745c282a91ab20a945b9865b0b462f5c0f08cd10d5a1c7435f86f70b0600b45598d2904e9160e6ac86ad0da2160c18683291a9e0b5469e4b738da2175c69b8d8c8e4b333432688030a52173c26446538c62182c6c68ccd0fe90f8e6ae812905521214229848919962e146ac8a930da2160c19483a30bae196c0f08ce50d290f3635f8b728613309419242018b3a02cc094863106121f6c3b687d7054a0aa45c283cd0fb20f8c20584130e4a112c22b84530fc2335464a898b0fa221fc0648ccd0fca02ac2f5865304021f9a66ac7d70eda1f6c2ce863119aa2e266c68b8911cd0f8e3ec82a904062e143eb876d0fb6167466584891aba0d742c18329065a0e8c2eb85db0cb613242ba87e50aba14042e343cd816604a41848b8505520a943eb876d0fb6167417183e31b1e102c20987250896115c22987e1079a325466ac26b040e1f4c6c88926879b0aa43eb876d0fb618c43e88d8d199a339c32d85eb03c20f3447380ab13160322392c41308161f5c3b687db0cbe19740f0860b0c2a1c946768cd50fc9363e15487d70eda1f6c31884850912112c229835f0fc2363c13582070fa62acc6c8c62505f6142c6128b109b1f332c5eb865b1b1b186430a861704ea1c0c3964d5b843a2a426a3c09d038d160e1b987310e5e1ce435586150b05))) (q (q (ReplayFast.packedGroup 6 0x1fb43c38857111a2314468821f0af629bc57585ad0b5205ac0b4832d189e185c393873916f21a340cb8ba313b1313e1968aad160e0a0c4ec84c116f20e1c1f383a28e4b313c3f4872519db201c672c0990f911a9e20c86a699ab337c08a8264989f313c35c8cd5158d335e4bd80bb19bd335630684d90ca214dc66a8cd7122d335629b857b043e16a2627c60d189e1f9431e84dd1452275c296853d05020a0c20881250839300e3d58cd50f4e18342bd8cd718061e8a66bc29b1559335630687a713621e8a25cc51b0971065e08f8196800f0aec4ef84c3186612a404f8006992b10e40e24c898d1e0ef25d2c62517122e92641c6210c460c9263ec02d1a092ea653a8c4118a6192c5d4864898a7188431187bc988310d42b6864e98631894324864b193a2f5e2aa8bd5884a0c925e6c5651302193c5dec4350d892ea62ad8ba0974b19243258c9d0ab22e8621287bc971310e46c14b85826200643cd89c88d5f2efc5db86ad0d5e05040a3818096cb1f0457387fe8e431c8440249bb823e26ea585ca0916c92c1611886c0958f200c62c8a7e95730ab415984c2952300740618a6913152a3610f8aeb17d92a26016818293df30e4641814893b3087c585818502d6262e013802d13dd23f600e88a98042060a390c72114fd21fe5db82a5020233ea392cd1511811c7e192843701ed1c6609d8435084a31ac4cd8ba4875330c41d446e384322ea236cc157036d1ae61388c528ca70abc15984e08ba70e14032459b82ae14ec4ca45838a7e1f22118c15d0fa100a603580290fc506f610882a2832f04943564029832e19440358399037a34d401441bd80d606f44004029917608c401441bd80d606f2174c5570649065e03581970463053c5d0419780d619441cc80290f42065c118823996e227aa118c8bb05060a044b3880114522efc60984190ba5065e328806b073200a445d87a10c1a0a0c140884d0efe21e445981971662276415e82310822249c2538531098908c64f68a930c7e11ec14e80c4832f19440358399005222ec3d088b3109a1dfc43c809f032e10642088d40832f19440358399005222ec3d088b3146e027c306827f0efe21e431f8a5307460a6c25e817d030a1784013814704722b62035c06b0922065a035c19705d2194c2c1859b02522c9c04e8129054a35641188b5700d508c609488f903560aa2035c129170a0aa4065898b0462104c6c68b050cba115c035423193fa08c22cdc1970ca6166c2c1c583032d194e1748197029e09fc35c87910ee2194c3e946b9832e0ba413c814f0b061ae43f68c4b047a02743128129164e09e432887db0db2102c325864d0f5e1a0c2b18a4d01ae2c4236cc129179a361235cc19705d2160c0948b27029e194e11e809d02522ce40948283050209fc4e889db153a032c56c86ad02f21c5435f86f7055635fc0ab82748b07053c2a0823c85d318c40cb82e902522c9c35c86530b06166e094814f047a02742cd80ca8d730ba40cb814f0d721b0601c823c8d7308f404e8283050210543068cf9153a276c5498b2908f50ba620a8631032e1e543cc82e90f1e28a4529878b19ee028c4f587a3098214c42a186b907551a0605187ca8b3705e456241978ca20e640cb452f8eda25b411a8c4088f7007c63e43cd8a7e16a21b2c15f06c903a607481d686cb158447e85c7039e066c2cd432f895a138a174cd610f5508c632e844f06a21b44174419780520d9423d8197046235843f642319ac208440948b2705020a0c42b888d04622794548827f104e223442b828105062b6434c87150d7e0cbc55d824b111a04a446281c7013a35fc4ed432f842204a413c8a93091212142298681064e0cb41978c390372061c1314231970a2ac46a481850a5e009c493419782522c9c1408283032e1fb43e887d70fb6183420a8a61007227ac3f28cf915262e1424486c10a8614c403a83cd0e4d065e0948b270462065a366c7cb01462f52360c4150c1a2e1435389270d7b14c431d46a78a8618ea118c4150c1a04a414082830d9a298414d8b290db22a4c3688b8509120cb41188a910d011a8e12186070c1222a2340c28105062b6434c86bf0e6e02dc63c8372846314b4542419782522c9c140828304fe215c446880b0f9a065c4138413081a1a043518bf50556275c56c89270d321afc39b86a71aea121c43684530462129c26383a10736276c2f08095016d08c6468880b118a08c40af85011b0223f2353c413192a27441b946a384f20a6c13a86ff0d6201a40138c890ef205ec05585e314291a066c68bf5178911ee14082830f321e543b487ab0f1a183420a86cd14c209c414e829b0f161e3c244832d014627ac3d185370d9e14c40c28075130d0d96014868106ca11ec32987ed04222b12329c27111f111ee0948b2708f6160e3f687d70fb6183420a865d089e0ba223dc47b11f22b14101821d04161a9c0948b271ab2194c32d85750b0609b435188228b0704a45938d590ca6197422b86b10dfe215c2c1827508262a22353c245158a082c10e820311f204a45938d590ca6196c32e857508ae1ac437f82750d4e1a8c42946a7882a197432d8ac5041608740948b2714c2143454f832d09111a8e20a8a610a5234342e446538c1a215c2c184131b1911ee0948b27158e1fb43eb87db0c1a298432e853d089e2c121b2c7990f2a) (ReplayFast.packedGroup 6 0x3f46258115030e0a04141802908f2087c47e88810d4622fc5758ad3013a08f4390814f0a7605f40dc8d330b5e01bc4f84ad3870a2cc45b38aad15560eea47eccfb0c4a0a04141802908f203f410f86310af623f43298b7f0b5216b42dd8529065a19345e289d908162efc0d98b7289a709e467d862504c6337407e8c4b022a090c2f2821f0b3a0b8c2838d0d15a6134c11e4d0d81fa087c68688bf13ca055c3904d0d81fa087c5bf802908f233ec318857b11fa27940a7823d0ca602741ab85ba9a07102c02f4cfb8b3a04f42f988d50d7233e6404868114fd2cee138863c81fb03f42f987a89373208440f89b910250fd61c383f487530af429c83a881fb00a42ce8b3b027a0e6407e878b087218c43c68cf7819e087c65940fd8b3a04f459d80fc8a5f1f6c2974a35840e28d24ecc34d13b132be25b8cae93170d344c54b35803a34fa27ec5f309f914be3eb852e930f2cd44c34a3584e228d2657c323195d0d5e306835699d70d4c6a74cd9967233624c5c01d131533463068d8c9977189469044ed8c0613b2607c0b1181d04b61a6812c986319ec6184bcd8cf62f3236ec34d0db9173e2fc8d2285670acc2e747198cf61c6264dcca71a8931d62e68d0290bb0d1442e45d38bfa174a555c023155531862fe8c6094bf187c52f497d8cf225f2447c603111d313e2168c9a9833180465d4a1f8c06287a2dec5ff18310f462b28c7484ef15741e840fd8c4a00a423c87a90f161e3421c821f05460aa43c587990f2a1da4318864d0a5216a42d7857b0afe04b43d28b2f020203f430385bd16be1e8c3cf80b315da12cc13b8324967f181c4644b3b84fe1e4409e8029167e2cea5d6c439086a10943d88a570f792de63e28b2b0f612cfe14d827905062cfa37fc29b05060a0413f8ad90d621b8437f82750467166c1194b3f8c4a099423c878b0f1a10e4642864d0a5229342d78d73064a1e3c19385690f46055c0be8185151601d44f84b3b96360a0c140813d0052189423c87990f161e3421c821f0c9a14a4155812d0b5d2c6e00e80210eda087c0c14afd8b5216b41968370817302e403347638cba2d0c27e445d8c1a196c014847908ba0a8c0f0876288bb28a420884190c1a288432d82a3054a11740f08a3500ee239a556cb43167e1baa537c12504460aa24e7cc8504c6066c0ce86db139e31aa2cfc2ab024a2fb21abc6150c2e0d5a27ec65b0cba15fc5a043578bae0d5a09ec02908f204f42cf87ed10ae2234468821f14de13f415182a9155a15fc2d4865b0b5a197c1968afd1b1a030c0d98184955b1fb43c38857111a13f410088c5043e0aa4092811f054600a423c819713761bdc3708579101609d40af8619047a197404e8b408af32c2c54880c30b5e2d040d9835e8403087c1548125023e0a8c01484790b7a196c32e857f168208040cb8153180113f610f88cb111a1e1c014847904f20a041418607155a0a7419c802d10da2c1c46284b309fa15e4016886d111a1e1c2d785a9131615d4195832914d628e44574b0785060a0410f8279053a0ce401386ad0dee2b64370827f04ea08ce0ab853b046605f2556c27f104e0a0c1408279043e232c4468787005211e45df82ab15b204743708a8d10162ab446284b3161600b454880c110da2aac2d684fd145e2c6a556c53b14f52a363e68a57161a27bc4e7c437139d29ee4b285af02e22a440c14a6f8b3e1eaa2dec5bd0a7214ec6c645bd8baa2b3c2d784c3065236322cfc13d0c1a167c3f488530f4e1f2467b8bbf14522edc4aa8419082229bc2de865a94df214c442878319f22fb20c7c6a70c7610440c884a7031e13141d08bac90ff33dc3e446d790fe19722cfc59f0d722c1233fc0310191167e537860d027a194433f802908f2087c2cf8b290dae2db432d865d054604742258aad0c721b4447e857f024a047c10f81971a762cfc392c0c31412300236bc6b90976087c14082830e4a0a7459386d70c1a2cec10f8027005a262c66885af0b5a1c5431c82c10da20e8c1c38d3a8e4b0a0c140860d16761ae45148be7177e104437586d30da9167e30686510cfe2ca4392860d1676087c594802916da196c32e82a3023a047c09285770afe112c55685370c72167c3c0884f083a26ec5258387167e1c5453d83a301860bc416047258c1a2cec35c8ac7043e1c92537c78d14de2a3236bc183030a28240b886df02b71b5c0ad4ab5803a33aa546c13d0c1a2cec35c821f1652194433f8029151a1974154844b023a2ab429b8ac6955b294c2d7840b15692a3610f87a30e4b2bac140821f0a6e294c55c89650b5e104439686e702e2060c00e8075151904f601484790e4a12ec5bc813d0fda1e1c42b888d11a2087c2bd85ad0b520cb42dd85d50c2a185c2718739132e05ac0cb875305560aa42a88283036627622ddc57b043e16a42d6832d155a2c1c628828313162764504814f0b760a74603cc07047916ee5df85bb168104f625d860d027a1fa43c1888510a61f2467b863d189e33e629a8cee99ef09c4677c099100d313e306863d177e28a419b841117da34d4589413d827a1ae43e88c0382be1b0209ec57b0c1a12ec0148479043e23f435c8b29155a0a041418653167616b42d4898b13b214b45048bff0c722a4c09e4bff977e2ffc5144b798f561c943d38a6f8d721e3c573878a8e4b300c392802908f2)) (q (ReplayFast.packedGroup 6 0x2e1407b437f8f3a1da43ca87990f561e5c30682bb0c7a2a5c2a1853117da1e3410e802b055601e417941d192821eaa035c7cb0e3222e4440863106fe0e640e8806b0ca211d44128ad1115a0f5c4ae4475814e1894653897b0bf21a0c4cd83931772317c1eb84748b8702a42e1471980d622041bf83db086202a45f245f98c4a19321bfc89f01fa233c440806b0ca21f2c38c80290bf22be446484ff05b6308c5ce80a306fe08f255fc0a9076527e626e88ce93df02a453f491d85aa27e2477c5eb19ad21ae2bd86e28f5308643f443c7889632f2106c09d14fd01ae035886b0f521fac01688b90252274404e823d029e05740c28211101101ae440806b07721c6446780fd113e0f1c61d406b91de194457c88810c62083445c806b113e1f2c0e880a71239273613f89cc921b0864151420d910223bc38c88cf041a243444f48ef8f5223bc1f088810ca22be44f7839910d61fac01688c30c6234143e581d11012029c6ab4a7b851e1e6a477ca7b104a09fc3288af913de1fac4e588ee94f72204312865115f227bc21888c310d60b7445687190c9a1664467850912ae232459f84ef015217b4505c47f047927be440889f01fa00a438c88ce93cf2554514833707ce310a4ecc40f134527264aa8a2918260cdc39449b991f222e24d1c5490a6a1cb248bcb91117124363e588fd82c62402440c88103961f2a063cae5018d220644088c291e3004c1da48ef901223cc3e543758d561cbc1ba40ed81da090a440c8d5189233e2428c6af0bc11d8e31785ee8dff12ac27043d1990a27bc1e889c88dcf029407b46d387ce0e2c1dd468189820bba329c3790ace2d2a2ddc271127d133e25984fb099e279a2bcc281161115c621b832489fb295c25fcc850649119613889eb0f1d08ce1f389268047008c01084e484031b9c3b0418d8a86130a049c103012611ea07ec18d041a17cc014820119f618c41cc87af0fa610e413f80cf01fa047404e82a9047a086411840fd81fa2b745ab8232831b08342f9818d19f600a4100876d0fae1ebc21c8233013a08f4582821905520bee08e8afa846703f42f98a6f1ab200a423c8cfb0c620d5c3b1418d846633ec10685f301fa00a4100827905060a0431282630fb61db43d78439190a181c3268b050a5229340d2821916222c5419380b3068e090c3f280ab05f6027411e80f7029e04740c68d3f01910bee06280c7191e0494481423399f608342f9802904021944312859d0f5e10e43268b050a52086448b420d8fd6080610f80fd040217cc119820d158a22e2106c233040217cc2fc88c90ca22be407e821f19f618c41cc820d08ca08042f987ca841b16741cc8625041908ce10085f30bf223243288af919f603f42ce839904f209fc412862511021a0c65d8d78840303f410f8cfb0c620e64014847904660bec5b6811d023e04946ac82a3163612fc000840b08721b443d98a75040218643e286d309f912fe0148479046603f45b68d59163612fc26c85710a52181c67d86310c4a19342058439086a109436887bd040233043e2838302c623c22b8c0fd023e087c2d785a90afe26ec5488b62897f03f458d8d5916da049408f802908f2087c67d8631097e102c21c8435084a1b443e387bd0af616ec28585a90b5a197c30b8c75065a05ac5a344bf96da047467d86310732020410f80fd05462c6c6ac8b6d024a047c014847919f618c4312864d0a5216a42bd857f10a21c844dd86e10af10bee11982fb0052087c67d863107321f2c232c439196602021beca2f019200b40138aaa85f711940148cfb01fa167432883990c4a12fc106c881051e0a3403387cb08721b6c326820d0b3208fc1be886b09a60bec46144d382ae2d421bec60706fa0b6c1ec849b134613e465785ed18d6250c1628033078512fe67d862508ca00a425f828f051a019c3e584390db6193410684d3121a028c67044d3834a189432686070b3a0e6405180f701e2010468d8cc10ae112fe67d846500520e6432987ca88cb232425f8abf10490bee486846505f512fe67d8625119215ec014821f0f9610e425f420d8f962024340820c846700a423c80fd043e33ec318839904f20a0c140827f09a6136430382330ee2205447e802d004e2aac355872f15fa195c5e787b30872020408e813302620aac52c86ff02e626e2119c4d30c0e1364140828304f200a407e821f19f62c6c5bf88fd005a009c11989d90966246c1c188ee93b3189423c859d158e1f140d284390c9a284c52685710b5e0c9c4c54233843e2dfc56c86e119f61894140828304f211e407e86310dfe08cc1558bad142629ea47ec33916161b844dd48818c0e22042598163123608f41ca890d15d1220631288c30f9610e4642864d149a31ac6b8833d068220240ab8b5110d60b6c1ec82ff0146282a329cc4b0c4a098c3038c850146273c57f44d384fe134c3b886531041134e13c802919f618942698b1b0ca61f1c21c86a3990a02cc576832489a733ec312827909a61824131818701fa087c3188b1b16fe194c45f8721160e055c29d81b689a709e467d862504c6337462580fd043e045426988810976334c5bf86530d460e14477cd4716620e9c5b38b7715b1194e10f80fd16fe0a04141802908f233ec318857b0ca616a42d685bb065a27645e2814f11de2cc2440c4d304f233ec312826319ba) (q (ReplayFast.packedGroup 6 0x1ac2f9802901fa003c31280170f9219ec36b40458aaa1ef200bc00f0c62056c03585f3005211e407e8b890cf62d4c46088530f060264403809b0fd1003e00780170f9a09c43d84017801e01ac2f9813d02b6005c022888d10ae1e1c462880b0fda026e03585f3005211e41088157030a009c04d8b8b05520d5c08f835f0cb60a1c5a0409b80d608442f98157030a009c0be824b05060a0414e88e3013612a44b281470a8e17841c3892681370a0c14086ad15b201ac2f98c010af21a3406284a50712339a022c0a304e201ac2f980d70052011404d8c6f086e03dc08e806b0be600a41bc806b0be618340ad827110061fd459480fd0fa2033432d82a9047a053c00c83490a5226540c740cd8ede0a6c11e814f003205f40c28349004e14a44b289950af1026e022815b04e2200c30680d500d617cc014850b0c5a026c13c825d0cb615d406c80f708162a4c31d85290a4e12dc11e8805029e08c469387f7051a0dec066806681b301ac2f980d5008a00a404d828d0db5026e316850b04e218340ad806b0be600a4131819f0db6019c07b80690702102c549863b01361f44066c06b0be6183432d8a2100d2200c35387f50ede2ca453d8d2b098200cc143808d155a080c5c5409b80d618342f9840b0c762a4c0ad827110061a9c3fa876f16522b645f6868d110212a4260839f0fa1011606a80d7008a09c4637862d0076019c0cf896a802f01ac2f980290136005c58680f501de10dc0998d0a8137003c138806b0be600a4051801701ea03bc2138437026604443168c6e802f028c008823c801f01ac2f9813d08ca1f3400b87af0aae159c3de826701b21e6c0ae80cd00d614a452984110c1a1dac3db815b0f8a1eec2f9802901fa003c0e6819b00ce0e0453f809d001230cc046839b023a031404d87210cb5026e03585f30c1a1a9c014847901fa0a0c528809b19cd099e2ab85670f7a18bc035852914a6102c0ad87c50be60994133827903862884225875d0bda179c1ca823d0f8202744ea87b90d8201ac2f9860d04f2196c2ba876b06ca1f1c11f8a24802f119400b87ae808f00f4023806701b21ef200bc06b0be611943e6813d0bba01ac0ad87c50be61834353876b0f6e1eec014847901fa057400781d503ae06743cd80f901b21ef41bc8a7f013a005c1a4840b152618ec4f683a514a214c41c387188bbb056c3e2876b0f6e1eec52785dc873f01ac2f9860d0d4e29ec14d8a51030a05f41cf80270bc22b640a3868c94f7220415984c71812130a528cb3105060a0414e80c50eea11ea527c06b0be600a41bc860d0d4e11e407e815d008e075c3cd80f9047a027400b8b310692102c31d89ed074a14c41c38bed0e330d9438c49798c5a319a2eec15d001e075c0ea879b033a1ef43178978801f0574007823c88cb01ac2f9813d005211942ab85670bba2c340a4842701ae293a2eeca5114f5026e59485dd0bb6129c25282b30e32027c04d4a7b8a52340c529472185520d940c7446580d617cc09e872100d617cc01480a3008611942a04a4f81ea03c4024803f1a151dd65ab89ed0d1e18e44b2472181aa1506021815d19f90d9603585f30c1a196c5108c510b020d92232c13101dd0d9603585f30c1a2ca4014847916622d0c3588aad0e9210644f68b6082b711940ad836489a3291c4f58b0d04da1dd21b2c7ed180609c43e8415b88ca056c1388b0d038d056e0b1815b04532a6c3d8415b8a8201ac2f98465027a00a432881a50ac20fb40af89eb013a056c1bd850106ca319452784d1045608a415a85e912622d9405c8a7b19bd056e03585f313d6027456e81a508ca04f41f6872109762b9c3e687bb0f72183401689d118a20a840cb89e51412056a2a0c4650a82291e6a6896984e225a22a0c06b0be6119409e83ed02be08f404e8b310a821dd605187b28a8301ac2f98add005211e413f861904da19744658b4318a22d02232c06b0be600a423280fd0f9210e45768541104609ac5d845418c4a02642fc8b7b01ae3214133828d034111962ae867b174a193c21c8ba888bb1dd439c437f81fa07441bf87a708ba11942ae867b0c9e2ef432444658f561504232445d81fa1e9c1bf845d148e1e341518211179a1e3a22ec7990f2a1da41bf84790f561174523c78b01fa1e9c0e8837f04f209fc3c88ad30f1e291c3c64ad389fa10dc16686529533157c2a98324948f084414082830f161e641bf847913d22ad459641d183a21e72471c5d5178a0af42a384c2910310445e346d78c9232743258555174107460e8837f01fa1e9c6188bcd0f221e3c23acaf30f1907463d587990f2a1da40e8837f08f211d43c8826d08bb183403585f301fa1b5c22e44758f161eac306806b0be604f40e8837f08f22204138878f014611d4146828f0f361b6c0338a99007e102c0778a4711c511d63c5878f048a13f421b847491031eac30687990ed201ac2f986d70f1907463ce80fd03a209fc1bf879118621e9a0e8c37f03a209e413f87910f56102c514878b04e210dc27e878e86ff01ac2f980290f3907463d1837f04fe09e403585f30f3a1e443d5813d03a209c444041d18f3a01ac2f9813d04fe1e4413c81d111031e3c3c584fd058a194a1bfc37f0f451c6659487391692331a1bfc37f0f5609c43ce827f04f201ac2f9813d08eb1e443c7878b09fa028c02486530ace) (ReplayFast.packedGroup 6 0x9e413280d504c606941228631073207843bf89b303b2089603381a116e20c7464041e18c02098c0d281cd88d231320e2c84b0efa249a01bc03719f106ee315862d0c5e22f440681bb0f9d06fe45e880d0f9e067464281bb98d2036e21b8a86806f007c14f8129024a047c00781bb077209e406d8265022a235c01b85290a7e151446788c30c06133c66f403781b62a5c6098643083200da0ddc0db048a1e144d981e504f2215445c88d70286069e29f8a971826018c0d341b58c5619ac5138262834f1cb43548bae831f289c335416f8a462c52025c1ed0b5100de122827904c6061c42a81bb0e5a1aa4386804b006d056e0168a0880a31064028404b809a012c1454143945a258445640db8c56235a028c5490c85007e09e82ab003e003c10c82170422091454b8c1302b618fc32185cd0baa15242a281ad034e050c5198051020e0ab40648a93062e1c9c06686e50ebe1c54160816f0b12036a0adc17b04f2056a0bdc62b0fdd056e20a81a504c6289c3f787e30fd219e449c4143851626cc22e870481370a2c04d8708803f007c09ec1df055501de54b8c35124e10642a186428073184420883f4803f01dc0a18077048a003c01c8b311366007c0624039848a003c145870900721db4358403980d200e203bc07719f1033654b897f029a23aa04dca970c7e190c51986d10c1e0ccc349407784f201dc028804b020e042c04f809d001e0aac5af80c91816033420c806314660af404d40cd952e02740668a330c7e25fc36886430c16183c18b872704c61bcc3468187027a167410f84f713d61f4209ec09b044a13040bb822c819b027420583a1019a05e412e89d70137026c4f588a7118e2e3c459862b12c103363d780390fc604cc0bd409b901a200440387ff0c5619e44b04077848a003c03b8b271365018e20c806280ef003c0348039043a0aaa01cc7af0fde1f443158778801f056c007806b0be604f4152811f054601dc01c809b01b200a423c8787104e215c30c865b0cba078406689bb032e027c34686c7046a2a3c12a415b801e01ac2f9813d054a047c08e82a300ee00e404d80d90732183451489550cb6102c208841903c2143400086eb013e14bc3e9413d807201ac2f9809b01b2003c13f87711022209c5148411083204f41418c13146a167a09ec09b007209fc413806b001e28a420585f301b20e643f8813d02b6051608e814180021f4a09ec03904fe01ac04d8827001e28a420c88110ee20a0414185f301b202744f5881f186a2ffc3e94039801e01ac2f98039054a047c08e82a300ee026c06c813d005211e40a087870f9a215c3f68bb7042203344dd880b013a027c34689eb031e23141478153095229dc2a04141801e01ac2f98039054a047c1518077013603643068a2912aa196c20584110832078428686eb168e027417d823c807301ac2f9809b00720366594860d111900e601c80d9024a0a04141800f028228a46098c490822106420e8d470dd5050601c80d9053e04941408283048a01ac2f9809b001e00a423c80fd0f0e215c3f689bb032e1c7439280590ebe1ba439586a50be60d5c5a0865902820c345b385870bb60e241c2847b138224743454141806e0504286854b02ae06d40be814512b105060df81bb02a214540cc40d985020a0c04d800f05562c9c4f482170fda1f6c3eb8a290c6e255201cc279013601ac2f9802901b204740c7860d165201ac2f980290136091413c80d9023a063c0078a290832104420589550c1a0a7c07e8039013a027c061839d02f622a414f82811376065c395814082f71ebc3e88c8514ae03dc0248b10828301ac2f981c50a9a0c4c287868d0bc2051c0a0817a807301ac2f980290136091413c80d9023a063c0078a29083210444aa860d039a0a04141847915ba1bac3588c350a1e14343a4865916c20e1449885e104ce1f4401c89eb0fc9099e1408add13761c5413389c10581099e14180c1015e1aba0c7ca8d1015036603585f3001e09e40e6809b027a0aac10180d90c1a2ca40c741cd977e2c120c7c00f00d617cc014809b027a09e41558203031e03644aa8a29073a0e8420c84110c1a027c5938281050611e407e88e70d621aac3a48753039a03240bc817704ba1534287850d0cb2138c1be845e84bb0acc26341cd813a091405f81c5039a071c40141cd93d62b1a0e2c28300d617cc1598850831f01ac00785f30556080c13c809b027a03640ad860d1651056e035800f145210642f989550556032c0398b57164e0a04141802908f203f41ab88e715b227440bc81770e2a1cec3758c350a1e144459982c10cc2053206cc7cd1016295c0ae83d0819b35645ab85f306ae2d0432e409b801e01ac2f9802901fa0e64066809b0c6203643d787d3087209fc4d080ce81b318c406c827f15e60a9464a87b081b318c43d987f1087207144f4409b8c62026c13f82a5023a033c21c84350f92314c4c040cd801e01ac2f9802901fa03346188625100e1fa43e4821108720a8c2fc82790a52293464282631332061c36c40cd8c4a01ac2f9802901fa2604672409b904619ec4c08c410c42188c636400f80d617cc01480fd001e026c3e487b304da1f3433d8ba8813703f403585f30052003c04d80cd104609ac67740cd887219ec325864f191a188c2b18a9504d631b204dc00f002f028c53f8a46801f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334c54b863f0c7a102c20c8529039e088c4eb8219136214b420e86d503cb057c11e809d0fb61baa0e7ca9704060e6444288530f9228d440387e9043a000403b88c1039b27ac0af80e8837717dc455814193ae1f82002c0750c2609b4301896108d219cc31f863d081610645938005110a275c3ed40058a520ee400781410446050c4eb85a50d560abc00282ad0d3611ec176867e82832a5c10184790732214c3e48a35100e1fa410e800100ee1b6c5c781f902be073a03ac61304da180c1cc8679033a2584336866b187e112c2c8858f163a334c31f863d08161064294814100ea0aac08e80010f5e2a5c3f08b5f006e02f4157893102de0ad43e88653162105061a78bcf10e901d61c08a9700d20e6403a813300fe1edc3e087c70f7a01dc2e983490f8a0b0c3dc407580d2167400088e70fae28d2026c6030082007c3188279001e1dc440a804d103a04a420a809b09123034225810b0cda19cc34285750b221344410881f0bea1294271816503d2090c4d980ab00ea032204dc1291722077c04d810b1815026e20a800f0135013630182790082007c31881bb028201340ec81ed03d2077c0e68a470f66079441185a9044b14dc39e41e58cf206743358c3f007e08ac2c788fb0ace31b20e6c4790c0607344118811102a2a5c5f380630b5a1ce4398837115121f4a0e6c3990cf219ac2c7890b028b051415541bb8c06010400f863104f203fc083810b16be206c4b084690cf219cc411857503760a6c52380c5013a27ac60241bb834e208a0a0c01f102a1dc43018279001e01044d9828b00d2049438387150d7e06744118223034e06ec40d81bf028219cc2ba85ad0b520d9c1b686390a6e0b0451c41418732124c2468140837f180c336844b08d62d7c03380ab18ed06ee1dc84690ce615d42d685a900ea18e40648a93016d069e4eb87d2833b19e4336866b08d6220a0bdc129082a12245c88a970c7e28cc03d860f17f905be6098a351776249a0a1ca9717ce018c4938be917750106020800f11ad010600f882504fa09ec13c87cb104a184c136804101f718cc45c40418c062094309826d001e010404287eb0c7a037e2ce88890f0a21543188ca90a7a14b44f5809d16621cec493408588f228b4467866d0cd630fc23580848083180c309826d001e0e6440480df01c611e451688cf0cda19ac61f85910b26163c23588c90db631ac0338379086e010425083df0fd63454461855f05860d2206fc80908f20ee40718142810b164c2c786db00ce31ac01dc43700822a0200fc01f1112007c13c803b051221e201dc00f11220d3c1a8803710ea18043158311061e0c1c02b8055009e0d4c1a6846912c219cc33c888500761b543dd8c8504ca098c06a81f90a46019c36d81e48077086429f85aa806f17dc5e7401f801e007c13880370c5600ea01bc01f04e2003c01b803b901a02643e7403784f2007c1318265006e11e4138829d0c6200ec3d8819d0336180c605844b14ce19b434285b10b72011e0ae804703ad00ee01b8279010a180c131819d04ca035464284790c620c9406d8685007619b206dc5670a81021613c803704c6289c533803b8896303201bc01f04e209e400780370c5606ec45e880d0f9e1b6c0cd826101be29fa01bc01f04e209e40078263006e22f440687cf033a066c6428c690db6036a01bc279003e098c1328271053a0a6c1cc80370f621f0c0ce819b0076045468d8a1f19ba0954128403b8c0611a44b08a670cf215d42cb87c90f5e0ce42d4802d0a5214dc3dc80fb0f8900de131826504e2321406a8037100206740cd80670c062dc4192803f02ba1f8c19c8025005a006c1628862806f098c1388037033a066c3bc803f0db632140d3403784c6099401b83b9022a287c0fa86db007500de0e68262803f09e4007801f023a04a40bd81bb04c606fc13c800f003e0474094817b0376098c1328037053e049408f8245073208944d981d903da07a404283b9022a346c0b78603143e33743d7825514ce112c5af8267817a0304063425589d6223a128c60314ce2634494416f8376098c642803b033a1de401f80a313d603dc2058643146615c445982510fc500ee13280d504c620043018a1f00ce05bc01d4085823a04a400781bb044a04941228399010a2b243db87c112c219e43e48a9717ce018c39c87af0e622fbc0168afc810b06ec1318631190a07343bc803f04aa2dc407b815d148a32e404288fe84ab06ec6428263033a07943bc41cd90021ffc30081cc844b098c3b7876b0efe06743bc8c8503cb00fc0d3c0a30e3d05ee00f829f024a047c122800f034e17a4305862b0c5a18bc3c48c69136607a40bd863d0a7e151446988c708922a2443741a7806e007c14f8125023e091413c800f034e0ee42fb8cd3136607640f2805118262a5c092800f044a216412a87ce844b098c0288c13152e06940948125044a2b243db872d0d5206845d789890b0508961328263034a0474318839901aa089413280d504c6069408e860304cd069e00f829f024a09e40078263030e069c42c87cf152e304c02882558e5a1aa45d785450396231a0d3c27904c6061c00f829f0252049408f811d001e095456487b70f82258433c81a70f91095613c826304ca069412280d504aa1df4452860313660764133ca2700ce00ee533866b014600ec24680f684ab) (ReplayFast.packedGroup 6 0x3c0fb82fb0252051217dc279001e07dc4b18245003e0e6417d8137019e003c0fb8399061a0c4e33a87c8861b258c3008c9d14b6111217dc60105860b163f482ab042233ba161c675184a297c3358a5b028505164b186011702051445b41a782ae05f20a8c15102d224da0adc0e9048a007c1cc88af02b618a43138149034e1fb416189d6834f007c12286290c4e05241cc81a70587047409480cf0f9a071621b88ba834f007c3f6827907320aac108880b034e02640e241a791a218a4313814904aa1f320adc0e9048a09ec13e815b025211e400f83990556069c0e2c137088e033a0d3c01f0fda084404c880a82b7007c457860110ae22343c38279073222ec4b0846911ca19cc2ba81c5023a049414f81970d561cbc3f680cf08162a4c57e815b0d1504f600f88d481d303a400f80df04f204f4413881b12c6207409481a6851f04e41ad413d81d204f400f80df04f2003c1478c4b0586047c0928129053e2b2443c877f0fc625ec4d981ed03d205f42d4814f0a5208f44da85f88587275c4e28b048583275c3f1428f803e22ec0e7c129038904f600f80df04f204f4300896108d219dc0bd8672838b275c3f6417b84c61fb44eb811d151a289a09ec8af0cee3274324864b04c6147c5ea40e984f2007c07480df027a2344411816f916e04a43e4817b097e1fa452b816e82f71fa46b8816f93d2201a09ec603003e09e40e2813d01be209c33a866d0cd611b42c78c9d18d904f600f80df04f204f404e860302de04a40bd823d0fda05744f4880a827b180c00f80df04f205bc0bd800f003e1fb4446878702522cc4364813d136505ee33a866b0c9632740bd41c581be22bc40d867514be32743248a431aa905ee2c7834a82df180445d8675028b19b43358c9d08da050e2c7832481d3037c4728961115e22ac64e864917ae297a06fc61f0c56209a03ac6270c52233c45687cb04aa31aa026c10702162d7a020c8750389007e007801f008220a413d827d01d2235a020c0410c16007c06f804d028618c4026859d00ea1a1402086270c16007c13c800f0ee22054279881d025210544f188130c76302c38585290a6e112c085881f0cde26cc57781d90b2d01d602680df0082182c00f8075028709b413d827d073218fc205809b000204744eb409b96361f6c3eb814280eb010413c800f01be189c31485e30bd6007c31883990ee2205427987b3121601d414d829d148e01243e983390002009c01686db102607644d98107021603145af809d103603d423483d9138624ba03ac01f01be0e6403a81df028901d600f8811102a1dc4026814301fe069a026c01f009a01d441188b70f06214c442826d04f609f40bd4075809a037c00f809b04f609f403a409b809a01042f185e9003e09e40078771102a2044279881d01360c9c094841505361f4c19c8a9318161224013802d02160dcc4d988130e6607a4224868d02fa054c40f404d81be0104305801f009a208c13d827d039a1f2443f87e9064e1e0c1cc84370002047431e8529039e0aaa026c04104f2037c3138629003e0a3c13d827d064a0a3c136804d0cf2182c2f48399064e0de40f887af177e2a5c31f863d168e1edc3b587bb02de102c2948c350f621f14160844907be1262160c67908d6198c14641f186f20a3c13686790c4e182c2f185e9073210dc0f2844b08d6198c0f8824301562d7c3f08001023a18f429485c904060aaa0f8c43706f2271c07d8173089202e400086db03e224142e440b98fa224fc3f2404d8cf2189c31484690cde164c2c8804d017201a41c083250cf211a43378591009a02ac2ba83b90c160c9c12a876b0f761ebc3e385f50c7a2a5c31f8b470816143c24f86b5023a31e2147c6790c4e178c318839909e60a3c40d87b312160794225846b16be02ac12189c702e61f4c52387f1000204744f4428f89e609543d9428d8f36172212ac67908d207961bc843704a905ce2b3879b192d03ee21b837907be128436d81f102e6324c2e4855f0a09034e60080d3032624aa06fc0df003e209413680410c1603ea0e6c6270c520c9206fc279003e0104412827b04fa07340f2826d0c16037c3f541e588f2003c31386290bc631ac4678a2d06f21f2c21b825508d6079405d824284c3080c10885c90ace20220f2c82504da182c54b81e50c790956337849f0b261b6a0f2c5290c52189c635837911121e1442a846b0cc617243cd81f11012019c4d180690d31073600f882504da09ec13e80410fd609e40e6860b01bf18f429f80df101107362348479001e189c3148c6b119e28b433785910b26013405c87cb03771b6c21b88f6809b11a42f185eb12be0f4a020c01f001e0104026882904f609f4074c00f1052184c136885911221e2454b863f083205bc40688290c2609b431f840b073203a4155811d00021fba074c8290f9e184c136863d0a5218fc205885911221e241cc82030fde08740008077039a231a026c041003e09e4026827b04fa001403ac61304da0e6454b863f0c7a102c20a84190a5221e4426877f02de01d4155811d00021f8a03ac8010f861dfc42688790732080c3f1821d000201dc4598b8d01d227aa002c005024a047403a861304da0e640dd89b1152e18fc31e8be700c61074205853f0daa00040f241bb873218fc20580010fd1001613682ab00ea184c13680050376)) (q (ReplayFast.packedGroup 6 0x321430182c30f0622140f980691366041c0858ba3018a027411e81a3090a053c205840d0742193412e8a4d133107ce4bd8c8504c604e4033819f064a028c4fb417b936607a40adc0a3047a053c0be413d83ee03ce54d860302de2e043f18263029e05f40b280990396090c4008a27116619cc29d8acf078a128c48d40df86de264424a84888097012c4d9403783ee19dc4b18b5d0f81005e039829d0536007c13c8787111a215c00b83b9070a00dc2f485e30c1618ac314862701be291c0a4826b048e09ec13e83270f9a235402485f70fda178409e88bb01e6056c46886850cde0ce42ba80270b521ab428782fa82b70a7400f87ed11aa0e1412385f70bc209f413d8857111a0a6c13c8339005a009c4368449118a1b0c252868f06f903ce2258471090a0464089840b01e504f600f86290c4e052406f832704fa09ec2f1888d0f0e09e4007847901f60ce4013898b0d561a642d685af0ea61d84289858b094a154201bc01700e6007c46a85f7070a00dc45d87cd07720a7413c83990c0600d4413824d048e17843f684a30bde04f433686730d0a164426888cb094a231209ec3ff044500de00f87cd08f2007c46a85f7009a0e141dc888d0f0e0a7414d8279001e0e643018145006a209c126824704f617843f68339005a009c35586990e5e1d8457e85750a2619cc2c5844b09b600da01ac60304c6099404c81151a36090c01a888e81d311c4626401780e6005c00f862b148e02643e64017803e1f3400f88af00e603a4300829d0536007c13c87ed002e1674342847908d219cc2ba83390b5a16a4196815b104e09ec13e898a802f239445d801704c6026451387ed0c0219cc225848706ba2c3411e800b0032053c4f2886d02fa0f0c50a40e9827a01cc13c801f115e180433585750cda11bc22589611176215c3c3829d05360e640748485090e16a4205840d0a52056c4138a47019e09ec13e81f3027201fc542805d1af9056e1318099144d03a613c801f115e180433585750cda11bc236844b12c222ec42b888d11a216442c9858f1196019c0a485f500d20c9c2428487081a1fb419c802d06e61ccc398871d0e720b5437f40d3950603da039c0e900e6034a0a5c60303f6090a039c27902b601cc0a0814b1592275c3d7414b801e180c0fb8677017d0506301800f03ee09e4189866d0cd6112c3e489470b26050205fc66b0c96296c64e80bf0c9101ce13c800f0c06056c2fb81f7070a0ee40e482c3009a334c039817b04b22d7c517844b06a20abc339824f029604a40ac8b911a92276c4eb81df17e6027404f89b30c3608f44b686c30fa2057c3f2414b86a2052c40e42598bee05ec1dc8cd3009a003c0fb827904b204a40ac8b91167235244eb87d103be1f5c35682c1013a08f44f5814f0fca2c0c17dcbf319b10b0606589ed1206102c4ea8b2b0fc909663f182c1194a099a0b7c66b0c963274324842d017f146419240738772056c2fb800f039209e40fb86030586334c0268853110a22dc09482ab03be02fc5af89db0192112c03986730d5a15d43f48c0102ee0cbc1be40bf801e07240fb8603058617dc45b81290556221442983b919a60e14055824302ca05bc3f4882304222fd434788070d32028c11e89eb029e23040c086c3017e0ada127c263190a148c0fc81a11ae20c920e7c64b0c9210b45cb81cf1046155446e41cf8c9610b4625826301aa11c4513866e82b7056c1f181cf0cee245a111c44b08e21214089897b081602020e7c15b04f20f8c5c888b90c06003c0fb866b187e3274324851918d505ce1318c4b190a0354051847114fe31320adc00f03ee09e40ad80ab119e003c30181f7070a0ee433a89470cda2c7422583bc82b7180c12188cf0cea251c0fd40d381d20e1400f8279027a17dc30180d3009a056c5af81cf02f6112c00f860310ae22343c382791176052c06f81730ce5052e00f800f04f6052a0bdc12504460aaa0a5c6ad0d322d04600874d046a118430e83f30bc2052c12c417382f6209a0adc0ab04861fb40b2821f1962275a069c01f0f9a093c313801f0c52052419380df04fa09ec305860310ae22343c3827901f622ec09482ab02b62d7c06280c9089a027c03989270d5a1b1c06940fb8c4e18a40a4862b0bd2234430183b9073223940f2844b0cc611ac07d80ab16bd03ee12187ed02ca271c07d81730892202c4628211034d093e00f88d10c0617dc1dc82790732051445d83dd02520134155815b16be28bc064844b05a2009433686730b6616dc2c8830311960b4c436415b83be17dc00f8857111a1e1c1c28279001e02ac12187ed02ca2fd410889b310161a3c11a8b0d047a27ac0a788c50d86093c116414591a2180c0ce88e500ba19b4335844b0b2205065af80ab142103a613c815b01d21f040a288ab001e072445281290281072633b8b5c828b003c30181f705861f02074c15b028a03a20c5c9e305f5051613c800f03ee258c13e827b048a007c1cc814503920474094829f159221343bf8879032e1f8c067840b1526062c4008ae711661a2c186c15314122c6406183870749062e54986c70d16062c504851701860e920e4c279001e07dc4b1801f13ae0b043d789d70fb6072420589e30556088c17dca9308f6330a0e4c9d7001e07dc1cc80cf0c9a27143e88d710ab60c942368395081208c40e4414584f2) (ReplayFast.packedGroup 6 0x1294466837d0c0e277209bc1f70f9e35c42fb838511221e2409b864d01be027404f840b085a122424289eb147231a4194844d118e0aec2858b6e81cb1f3c3f78279190a039429481cf149a181c63488cd016615b44638a051019039613c87cf190a1fbc32680df0882039463441cf990a09941318a4d022a31a4121856d1629068628d8c54826f193420589ec820f005c00788d7003e23640fb827907321f3c08381a10c8a073c3f780cf023a04da0e7c52904c62934642818718d202cc2b685630fde231c40688d3043e1b620d0c04b002e003c3e7804d003e23640fb885911221e2406f864d0252102c220842d055628e4242848918d2077c226807b065230aa083c00f003e005c46c81f716ba192c64e8649117a10b463485550ab6234c0ac880c8097003c00b87cf0096003c00b81070fde0684414826b02f5068600b800f11620a6c039801f11b214a40fb8279190a293463480b30ada158c19e8341118e2034469868302ae134c502886f119a0f6416d89250309012e00b800f003e236403981070c8a14a4448878907321fbc09b811d023e0494094829f019e2e0c122804a820f003c00b801f11b207dc08380df0c9a003c00b82791162007c46c81f700e611e43f786090d06102c14e829b10b222443c487cf184a10b463480e5105209ec13e8a9303160ce404e802d004e08f44378695029e308c346817d02d223320c5c0c5153a11ea072c40b11221e2413c82451896098c4bd80e5033e08f4033814f00d205f424281e917ed041e00b800f0f9e005c0838129001e1fbc4f4817b81322032083c017001e007c46c81f701bf21cc3264073801e005c00f88d903ee0e6413c80df00e620a4083814184d615ba083c00f002e037c45e801f11b204a408387ef026f275c46985651405041e0078017003e23640fb864881bf005c007801f11b2034e5ae87ce80e7312c6bc80d7193a19245268c68806f25342b4894e804b158c3de4017802e00941c2800f03ee01cc14e801f04f20e640698107028211e409b87cb0bee01345938b391a921edc01b8245049a091c13d85e1019e102c06f89ed090a1ab45f984af180100de13c829d0282041c3e587b716722c9c026859d0772003c0fb829b07321ecc6258263022a346c3018a1f111e337c0fa8525096606843e2818b006d05060a082450f8605be33b8ba88283003c0fb87c30cee192c3248c9d084a1ecc52687bc820f05043e540d38c0601cc00b8025001e09e40fb810701a605bc2fb8385053605ec12682470bc2128c2f781cf085a0ffc3268ab70ce5073e1dc8399072d05ee1cc827903ee0ee40e481730bee0a7459c8cd3009a0a6c06f89b303da16a4294864d081610b446e84850896315c33940d382de17dc1c2829d02f6093413582470bc2128c301800f077207dc13c839901a617bc4038d1b072e10b402f417b801e07241dc81f704f2073c33a817b104505be1dc85f719a6013400781c9070a07dc14e829b04f2213443c816f03e62074126824704f6178430187e30672009c01686ad0d561a64397876115fa144c2c584a5095a300459941f3801e07241dc81f702f505be13c8b810c0605ba083c07303e62094135810683f70dbc24441f3801e09e400b81f7039200941dc817b8c0605ca09dc67502761924216899a81a719d452f83c70cd900de14e89b305160dbc4c8870d091214ac55d402581a61f0413c8073002e034c007801f006e07dc30180bf0cea04dc14e8399004a091413d827d14ea033c3dd87c30f92102c244836f152611ec10680c4804b034c3d9801701a605ec039829d167209e400b815b001e07dc30180bf0cea0a6c00f876b0f6e037c01287b104ea295c4bb86fd0e06062c4d9810b17461b24242868d013a102c1d08abb095e08f46978b7883171ebc13c8c4b03da07a42d4817d0a52053c326823d136a2bd4023402584f207dc3d78603067200b43dc80250ed6352459c8263034a062c4d9810b17461b242438485013a0d74205840d074208f4326814f149a09745138b150f8a19cc12184cd0785062e0f681e90b5206cc0be417b801e09e401b87c282b7003c0fb8603062602fa069c00f04f201cc00b8037053a0a6c069824904d6091c13d827d04f2056c04c87fe82b7003c0fb815b02f6037c0c580990c060ce40168b7f164e1ab43fa87f7014608f40a7817d02ca090c05580c5180205a440281cb05b6200c2de8b1912ca0f942948325088219320c5cb7f164e1a640fb87d70fa2062c6b8840b157619342858529064a16a42ba8c1882f72dfc59381f70c061f8c40083391ae2009c01686ab0d321cbc3b08afd0aea3064192850b0ab6162c326840b15ce2a4c459876702a605a4116415b83ee180c1618cee827b118c5b38b0e820f026440440d3801e09e40398017006e07dc14e829b0c060b0c069881b103a20543b888230fa6037c0bd8d490ee2205413c810b17461b24242809d081610341d0823d0c9a053c294825d0b52207c2ba8c191679034e301800f04f2005c01b81f7190a25ec069824f18e1034e13c8073190a003c00b81f704c6180c01b829d053604f406981ed03d2041c2d485290c9a102c220848516d60c92083c6030586056c3f440d384f2003c0fb897b04c6041c5938b3901be26cc364810b013a121411e840b0c9a29340e1801101a60682083c27903ee))) (q (q (ReplayFast.packedGroup 6 0x102c21b84270292142c03a89ed147202740618b8b13d6060c46284c1057a0aec4f84075802e2db4092811f043e11e43c38857111a0694457846900ea02740618b8b13d628240c188c518021c6c39886ad03d605ac2d48afd05b21a0203aca930f0e22341d289fd0706177c2e885db070e01d44e0886d07b20f2416882db119613940b58169154101d60608a091325018e46888e500ea016c099822b070202040e78062817b001401a8a47002e09b43b88811102a1f4c05e8b45103a04a420a8ac516da2a4c105819d013a27ac40f81a9019206540d086ab070a28e439781728353082c20a8a93002e04a45b68c0d02f200b451b81a907461ccc398872f057a1a34355896508a214c439c41a1832a11ea0cec00504da005c562820b082a2a4c6068129168a20544ed81a1168611ea05ec00504da00d40258a470c061f4c1cc81bb023a0a84000840b1216142c0df8225104619e40ce812f1036112c4f680bd16bd06fe549881510221dc461b863b013a030c2eb861113d628241d188ed103d06ee0258005006a09b440a88110ee2180c523801707320aa410187d316da2d1410588230cf2067440d83850bee068404e809f13d6207c0dd89650952359c2948639028e237c1bd897d0b92298c41041bb8bee1a2c347871b0d5a03245af8a2f08b605e40bb802d08960b5c69986691402298a0d0c00504da005c154820b168a2054062877509a2207a0cec6790c0611a460e8961025e164c14c890b14b204cc00041898d0a19aa0b9c2bb035100d601a80990c0600144b382910e7e289c339844b0252005c1548c0b17861fb203fc0f500fe03c201ac0990c060e64148873f144e19cc2348034828b0a4c13181f90ce504ee5cb8a950aaa201a025c04b0f95041e301829102e5012e025800f039222e409487eb03ee04ec467801716d903ee237867281a719d449a404b91aa1b34002c005001e03ec46c80170fde1374002800f009622f45c180d281f7001400780170fde1f3c69a817a81cb0b5c517409b8c06090c33984ed09d20c02042c4b90bdd01d63018671033901361ae808c807706240f74005802e00ec0028ac90549001601d8005002e013403a84dd11f21f8a03ac8f917010136002800f03ee005c325864900ea137402640758c9610b43248c9d064a155403a8129058901d61928555116d01ce5bd89990aaa2302003c129001e07dc4f18d5f0816284c003404d8fc6056442e403b801e001433b8b5d002e00ec3e484dd0f5d00ee00780050cee2d740fb8c7f007619dc325403b886a2e8200fc02d14e1001600b80050f9a235401d87ed003e22bc00b87ed0732137446888e5054a0a8c08e82030422202c0268299052219c40e780010702018e2138a3d0291013607d8144803f005c1cc801f007723e445d401f88d2180c26e88d111ca018c14b82910ce21b6c00081bb084e041c0a44005802e01d40258005077217dc66982a50546047c01d884d10f21f0c00f8099100100ee00b82a5024a047c08e82a30772180c01d84dd1a6a082c026862b0522099408a8cdf00e619e46764073852218ac301866b010a16443e4404d8bee2a5c1dc8cd3073200042058a390c7e190c36883330c1e184c40a89268077005c152811f05461ebc0268679007501363f4820f013500ee30180170546080c152811d07720e6401d82990522079433881cf08ce19943338381064a06842e4403b8c06005c152811d077230fc042803b0c4e07c4588403b8c06021461f81bf0cd6016c01d858f1621001602580050fc61dfc43c884d002e0a941518bbf1a6a047c105880100ee08e4459404b802e23e2002c017000a1edc3b587bb054a0a8c08f81250406007c02587b10f921ebc10580770f8a15840af868913d5001600b8399009a19e4072807309ba07340fa8004839b005c1cc862b0399001600b807309ba07844118b55169e00120f0c01700e613740f08cee80e71fa400b890d1609013600b8399009a039403981f309ba07d614882970db60004205893d104507ce3f4890d04622a6a0e7c31b007501ce00b839912c218ac03981cd839a268400041cd886e0732039c9610c561f4c3b687d70fb601cc3f440e5915613743f0404d8c060e640728297039e19c436d81bb11ee109c02686270649079614b86030ce21b6c47b840b084e0134305863e839f0a4414b846910361b6c30987e1026f2f8400040e58c0630fc072866f03ca050a072c603187e11a4235808501ca19ac0ce858f026600ec19240e58c4e07c419240858c0602640da40758f961fac00b800f0732073c03a83b901ca07cc33c87eb0c06021414b8671026e0e042338667054634d4101826111c220220f9c01713f1021661f859d010a189c63581e506f2198c13082a281cb180c315873f0522039413281151a36090c66f888f096e2c520e7c017137101d63f58017001e11e403a84dd145901d645684690f961fac3018075052e19c44fc81378db623dc0dd842718d6041e313804c80eb22b44b0807509ba1faa072c0a3139d01ce00b82a316aa012a031c60112c230fc12a87fa809b19a42c78325086e2e6a025c063152e2fa200fc051152e28d200bc017001e1f3c46b80730096041c2fb804d053a0a6c1c283b9003e23640fb827907321fbc072882904f6093413582470bc2203409b86450ad6000466688c70db6) (ReplayFast.packedGroup 6 0x29c50683b7087e03ac14786850106022418282ff09fe0b8202ec09b00b9037e33980df0cd9026e0538a0d0c060434089809b006217ac339866d01be240400880f481bf10fc21e81430d09026e1c9842b01bd01760ad80a7141a04e402e847107260fdc1da405d80ba180c12181750112020c04d85eb0291056e08780ba827f21043f9880f027e20e20a9c83f1186209440488d50c2616ea0a4c0a7141a0ecc1eb803082830a5c1488279023a029c00c815d0db62864034c06910821fcc407883904de04fe2a288e8818f180c11f8aa302e902161c985eb0c060a64089813f0ce60d542ca4069948e0a92018c0a7120200c41f08d24806300c409f813900ba05d4044808300d2180c063808505c224040a7811d0ca20e6417185bf081610ac21e811f0602057419280bb0a06189c0978a1f048616742f78279094605044628803103e1e8c5c7883904de23e20a0c4c7098a0ccc15f86fb0e620dcc24487e31176252c400413f8c06018414c810f1421047e00c8900820f354441c40858c3e10fc042864c8063180c0828901014e00c423f41058c4e2f02079c3b1076a0b241f040df8c521022063c47108020c8c47a40c18726037205fc5f713e902f607f8846815b0e441ea892081270d4c643858880eb01d41a783510781020615782b1077d01d635886990e9201d431f863d13460e2c1f383bc80eb175c30884610779018e301862b031e1d42025c42b18e5011e1c98324806b02ac22583c0806310f42158324802f187c14886a2801f0cac39440078c3e221a002c007002e003c01a88bd02520aa40078007006a22f40948005006220a413688d903ee0504135880d199a102c3e787ef090a2a4c6b8842d18d2142c341859d10b222443c48203043a082c023809d13d608f4463814f018228dc06483a301260af45f94047801e001c0028031105209b446c87cf0fde082c10e8035117a07dc135880d199a102c09484891ae210b46348a6901e500d60078007000a00c4414826d11b207dc0a087cf002e0e6423c8439170633dc3f74031800e003c3e78007001e05ec00780070fde005c1088031158a22f2018c00f000e00c446c87ef0422256c448801708f22d7406f8b830a522db408f85af0b52028c11e814f030a0a1c5484031801e001c002827102f5001e00280bd000e29d4007803503ee034c0b78ac9002e04143e44007817a003c01a81f70c62001400b83990392001c08e812502520a843f18047103a213443c808104d6102c220842d10020c94573850b116600c4025809d03cd012e1d283ab07520e1c6568b7480632a4c00282a102521dfc43c884d024a047c0cb830d0ecd001e0078035039202f40fb801700962db403187e30fa61f446b887d70eda0aa45378d49041e00c406580f3000e0c942ef8237046a313c1d387e5057635b2018c09d046208f2003cd490eda1f5c3ed800f03ee35c400b80c501962c040798325189e1f94003803112061a743508103015a1a2c58c82b7027e096a025c00f006a00140e480bd03ee18c40258017008e031c4118853110a1e0c3f480bf04d601d404e809f047a27ac1548b45029e2304105813d146e1b3c060848509120e8c0648109065227ca079cb39001e07dc285855b155a0c62063c67514be19242168555027609ac46e40bf904609ac40340bd801e00d40fb80050522180c05f8677017a04a41508ac901e6041a05ec035001e07dc00b80bd018e04165b687ae818f005c01a800f03ee0a440ad80bd817a2db40318b04817b0a446428603017e19d43f482a90422201c09d8d7114ae0d2c2fc406384320aa2023cb810c9634043244035800a005c1cc80350c5618a43138a47008e05243e687ed00c6047409481c50101018e3f686290c4e05245b688d10ace290410182a8808f001401a862b148e02640314035800a00d402387cd00c709b43d94047806a1f34002801704e21ec4301829112ee295c13287af00c62b243e182a916da303410187c90896299c33685b1008d018e00b800504e21ec414882650f5e2d144bb87bb0ed61edc23c80630f922db410f811f017a027406189eb030628243e28c010a6e1ab40f585a8817b0014301829104e21ec43d780170f922db410f8267168a1eec3b587b7018e27043dc80bd02a61f1429b8c37020a16bc20c841115a9054e1488a5702be09442ba85970b5214a437c40bd823e087c002819715221bec2d786390a6e14f458b40638522180c33c89610cd6164466a4035806a02f4413878710ae22340028a47034a012c00b8063117604a43f68b6d05522d14101820b00ea027404f89eb118a03040648093070a17dc607868f0d861aac0a989650c361d4c699854e8183027c0bc8177005a28dc060813d090a12241d1845106520acc1b984c50e661b743468193046a053209ec413081a0e8412e40c18d561ab43a9868b046a25942548bb30459024e1cc81a108f6102c209840d074203e406782b30986097409c8529029e23fa03ac129002e0aa41058b4513a2031403a83850bee24c4058868f16ce1aac34c8711056e12c203ac129018a274400b82a904162d145b6800f012601d45d181951686104c24383730e661cc4346870119b101d658089d103161ac435583890e921cbc09e4063806a02f441380050c06291c00b839908f21fb40318b6d043e047408f81250102)) (q (ReplayFast.packedGroup 6 0x49c24441a1800a0dfa0cec2010b15038e30980e2832b105449e4193882a14dc61b408397c6020c2d4404b8022012a0c7c00f13d1062e33a8948831314044ba417b8c22103c31d41678a7e29f20afc00b0119038e13780e2829b195c2bb8485090e103c6754121907604840b3883b029a0486090889a829b02a43d2883b119a053445a815f119610c43e38a7f047a20140a781630fce084457988bf13ca208443385f9141a14a46a9415f9076057c3e3414d9076232423c814d0be600a444d818911961f1c053815f92021f9c0af8a7f02f506263f3883b029a194423c88c90be61e94014889b0f8e029c21f8a7f100a08445798ac5104209e46c18625190a17e452683090d0505360a688cc82f709c4402414d829a226c0b3c0310f8d057e0ae880501be058c45f414d9076048600287a4819b14a426540c380861b9a007c53f17ce18f432185af0c22120400740538c7e276431e401d80a6210400e8833082a1dcc417882b0f2629842eb860f0c2230dc54983a3013a071c0f1883880a7210402987f30a8a072c41c40539082007441984150ee620bc415805315ce20e43c982410c6a2a4c0af40539082014c29b874e80a721043a785310a8605ec32881a5003a20cc4208773105e20ac3c9874f082a2a4c53d84bd098205d402980cd044e0614090837315ae1cbc58086ab01862922090c48902420622066c6f10de61aac39a812114c9014e20a81751526014c0b381db03ba06040c483730e661cc434686f7029a08d413980cc8313120c24480c3160227b4608416782ea2a4c0be818502ce23ac3468b010e66030c532417b9082007441984150ee620bc41588430be618343c98a9315ce20e4353813f0a6e057c53d84c102ea05ec143865b03be07020bdc415130e2a7c0908c0a82eb049c013848900f606120afc6a7057629ea00ec0a7003a29fc3f9408789962fac529401d9082007405381c7034a20e402e854502be2fac265401d834a1e4c4208773105e20ac1c88835003a20b40168c0f11fa20e4043805d0a8a092c109820502be1ab469885f0803b029c17181c710820e4441a85f707060694417882b1072017468a85450496132c0af8331081e1ce400e871b10860b5c678417385a61b4a0b7c4e10c062b8a0afcbdf0989054e401893b100905263ea883b140a20e20a1c171057e1c5c372413d8afa05ac273400d809203d412f80d50019027e3678aa7013e04f20a0c7b50aaa2b8209fc60f0d7904e638a8732823f09fc1368112822f18b42f741138c1a01ac2f98a210cb60a8c4aa85a113cd04163028b7c81ff09c43c780fb91e61e2a079c37f0f3903b607f8ab481d702941da40e992021e2a06ec643082e1c9a02fc5410086017c08680f6818f2d3443d40ad8bfe205a042c215034d020e32c865f03be2f1203ac60301d901a6312862301b9017641c87f302ae1f52018c031014e01a400e805d0bd618a431383b5059631aa02ec1cb120201a400e8031014e047c1da88f307222bec03a8a1702a60a4402e4075814e00c408f8afb076e180c506848f092e050433640699202006405380311202020c30f864d00d2180c28d85ef15f60e44023864b0cee01d450b406980d20c92041c0310c3e011c32586770c9a029c3a58341068e0e4450b80f700eb020c02e40699202029c02dc0191359011e48080a701662bb40238b22803b072c0188603014e0074056805b052218ac4808265010a23bc08a8cc50022095a02dc8f3003a02b423c839900e201a43ff878f0fe6202c3fa87f910061f443f885f70c26016c31e85310a861ca45a78bbf07160f9c3618c8880d301c400e80ad0c06029c0638075118a1fb43d58069042227944368a0d056a132c49d85290a76232c4be88d080eb01d440f87d301bf055c05cc545136d01d605684790c06194430980b904220aac5a78bdd0c7a09e413e85450f461e0442788a7024a099c2fb8074818f210440788390faa1e4c2a2861302ae031c6a98a0c818f055c2a2882d005a28144d8883b107a164416e81811296059425184f8803b00741c88084813708443d440878fe620e43ea8793003e20b2042c0310b7d007601880a701e60e0c2f583930132180c00e829104c625ec074401d803a01c652388410fe609bc407401d827e026c0388087003a0214060cc351826200a038c7d30fda184c05c401d818201c400e87a317a622ca038c78f1002202c3f88b55177e105c2078b4f0da9007610889e902ae061415180711a6205f400e827901fe05940f4824301560efc04083bd069e08ca060c8a50ffe2f4c3cf409b8b9a17dc45388af0b761ffa043c05b010b22ec40587ed17a61eaa034c1570fd9016e31f86130fe2207c2a286428063072c0538901087a10ac219843f0c060574192801100b6189c01883ad010a11c4043827905220d6c08e8068810f10ac21980de810b189c3018061053225ec04280ef1386046406382428063189c21584330c06029c2f780310a421494077873f01ba045c08c867280b710f421583250c4e240400880a70866180c1c885ef0a42149439f805b0ce203ec147405b92020064053839107660f5c02d80a7120210f42158433087e180c19280110c4e04142f785050a361484292873f06b6021c04481410b8e0622041c0a7141a0a6414880830272026c1da80c100fd026e1d680308107) (ReplayFast.packedGroup 6 0x10462e434f80822f221a6c04117a10cbe02089fe862f0104347431180821ad2187c04115610c1e0208ad885fb010449342fb80822c4a176c0410e510b7e0208b1885b7010418b42d98082265a16ac0410d250b36020873885130104396425b80821a6212bc0410d6108de02086ac80b3010402c420d80821aaa0f9c0410e4d0686020869482c301043b240fd82c603f209ac21513c903f664185e90ad20b3426a40158c4618842f58015064a10ec1da4057880a101c2f740558f1e00143f9404f83de0d5417e404185b22224188830f060e015c02a804f008217cc4488031168d01061a7834d01fa216c02082b505d903f6164804081b30f5c2e1404180820d441a7834d0906102c3dd80a7076a0e0c1c883bb10e9010602080d911220c7414440d981fa096c444404191120684020813506720364448413582c221d40d0804103e604d442d41f384ae22140d08041041a21f41a380d911220d0416f81e103e608dc0f381cd04061e6c29487db0ff20b2e0ab81f484af03f4446820d10fa0d4c1a685370b4d083610688851112095c42d824d05960b6c43a42cb86020b1c1c88abe84af058c1a9834f069a1bd417689fb0b4d08360d08257041a216a12bc301058e14044ce8257064a0cac496844884af0fdc1ff83ae841b1f6c1d4879881b303f406c404186220c3c183805700aa013c2f985f7008222420d0c28902c2068412b820d0649095e144888901fa095c448825b8be6036212bc603025d08361c9835f14b90686197832b06f104d61a8834f069a04d20b0c34f069a0c043cc885b05e200b43ed413587760bb41c182b5157d043e0f7825a81fb20bc16583ad01fa22145a9810f0612095c0d088910c020ce4097410f859620bc1d6810f067222440d082cb075a03f45a9888505aa0e445e582b502c204d442d416182c20bec2aa8646826b0d3c1a682ec821f0b2c07e8b53110a0b541d6820d06f60de40448347037e0f2c08782d912ba04d216cc2d9105d0b5641782cb075a0d6c16c4257859607fe19083a681fb083416583ad0b3a03f4448861f0c020c0c19c866d0cd207fc12b864881fb20bc16583ad01fa21c41c8830906b62972165c7db111220bc10685f507820c44187830700ae0154027835106a60d34165865909061294448840b05aa10740038884878317542e682cb04190eb643a820d05b717f41a8834f05b5010619c8040841b1e64106885b0fb60ea61a7834d05c10a26442882f16fe087c3ed420d83c6222441783ad041a21c41d483c110ea0f0c3cc85f306a20d3c14483091a3e0ec21e1c3ad041a02a443843c1905e0eb41068871075219440f78391079e241c08d80a917720ec41bf8308841b20bc1cc80fd000a074444281c519c6006410643ad905e0b644488311061e0c1c02b8055009e1e645b4830310f62d1a1d5c3910b850ea618082890f310e9e1b28324874b0c2432540839596020a1cfc021182d011e21f804682c30c040b0439d8bfa0192031c29100c50e6e1388bd285f70c0417d4397861221da1c5c4790cf90e0623c844286ff11e42394029893600a21bec49f00510dee24e802886f312640144377894200a2098c13100510d9e213802886cb1094014435f884600a21adc3d500510d5e24b802886ab0f64014434b870200a21a3c37b00510d062358028867b119c014433988d200a2197c37900510cae2178028864710dc0144321886a00a218ec67900510c662198028826704cc0144313887200a2186c48b00510c262188028860b19ec01443038cee00a2180c3db00510bfe1a284d683d307a44d341a1834221c217dc5eb0c42058216cc2d90f310b8601682f085bf129416542db8776176c16542d9800a21c216ac353069a087c2d642cb869e0d4c27042c5988e227203dc489090a01ec5f940dd986a0372161c65709090b06514840f082e07f451a41db898e0bbc25182d103be16cc0ed402996e200a2088c377046d00a611e815d005101fe03f811101e100a63e187a1106e001444b8901100200a41388031117a058c160413986520afc09c8370831f08541388005031d0b06014860d100224fc45940ad8376071405642b783ce073433542af838a17ba014c8b9106e0abc054802914fe2002014c0290f8600c4157c7a1000a225a014c7e3117622f42f98029112e2bcc40e86250f8624040538ca7121e012c6b2428f839a19a2145c3d703e109d60d784ca82c3058452e42678c062872045c66b011619c2130c1e30485097e1658caa84bb115c597848484b70f5c1e44259842a16a203acc9f00e904862f9806a820b0414090414989b20522083c4d9020d054e26c8152815b02b4090425789b22b320a5c4d9029500de01b812084ab26940904251899e0482127c4d9097109364d58120849333140904247999e048211fccc9024108e66608120846f224c090423586420482119cc3d024108b61f68120844f29ac0904225929e0482111cc230241084e6108120841f251c090420d97320482100c953024107e6577812083eb2bdc09041f3947e04820f8c943024107be16d812083d3163409041e78bfe04820f2c6050241078e303812083c313fc09041df89f204820eec4f10241076e27a8120839f13bc09041cd8b2204820e4c4b70241071625981208383136417041bf89b20b7a0ddc4fb024106a626c8506824f)))) (q (q (q (ReplayFast.packedGroup 6 0x228c04182350ffa018c28087df10be0b4c01a88a10116001a01ac6031a6a09e433680350295022e041806302222254280885f006e0b4c4198831015a228c11a87fd0816022c45082710c7e1754309816f1031022e109808280c7020c03182131141018e44f80ad114601d4301808b0b1e1f7c41982350ffa09c403a8037022202b4451860304220aac08e8d3504f219b40a5879d022a04a4031833d0f7e000419182f880eb02b445180830bd218a40cb8aaf00ea044444a8037010617a405688a30c4e18a417c844910be0b4c19382350c3e18ac03888191142182c418860310661ff43bd88490fbe18f410881d50556272c29a8a2317ea048c13d82fc80eb044444a8037010617a405688a30c4e18a417c844910be0b4c418844b0cca198c44f8075073a05942ed80be822320cc11a87fd0222228413880ad114604dc19c87df04222e443ce41118222020c05688a3026e11b430181bb0eaa0be4003816305fd04de0418213113e20cc05688a3046a1ff445087df04e2180c10882ab023a34d413c866d0c1618ac09b4111815a228c11283390221089611a87fd1066020c3ef821311420e6c3ce42138aba03f4324411181061f7c05688a30c0620cc11a87fd03aa2284088800683ab084413882ab023a34d413c866f0cda16d43058be106f906ee2f68395032e2aba088c60106ca0ce40dd40ad906602b411a87fd0fbe2bcc40c85c11142037e13882130f7d02b60418833046a1ff42ae88a104e214a44aa405f867a0a3a01bc79d0106017c44f87df1066020c11a87fd0ef621241f180ad11460d0c01b40ad846a1ff41088083015a059406f8a8910bd037e0f38083038a04442248553045a0be2041c2350ffa2264041883304e2037c3ef412f84e2037a071c165019b128c0ef40838f3a1f7c4198899113e22840718083046a1ff410881d5172200dc45181f703ce0a3c19e80cd022231f442f40e38106226411a87fd0f3a1f7c419821101c604a450282ab0a8a075445040e3846a1ff43ef8833042222640ab80e310be12940418347044a228c09781c1140a14a42a282671142180c4a4830d06ca06ee19081ba825f0d1c1aa83390c020de4097840b058a22841b2832105f10b162a282b784e2190a0eac26b03aa2062112c8990106167411a87fd1892228411281ff0c4207a2133caf10309038e44c82350ffa20cc3ef8c7d0f3902ce10889e48107227c0718819113a226411a87fd0a761dec4248833058a1f7c2d785a90aea099c45185f303a204e46248ac5132204a41b1865705061efc04180b30909038e44e8899046a1ff429d87df02ae08544198995139a078c45189cb01c616a413c88a10aea07dc33541398a76055c10a8185099616bc60f82eb027105661358158822307340f08111011618a431382f884af0ce41e440c7898a2654063423f83ca07bc1fc423581321efa116c629051e0adc19e827911f10896450864b1142188c32780cd8ac6350a059c3e70c2e0c2c1f288a1081604843bd821115e62064059889903a208940ab87430842345c32e89e5060e1c542fc82bf0199089610881210ef622640ab865d191606141418257004e0742059c6250165084e4a081cb113107a644e89830c92192c64e855507d902ce57680b305f1075664d87be837704bc17c41978aa6157c17c40db81b60ba42a0407f866e143417d405f847e228201bc83301e600dc44c807f04fe0a04141881903c6017c3fe8c4902ae084445089e502fa0614312885f02ca009c0f0821307aa07fc509896480bf20cc03f827f103208d4419827f103209e43df8c8505f20c8c64280a300bd01fe4198849032e228469a811f0ffa206411a87bf014606ec03f805f85f2159c02f407f8c5e035c03f41bb86460d9c0ea4197906600dc44c8305032e217c0168d050ffa0e5c5524197860a17cc1a381e103d207fc325860b0c46196c1928575135100de01b8849047e22841f18112806f06ec2ce877b05020a0c01b885f005a08fc450860d07c618fc4aa8bbf066e14a41ba82f3056a089201bc1bb068e065c45080fd060a00dc1f94197868e0c6c17181c50ef621241f18a29045a11243fe82f90422088c0cb889486370a0c14081bb0ef6212418d83e507e6228430683e30c7a2efc12d83cf07c1065e2f9811305560a041418197024a25543898aab066e1b4c20d43f381fa0c1456f81e907db0d9417c43e384e20f8611687fc86871834089828105062fd412d805283a7100c1bf410d87260d7c46d40f5858e074c4ce832b06be31a2063c4a307b901a61ef88a311a610fc053887b018e0c1411e812907c217ac3108623076a31a41a180f501ee043403443e1984a243c2b28555101a31a4108804b055609ac41443df800a210a1eec1e30bdd0a3e0f3828e821f07941c8810e87b70afc38a81f2820b309c082400f84e2003c15543d99276079a0eac2f908161c3c4bc80e702ba07541ec852914a6228a1ecc70f0e7d037634681a08083010406e42c180820b020c7c041031d014e0208052801f010400743d580821d12076c04101d90f4e0208ad6813f010404f43d1808229ea1e7c04113450f2e02088ea80ef010403b43c7808227221bac04106e90f160208bec832f01040cb43c3808233421e0c04108f50eb60208b34875301045e242b380820aca1d3c0410ae50d4e0208c7a86a3) (ReplayFast.packedGroup 6 0x7ee2fa812300b60b9424381e582160a92060c2cd05aa07943ac8743042e162420f8ccb05f9018e0d284bb0a8a3124138817b0182018a020c1db055a12942fa82d3144607ec68a854504e22654020815504271b8402d41fb8bea318425282d309c207ac51181db05720aec15680231abe07ec12585f51abe129401181db055a0aec15c82d309c2288c63081eb03f614cc4ca815504261c4c20f8c6303d9084e0f58c1483f70b3416a82890eb21d0c1d38589083e0b0c2fd41af835e06ac4ca41ed8bea0b4c27081eb0046016c1cf86e5071a01641df810900c9079616682d505121d643a183a70b12107c15381df98c60f120edc4a5098e055c0d681d382521e320ddc40d074506d61d18389070e0f2a0d9c1ed1b1106b625284c3098e06cc0d682aa835312940118aa909c207ac54f858901261d6422882cc831b17b40b189188307086c4c741438bd60b241da40fd86c6050a023c0fd008d060631280fd103d05ce1ab80f682df0cac1d7415b87220d6c1d8410d860204320a9c12b03f500be0178182827700140e84127862605ba08fc11903a502de307861103e501fe2ed8389031a0f42037c11504c101861ad8bca80b7138427281eb02d9015605d811500c209a2009c7d100b61fdc3c7806f10161fcc03f865100aa1ff408f801304f21ff4404801305020a0c01685f30fea1dbc09387b11202053c0c089e502ca087414d829f060e28a41a98c3513a2032405586bf1a620bb4047826102e602da093c80311fa1ec2009c7b10026240203fc05500fe1ff2037c05b0fee01543fe87f300de17ac2f180fd0c42188c637843b10061f443c7802d0f62056c053814f0e960ed45a881810c9e0ad4403816502a6076a037c05b0fee01543fe87f300de179c1c9839105ba1f443c7802d024e056c0a78b510302201c09d81650c9a08cc0f2412780aa1ff403783910ffe179c1c187f300b61fdc0dd812710060b4c3fa87d10f1e31840b2816b02d20efc0558243062e09e45a2412780aa084c3fe406f8fe601543fe805b0fee06ec0da880d024e17940f186090ffe0b4c3c787d1005a0bbc17882b50652077c401806f08162454184406f80de06a456141df8ede12946308957175605a44038581065e019422983050749049e02a87fd0bde049c0ef8213808e1ec20f2c43b18dd077e02a87fd049e0792093c5ef0946049c15780a9048e200c1da82b5098e053c0ad41bb901217cc03fc1b51019016e02a87fd00fe08a411d87d10f1e06d40ea81bb03be016c09d81e5921e1ec20efc2c9002906ee3f9880d016a2b140dd827f0c4a1fc20eac309039f0c045f241bb816a16743f98b9116b22b14325891f0c92327413c842914ea293463741b580621ec20adc9010f610536225845306120c04182834706f1045e2c2816b0502314463a865e81070c0452e407f8f621f443f98809101601543fe878f0fea1dbc01880a7120220340a785f30c1a047c0098281050601fc14e815b022e1ffc4b884531226068c243840b081e0d740888083029a201c0f08cbe8107160404183c4822f029c1c883d7022e0ecc0e382b502a5056e18c83011a3101fe30687f50ede2efc4aa8a290816346418083d7172a0d4c20787ff00fe25c208fc8091016203430685f30fe61fd43b787f100e209fc08f8b4f16aa2efc4aa8a290cb6197411b83e7066e1604166412783c6297421d8429047231ba08bc1e507ae0ec421581ef03e206d4483401382c6004c10987f7014e012c0a7880302b60e441ad878f0062203409381e5022e31bc21e847e822f072408b4127901217cc3fa876f1276265415a82b9076a102c21f880b0c1a288432d853104ba113c2c282fd1566049a0adc0a702b60ba43ff81bb08fd056e10982dd0ffe200c3fb80a70096053c2f683830bce17ac1188031101a056c405890f0a5204ec4ca859d0a1216640e7415b901217dc3b7860d1442196c22c878f0aea00b40c0816503be129449d82d30b0205a42f083bf012a0d42009c163014e053c69285eb07220ba43ff8803046a06ec1db82b50026075407b813302b60922109c0a7029e084c11681c717f6200c15a815307b20794112880c845b084c1168603101908b61eb8225845a1ffa109c7f504260c041eb878f0ffe0ba422982248427084c053814f038e08d4174c031101908d64018235076e095e15a893a846b06ec3ff892302a5084e053804b0062203411687ff07ae0e440f781f1120e084c08d837f063108b63fa81bb04260c04229878f044b1fcc094895111f2068c1e14213814e34620eacd4b12a106ee21f83191946202a0dac11b06fd065e214899e831f0e14229820082df0c0c325414b86b60e443008256826f0a4464240ad86020d1c1bb408b81160b5c4b8871b0c2a0b32045c6550bc2022c056411185a2347c17b40e9814a1e2a00ec01d0f6902fe074879c815b144c16b871d03e501e603c84848107114c0418cf48117114c2ed83bb0baa136c4b8406f8aba1932036c06d00de121a03cc0790905020e2298d0e80d316743f780690f5901d618c87ce80c70b3468440378612191a003c007046a20cc44e80830ffa21243ef879d031e228407e8c9d0c92156417c87bf006b10b432540079066020c003855d114208d43fe82710a5202b445186030c7a184c40c82910369001e03a8037022220c444a8833015a)) (q (ReplayFast.packedGroup 6 0xc018879c80071eac3c5804b0f22028c00687ad0c561da43ca8399082a3574028801313d61e8c09f801b00060aa408e812300660bf40ec815d008603bc07b80d701aa0e040338345067e0d62019c79113d61e8c3c583e502f614dc3d3897b01b5000e20a878b01461e543b48051002627ac3d1801b001a02646ae82a1091212140018387037605ec22882bb0a6e0dcc39780bf0419000e3ca8769001a1e2c02587910146014400989eb0f4602641508415003635743d680bf0005006e15e8a310d4d000e20a8485089612244f587a3027e18ac3b4879500f60bf43cf80f90c020514033800313a6064c1e940038f1600fc3ca82890d7610543b480a1000606d40ae82b50576006c0198796817f082c3c64099882a04fc6ae82a5054628cc53685c5152e190c1208123057a12f416c82d503e614dc03b83d30d6e1d2438e8c290906028416b8d0708c501465ee82711826081c1528a9700a20e9c144408994be19d463f8cfe8097012c3ce8089054606543d5878d001a1eb430f821109ba004c06987a681131e2c041c26b00db0264009404b8f16003401887ac801b03cc01b800d0f56012c036879104fe1e2c21f80a715820a943cf811d072223c407b406d801a1eac079808300da329c3c54083801a1eac31280f3121e1e2a036c651006e2d6400687ab01e615542b18645064a03a41c98a0a809700343d5803701e60e64328808304d61e443c580bf0c4a329c053804b121e358c5ac404993de004a006c0f301fe183401b80f30ed21e545fc863f03fa25543c5840b0a52014c009806d02c21e9c07582a504f209fc3c880e909fa012400680f704be02243bc40eb82420a7c23e865c80db105c09082a3055604ac23e83c50a1a316a029c06d0c1a0b0402983a7055500de01b8083802603ec079406d8c1a31441408112806f03cc01b87ab04e225043d189550a521ae43d3860d0c7e0e643ca878d078e0f9c1f4806d0bda0e440c4879f04a20e743cb406d806e1eac69a8271176e27a43b480ed050604b43c580f312821e8c306863f081601b43cb82f3056a03aa036c30111b500de07980370bd61b1403680a90e9501b601b86250f2209fc0368083002501b601b80f30d8a1e2c184864f014e01240b98d10806f03cc0d880f3061200dc3d1806d0f4e14a42b58013043216a42bd80f3006e1e8c0e283dd031a0e4c50d406d860a2b7a01bc0f3061201b43d38305006e15940098d8308ea1e42041c9cb0f1901b603680f3073204e43c6406d81e6004c0d8855b061235bc19283930a5201b4041879680db03cc1c9830900da29540cb406d87ca03cc1cc87690f2a01b40ed85d5094e07b42d485af0afe077a0f6c21f0f19077e090836106da292c1e2865c83b703cc26182b5135a02a407941d382ae24ea0d8c3090c9904f62bd836906de0d8c031813d0b9e197c32c816b0baa175c30a83a909c20b340848b20827b15ec1b4836f06c6114c22b831109562a7c56d813c82df0b240b741a9868a0c920b6c0050f45051e3cf80051129042622a8d1c8117114c4b880630cbe17642eb808b077503062078c9902f5025e1848bcb0c020ce4181890705ea0de2049cc8b00f208da040c2bb00ff01fc1d1407d80f2322c4c3404f868e132c4ca82b503c2013a02dc529056a30b202cc4a5098e0b4c4c28c61094a05540ab82d30bea13840f5802300b607b437282b101020164084839c80db1e741ad879e808312942fa802303421b8412d874d05fa14cc4ca815502da3184271858108c500ae01582070082055c0b5817c808317d40158207094a06cc0e982a88057076c15c82bb055a12942fa80230056138427182e505ce341402086df03ca12240368093083e1d0c16a853300fa2652049c54504e226dc03ec15502d901062fa81db094a00ac27082e71a0a0b94271804105720aec156802300fa024c37280970bc2051c3458095035101b60368488812f03041c7809703531f743c640938bea129401181db055a0aec15c804100561384172807d05ce341427180930bc20304359800302d901f6389807d059a183c30a841f0912120c09183a7063d03061f783e90905024e0a3816c80fb0fc41f5848280c7113c5da402b83b60ae415684a50bea008c6af806302ae092c108817d14e2137c0b4802b05d606a4243812303ca024c17e834d0dd22bcc30b865d053a2562031c06303a6076c6af807d055206bc152407d8bea01f418a84a50046030437081b10126195c32a8485090e0fa417285e11552051c02d41b18bea129422881fb090a121c1f583e905ca17840a38aa881831d6c183858880fb318c1b5806d87ce121a031cd5f0bea076c15682b900c60aec252802300da06bc03e82cd05aa1d640f287430b120aa420f81de80fb076c15d80411abe17d415682b900c601b40d784a5004614cc2c0899502aa06c406086df0e8e079415481fb046e118c03e41fb821607ec24341e5824604ac11b40c18b02008c389841f18c6030409183a7042d030624282a90216096c18f406d9abe17d40ed82ad0572018c15d84a5004603042998d5f0bea129401181db055a0aec15c806301821604020899502aa01b4389841f0436048c0f284848437318c011858104b6085e0d0874d0dc2118c24181fb85ca016a036c5f500461b7c3a381fb08c608dc0368217025601f61b58c1b00f9) (ReplayFast.packedGroup 6 0xc402987d5000a24443ef40538462004c3b687d70faa09c4029403180be1f7c018800e80bf1f54002878c808f017c00940458632003a009c00f0fde011c46c804510b21eb400988d31086001445180e501a5011e3d68045108600144518047001d0186053800e80b3105403f40459086231c02288a3000a1eb2022c7ef0f5a004c469802b009101060bf8c1f06e100ae10a853b02ae26542d480258a76055c0428287049625940ce8170801f1ed407e87c5001e1f3c07a87cb18921f34015804510d61f2418280250bea02cc3df80410cba182c1d24041808a003c3e780650b0a00ac030811d0f6a03f43e280f50f9631243e6886b0f920c1405983970f7e02b43dc87b7089604041bd837d06b60d743e0878b00b20b4c22c812505720b8402040658056018408e87b501fa1f1400787cf01ea1f2c62487cd008a21ac3e4830501660e5c3df80ad0f72009425285f50cbe2eac22587c106b60dea012c7b501fa1f1400787cf01ea31243e6827f0f6602cc0158397004a0112030c7b500c20aac00787cf0f6a02cc07e87c501ea31243e6802b072e011453980258bf214a4012406181661ed407e87c5001e1f3c07a8c490f9a00ac1cb8045035e086415287c904fe0c146c187b2805703f43e280f50ed61f2c05987b5008a003c3e7878b0f5e00ac2528157159e08440e98ac500a2151c15f8715060d003e07a80fd0f8a1ed400782c50f9a187c07f85290a761f2433a8648804b28143d7400f8816003c0128095081603d43e580fd0f8a011425285f50f6a02cc3df87b7140a13142618155056a0cc4032806108360b8c3e0874119d2084a04ac0f50f9603f43e28045094a1ed405987b70056130c032c331057e0f6c38a8741083e09c4609402581ea03f43e2853b00ca1f22007c0250f9202543e680b30f7e03f43e287b5008a1f2c07a840b001e0e4404b802b0f720f5c52e409782960d6c04b81be812b1ed407d80f4804b0fac1f2840b01ea1ed4032802516761f32012c6750049019607a80fd0f8a14a42a2818b0f99003e1f483eb008a03f43e284a50f9617d42f083e70616102c07a80b30ed61f04032800f081e1f341de8095021a14a429d818b0f91043626284c302aa1a1a007c3eb06160f9420580f501fa1f1402284a50f6a02cc3db810d0f9214ec00784210e8235ec261410d81ea03f43e287b5063a00942dd87cc804b25242aa802481ff02cc3df804501fa1f1407c899481fb02cc3df80a9038d003e10c800e808b03d405987bf0f6a02a407e87af042201143e68271047a1e2c0a789e50f72093405c87c4808b1ebc10880b30f7e02a411e814f008a09e4088404581661efc05487af01fe08f40a782110b46061c086804502230aa43c580b30f7e02a44f2812903aa1ee2022c7af01fe312c3e580450f9e17cc10880b30f7e02a414e81e30f1627943dc81e103aa047c08787c1022a053448982430816033c0888254821b03fc312821101661efc4f481b70a5206c4094878a81ff1ecc53981bd04f209fc10787ce81fb02cc3df87b50f9203d4054823d0f5e08640a7817d0166058c3e286e30a76002c09c8d5f050e259407e84ca81f7086405987b7001d03d605980490f7d0396108800e81b30e4414540bd929615145ef40458c4a19d41478a5f0c9232741fb804481671ed4002878a814b09cc381828880eb17d42bd8c45027a018c0b585ad12e608840bb852b0a720d3c05e82fc80d32b843da401381ea004c0948842802703d403488d9014a1fbc42188c7023a001403a88a30f9e04bc00940a590860f7c45180e510de03ec3e787ef059e02941da85ed07262a6426a80d9029e02ca07dc84300eb001403a88a281f3053c488406980d21f3a07ac7cf0fde01a446c884300da09c44f440e586020d1c28082c71a26043407a899d18d207042af81f8815f02bc07240f38f56001445040ed8f2e001442f40eb85760f42073c0e7113103a603c823c81cf05b441c40c388b20802009c0c3002501560d2805481b70a3400940d984a6004a038c1a500e101760d2805c81a7324400940cf834a2c5205ac1a5016903363878012817f1e6c00940bb94ae004a01ec03d0025028611580128133070c009409383ae004a048c557002502262b3801280f71594009407982ba004a026c04d0f4d01460138b9e809b2274002883c80770a1c102816b036600ea025c19b0025010e1c3844f0c2e0c2c2f986590afe2cdc12e8093160206ec617807903421bec36380910d1a12c4068403f84b61cda00bc00d0f25000e0018792801714ec53e40038f1a00fc3d3821f001a1eb430f80370f16000c13c80430f221cfc4bd8c4b0096004c117800b19fe2c545098017143e16a451587a3017615d43cb859b159e07bc066400b8c3e00dc28f8523033e17e4051867300ce102c07080e7047a112c005804d0905012e6b884fc80871e2c03680370f1600343d68031000609ec122878d007e1e9c318876904d6275c08e83a7019e1d8467f850b0086072c3d140438b36162c371403f801a1eb43c5861f011100de01b81f70f5a049c3c54037806e1e4a019c39101b1000e3c5800d0f5a012c3c8862b0146000c044823d0f4e00cc0098d71026e0a4452b83248067053c3c5800d0f5a0864154812303961e343d1873f030a14ec37181870372132c14383350759000e3c5800d0f5a))) (q (q (ReplayFast.packedGroup 6 0x33cc3f0881b00ea02a411e814f132a24ec2948333057e17e437d840b0e6212240ba837281230f5c1c88061012101ce326807b16b501c602b80730fca003404b8071022e04a406888c10f02015c0a68ad11226121c0d181810816193403d8211158a0a0c088407182520344460805703c203dc03840d18b3a2db45ad827904fe06041fe881e812f015c05481d480e700cc4534071812e229a01fc81f0272208a014c07110da1fb446280570f5600fc180807300520eac4574091847a0ecc0a7825680e70e6409c804880531eac1dc886d0fda00fc18088d1068e024403982a9023a018402280d3005203c408c817280e701cc3f6409190da1fb43d5803f11a20d1c180827904fe209c068807307720242068c3010bd605bc61c409184ca045407c817d02ca098425281c104cd01ce1088048807f215c3c3812900e60a04141809108a6121c0d180d10222087401f40d185060a0403585f300ea087c1b78aeb1556288c1e24091812221b2039c12910da215c5a28b6d00e6024601988ae80e701ac2f98d6908a604044a840718fda23143d5802d1a0a011e0248056807300d42ce8039008e01c40398841008a015a038c0390a52102c529404786be00e4294840b006a063452988a08073064c0238a990352034404880350a52040c01c81950a52102c15b8148807300e41a380fb0b96080c28d812503ba0594048803500e2069c46240718122147401a80fb0a52102c321819d00e1040e294840b006a040a087c15d0235040e3f682b70fa903460d48091006a2a6401c8529081607840a480d1056e1fb2068c2b7032902ce089813d02c500e601c81971531011e1fb83fb023500e60c983450072043c022889910ca00d42058529023e03ec07a88a7008e174c225811a808f03ec1a28125008e058c3f2832504f2024469a8838807300d4022834502ee024428580b302da03ec087819301ea21842fb840b10be28e44f68529023e00e448489be80730af407d80f510c20e143bb884502aa046c22583bd011e0f2c348861100721b2c320810304de03420bbc345021e064c19283f7023505b602280fb02da0aec003416d8a52102c3ab8006823f21b446288a105761d5a07ac0f5023e05b2059c3450166066c635851d0a32014c0c7811302ed06760928176831f00d446a819b196e20fc13885290816063c412419b80a6065e1fd83f70326046a0caca051189064e28c8345030a0c920c6c017000a06320c7c6130c8106365298840823703ec089816c821f048c09083248203121c0d1861507a502be06c811b021d029e41e80351081013e41f85f310561dcc0ab8095010a20f401a8841129615145298d150036277c208882d059a0acc027871b015e20d2042c1570be6014429d8a8b042a021400589bd12ca04041b889f10e662cbc5d1868c80c720fc2f9809500a220ac3b98b25013e20b40c5883d03c2063c41a82270aea018c053865a831717cc592853b042a2c7c021830e8313028c01e80f281a7034c49941778106058a009c10d0106004a08dc11b02ed03be04880da801f03bc00740f181e2003a098c131001d04ce099800e830f0c8c007418586ce003a0bfc43f001d035e06b800e81c3038400740d581aa003a0bcc651071505de328837e82e7194423b40138ce6004a0b6c669002505ae336801282c719ac00941618cde004a0aec3410025052e1498012828b0a54009413d852e004a09dc299002504de2c98012825b163c009412b839a004a093c675002504960f38012824718a400941218c4e004a08fc6010025044e3018012821b18ac00940c38c2e030a011c023062103f62f986588037106400d4019855a0f6a00ac019002901ce25d807280af04ec02b40df80ae20ca066c3030025015e07e806d1132037c02687df00ae04bc450405780ae033400940df8fbe01b444c853b00ae1b8c0ab8025932a0092066c675000d020e148801280af01b406f87df1142020c40c80fd1132189402b81e9027201b2051c0a3001d015e086808310322284003865101fa074444c86250ef604a45ac8ac50b3a09e414082831896098c0898111064e068c194832d0202114c2618157112a128c066860900ad044e00386250912121c20584530bf22f6c44a852900f616c43048a0505950446088814f047a02745c98b31007d04464f28185004e00fa086c0831032228400380fd03a22264312877b043e0844105821d009a260c03d81290c9a102c4898ccb091208343978111020204341b94111829e05e4603410d805a2744064808f07810406194832d099503fe1ca876281fb072c0074083801a09143ef88a1103209fc00380fd1032020c00740fd854623e410f898280db01b400740fb863a004a07bc3d70722078408781ef03e2112c055848701920d7451d40f58672004a021c40d008503ce07b800e807f00fc1b9407380e609dc4684097812e23040f180f301520b244d640f380d6025c0a685f301e6095411c82d11a3d03ce6b18035012e0c9421d85f915a2207a072c3930c460f72069c42b001d02d60798840816716740298a2c806b02cc3118305006a003a059cd63016607fc182864e81670c1431080650c8d029e14282fc812f20e409d8898812b129c29984c480ff1f5400287de80cb0c4c007405f842202d441e401d907e00743ea405380d620fa018c7ed0f1a) (ReplayFast.packedGroup 6 0x4008800f000a013c03f4013801e000400680a6801f003c009883d002b000462480108027003c000800d1079003e007863100220004624801c801f000400680111082017400980df00c205fc11e8023001e039444580150c99008e008899500b6008a009c001001a210400d801f00ba1dcc41585f30022004c0f187d50006027c0288095105a07840078025101e246c1c18027106a336c061808b01620a1c17e40278c4a078c07f8223111601a432640258002004430c8062801f128c2f481c9001e1312009c05d0ee620ac00d80010be6004425289950a52151c2998d270faa0144012880f0bf2102c5498012804b18640a88b25007612d406e40238922041a00fc0170001006e02980008027004c12e8055130e114c2c280228027185c1e983cb090605a463a40038826151c001400f80d2284a001c2bd0ead00060008011001e07dc009800300fe01b400d87e9024e007a00dc7d500fe056429d817f00c21f4c53c85f9047a0da40a787d9132a283c00d401f974e192464e8d2c8027003c0fb80010022000c03681570056004c00281290422037c155817f04d61934325852913ca049c5028869104600a400dc083149a007c62580cf00dd000e00781130005004e0fb883d169a192c0a08648801f00040188013001e21040008129016a004400d821102ae0aac4b4810d158a27940be827910da05940898265048600cc08a401b809202d2009c00f002600041cd800500e1004e00e8000801f1e343d58793001e00440978048801f1e343c9800f0002004405a8113023a037c20a8025003601343688697091212141ae844b0ed21e440358059021a020c009804704ca00f415a816b0b62038406b8349064900962a28cb4801f1e343c980df0002004405a801b025e1a5c026800f0f21007e0868262801f01ac05080a3001d006e10f84150dde14dc00d8b1b0da204fc530817b02a616a405b82cd0d3e00bc0f582fd03ca12140858b6c8003004400087d50f1a01fc030823d029e007c012802d0fd9009613880b8803f2c14000c01100020094108812f0012001406f8045004e00d4030801f039e21b2013c025002200040978009000a037c0228037060201844a280270272234201bc00501be31f4436802d83ee009e06683a4804b00940328840804b004400081570a8a009407d8027008a00dc1a380ad026204cc03381370292049401640378f26009401380450a8a055c4168a05024a04ac030815b05ba2e1c0718ace804f03ec2a2815701be2814092812b004e20b41a3802d83c2172c10181f4804f15140ab89de804b017c41e8157079a15140124009806e1eaa000c01119f2009c0388399000a00dc3ca8769016a00b43d3803900020474098813300ce076401f879104da0a94155827d043a01da000c00100ae01ac05f803d0696023400480f28073001401687a701f60e642058185030e0c94090812d01ea051c51c82bb01da0d1c08780ee805b0e640028037016a14dc503879100d600f4099802d014603ca016c005073200dc05a8537140e1e440c28187008e0c92013c06519f20044420802700e203ec1cc8039005a20b41a3804b026204cc033813701b603bc0448325024602ca016c79310561dcc0168073023a020406489d10832023c075407380720e64025403981f6102c0c2818700720c94090812d01ea20d451c82bb105a0d1c06d815d02760582013c01119f220f4038879310561dcc013814f12de08f2025c001031201aa013c53700961044205896500360e646508b03136e0b7c1d0828907961c0c139824500020474098813301962e8c033802703b208da025c04b0c8501960fb80cd00ca192a038c04901bd01ae01f805700cd012e5f8863b027e0af430886130149011e04180ba801f00f4079800f01ae011c1c0401190722b1c3d187e500d609c4008804b13d100460358ac704e21f941088c5905560474008823c80d71f94563821101ce1e8c62c88c5001a07dc0bf8113047a1934325814f019a049c09488c116da27940ac827910ca207c1318a4d189601cc06789e080af04340a28056807f04340a5803e80af0354132405584ba01f2025c00501be04a40224047807a0d1419d815f012500fe025826280530f5c5078bcb013a0ad406280ab035a0362006c02900e2015402b806102fe00342fc8a0b047a0e4c0248d6301360aa408e8011802203ca006c057007e00340238812807f01841cc803501d2026c151826b007e1f4a006c00d008f005c02b806111f209ac074400d80ae01840bf881f1022003447c8129055201ac40d8391076a0ad402381ab04e901ae094806b0be635a422989510bf6068c5ec865f0c2a0b4c0c8405580e200a413f827900ae018411e800d00aa204c3e9881f005a341403c405580c208f40bf862504c617e404c8a4d1416033c2f3839100aa090a039c17f00c2283a038c029012e01ac0148071001a015c1cc85f3025201cc1dc8453122633cc0d1840b00ea192c3268b5b0a52358c1f2839300c2107c11e83b50e86053c15a82d5094e132203ac0a9028501ce02b80730bd618843118325059210ec4d74073801a015c03a827f11f205fc13580730c9501d6038805700ea02443f0817f0c9619345ad852900f6358c0ab8393018d02461eb8105047e02ba03ac07105c6015c048800d00d604a459383990be6)) (q (ReplayFast.packedGroup 3 0x5a004c0050002003c0084003800a000400d80110a76000c0098157042a002409c817d1572002e01080848007004c0058011000a00042cd800d108220ac3b9882d106a000c06f80af0c460242009c001001a1f52007c57f0411002e008801b000a00042cd81570be614ec22989bd01fa15fc4a8800f0989000e00282150022055c000801b0a76010c001818b12ca092c16d825900161bb42bf81990e45003e0c185db077604245554005803e000402980050022004c2a280010be6294c00a882b01be1834007804500c2056c41a823d029e025404384c51a620bb41c184a907ce1f541de8c8b00a20c5a002c01f0732) (q (ReplayFast.packedGroup 2 0x42ce853b000e002c3ce89df0011002e00880050a76006c000800d157208540ab8139001605f2004c001000a1674008853b0006001c006800902ce02f40ab8d3112ca2ae42cd82150f3a104416f86df0e6205c402040078c1a18c45308179000d003600180150fa9000e0018011000a00040098157026a) (ReplayFast.packedGroup 1 0x28c0e3806d002200140068007073204e400383990002006c2f98011001a001400180bd02ae34c4650824b157a030400c4007802200340ab8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449341 : (runProg 6 (evenMask 217) (s2449341,get4 s2449341 0) p2449341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h44 h52 h58 h64 h66 h90 h91 h92 h94 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449341 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4010,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1177,(R u101 Z2316 101),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z363 71),Z4122,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1562,Z2450,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u7 Z714 7),Z1867,Z2685,Z3603⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2057,Z2817,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1201,(R Z2355 u14 14),(R u121 Z3136 121)⟩,⟨⟨(R (R (R Z461 u2 2) u14 14) u26 26),Z4138,(R (R (R Z461 u2 2) u14 14) u26 26),(R (R (R Z461 u2 2) u14 14) u26 26)⟩,Z1620,Z2487,Z3359⟩,⟨Z765,(R u101 Z1896 101),(R u101 Z2738 101),Z3651⟩,⟨(R (R Z1072 u69 69) u81 81),Z2135,Z2863,(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z288,(R Z4077 u96 96),Z288,Z288⟩,(R u91 Z1384 91),Z2375,(R (R Z3183 u58 58) u190 190)⟩,⟨⟨Z551,Z4154,Z551,Z551⟩,(R Z1735 u2 2),Z2560,Z3427⟩,⟨(R u1 Z819 1),(R u101 Z1937 101),Z2769,Z3745⟩,⟨Z1106,(R (R Z2195 u44 44) u171 171),Z2903,(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4106,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1494 u89 89) u94 94),Z2406,(R (R Z3236 u64 64) u191 191)⟩,⟨Z682,(R (R Z1817 u67 67) u97 97),(R (R Z2615 u52 52) u179 179),Z3501⟩,⟨(R u66 Z909 66),Z2023,Z2792,Z3825⟩,⟨(R u7 Z1139 7),(R (R Z2274 u76 76) u124 124),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z3991 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z4014 u124 124),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1186,Z2325,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u71 Z369 71),(R Z4126 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1578 u27 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3318⟩,⟨(R u7 Z723 7),(R u37 Z1874 37),(R (R Z2699 u84 84) u124 124),Z3610⟩,⟨Z1025,(R u57 Z2074 57),Z2830,Z3937⟩⟩,⟨⟨⟨Z159,Z4064,Z159,Z159⟩,Z1212,Z2361,(R u121 Z3143 121)⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z4142,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2497 57),Z3380⟩,⟨Z777,(R u37 Z1906 37),Z2753,Z3666⟩,⟨Z1083,(R (R Z2142 u58 58) u170 170),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z3957 u76 76) u124 124)⟩⟩,⟨⟨⟨Z293,Z4085,Z293,Z293⟩,Z1449,Z2381,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4159 u124 124),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u66 Z1753 66),(R (R Z2566 u58 58) u178 178),Z3445⟩,⟨(R u1 Z827 1),Z1957,Z2773,Z3754⟩,⟨Z1115,Z2217,Z2909,(R Z3976 u14 14)⟩⟩,⟨⟨⟨Z334,Z4110,Z334,Z334⟩,(R Z1499 u89 89),Z2414,Z3258⟩,⟨Z689,Z1825,Z2627,Z3519⟩,⟨Z921,Z2028,Z2796,(R Z3895 u76 76)⟩,⟨(R u7 Z1146 7),(R u37 Z2281 37),(R u121 Z2939 121),(R Z3995 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4051,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1193,Z2335,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z392 1),Z4130,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u91 Z1592 91),Z2469,Z3323⟩,⟨(R u71 Z739 71),(R u37 Z1880 37),(R u37 Z2710 37),Z3632⟩,⟨Z1034,(R u121 Z2093 121),Z2837,(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4069 u96 96),(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1233 u84 84) u96 96),Z2367,Z3158⟩,⟨⟨Z500,Z4146,Z500,Z500⟩,(R u37 (R u1 Z1677 1) 37),Z2511,Z3386⟩,⟨Z788,(R u37 Z1910 37),Z2758,Z3690⟩,⟨Z1093,(R Z2166 u122 122),Z2887,(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4093,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1468 u157 157),Z2386,Z3211⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4163,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1765,(R Z2589 u122 122),Z3470⟩,⟨Z865,(R u37 (R u7 Z1973 7) 37),Z2778,Z3769⟩,⟨Z1125,Z2221,(R u57 Z2921 57),(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4114,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1515,Z2430,Z3262⟩,⟨(R Z701 u94 94),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2642,Z3545⟩,⟨(R Z943 u27 27),Z2033,Z2802,Z3907⟩,⟨(R u71 Z1161 71),(R u37 Z2290 37),Z2999,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4056,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1197,Z2346,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z405 1),Z4134,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u91 Z1598 91),Z2482,Z3328⟩,⟨(R u71 Z746 71),(R u101 Z1889 101),(R u101 Z2729 101),Z3641⟩,⟨(R Z1049 u5 5),Z2117,Z2856,(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u14 14),(R Z4073 u96 96),(R (R (R Z272 u2 2) u5 5) u14 14),(R (R (R Z272 u2 2) u5 5) u14 14)⟩,(R (R Z1256 u26 26) u27 27),Z2371,Z3178⟩,⟨⟨(R u91 Z538 91),(R Z4150 u124 124),(R u91 Z538 91),(R u91 Z538 91)⟩,Z1724,(R (R Z2537 u81 81) u97 97),Z3415⟩,⟨(R (R Z809 u76 76) u96 96),(R u37 Z1915 37),Z2765,Z3699⟩,⟨(R Z1099 u150 150),Z2170,Z2894,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4101,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1472 u157 157),Z2394,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z641,Z4167,Z641,Z641⟩,Z1791,Z2594,Z3491⟩,⟨(R (R Z885 u2 2) u26 26),(R u101 (R u71 Z1999 71) 101),Z2784,Z3820⟩,⟨Z1129,Z2254,(R u57 Z2925 57),(R Z3987 u84 84)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4118,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1553,Z2435,Z3298⟩,⟨Z705,Z1852,Z2646,Z3598⟩,⟨Z982,Z2051,Z2810,Z3918⟩,⟨(R u71 Z1171 71),(R u101 Z2307 101),(R u57 Z3010 57),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4011,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1182,(R u101 Z2317 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u71 Z365 71),Z4123,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1563,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3315 u96 96) u124 124)⟩,⟨(R u7 Z716 7),Z1869,(R (R Z2695 u84 84) u124 124),Z3604⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2064,Z2821,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4061,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1202,Z2356,(R u121 Z3137 121)⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z4139,(R u90 (R u66 Z483 66) 90),(R u90 (R u66 Z483 66) 90)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2488,Z3372⟩,⟨Z768,(R u101 Z1901 101),(R u101 Z2742 101),Z3661⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2869,(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R Z4078 u96 96),(R u66 Z290 66),(R u66 Z290 66)⟩,(R u91 (R Z1393 u89 89) 91),Z2376,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z557,(R Z4155 u124 124),Z557,Z557⟩,Z1750,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3430⟩,⟨(R u1 Z821 1),(R u101 Z1938 101),Z2770,Z3746⟩,⟨Z1109,Z2203,Z2906,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4107,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1495 u89 89) u94 94),Z2408,Z3251⟩,⟨Z683,Z1818,(R (R Z2616 u52 52) u179 179),Z3503⟩,⟨(R u90 (R u66 Z910 66) 90),Z2025,Z2793,Z3854⟩,⟨(R u7 Z1141 7),(R (R Z2275 u76 76) u124 124),(R u121 Z2935 121),(R Z3992 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4015,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1187,Z2329,Z3105⟩,⟨⟨(R u71 Z370 71),(R Z4127 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1579 u27 27),Z2462,Z3319⟩,⟨(R u7 Z725 7),(R u37 Z1875 37),Z2700,Z3611⟩,⟨Z1028,(R u57 Z2076 57),Z2832,(R (R Z3939 u14 14) u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4065 u96 96),Z160,Z160⟩,Z1224,Z2362,(R u121 Z3144 121)⟩,⟨⟨Z493,Z4143,Z493,Z493⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2499 57),Z3382⟩,⟨Z778,(R u37 Z1907 37),Z2754,Z3668⟩,⟨Z1087,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2883 u64 64) u184 184),(R Z3958 u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4087,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1450,Z2382,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4160,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u66 Z1756 66),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3446⟩,⟨(R u1 Z830 1),Z1958,Z2774,Z3756⟩,⟨Z1121,Z2218,Z2910,(R (R Z3977 u14 14) u124 124)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4111 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1502,Z2418,Z3259⟩,⟨Z693,Z1831,Z2633,Z3521⟩,⟨Z924,Z2029,Z2797,(R Z3897 u14 14)⟩,⟨(R u7 Z1148 7),(R u37 Z2284 37),(R u121 Z2940 121),(R (R Z3996 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4053,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1194,Z2340,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z398 1),Z4131,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1594,Z2471,Z3324⟩,⟨(R u71 Z740 71),(R u37 Z1883 37),(R u37 Z2712 37),Z3633⟩,⟨Z1041,(R u121 Z2096 121),Z2841,(R (R Z3945 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u66 Z180 66),(R Z4070 u96 96),(R u66 Z180 66),(R u66 Z180 66)⟩,(R (R Z1234 u84 84) u96 96),Z2368,Z3166⟩,⟨⟨(R Z514 u27 27),Z4147,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3388⟩,⟨Z799,(R u37 Z1911 37),Z2760,Z3691⟩,⟨Z1094,(R Z2167 u122 122),Z2890,(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4095,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1469 u157 157),Z2388,Z3225⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4164,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1773,(R Z2591 u122 122),Z3475⟩,⟨Z868,(R u37 (R u7 Z1974 7) 37),Z2780,Z3810⟩,⟨(R Z1126 u94 94),Z2222,(R u57 Z2922 57),(R Z3983 u84 84)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4115,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1521 u14 14) u26 26),Z2432,Z3263⟩,⟨(R Z702 u94 94),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2643,Z3550⟩,⟨(R u91 Z961 91),Z2034,Z2804,(R Z3909 u96 96)⟩,⟨(R u71 Z1165 71),(R u37 Z2291 37),(R u57 Z3000 57),(R Z4002 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4057,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1198,(R Z2351 u14 14),(R u57 Z3123 57)⟩,⟨⟨(R Z410 u137 137),Z4135,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1608,Z2483,Z3351⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),(R u101 Z2732 101),Z3644⟩,⟨Z1051,Z2122,Z2858,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u66 Z284 66),(R Z4074 u96 96),(R u66 Z284 66),(R u66 Z284 66)⟩,(R u92 (R u90 Z1328 90) 92),Z2372,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),Z4151,(R (R (R Z541 u67 67) u73 73) u76 76),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,Z1726,Z2541,Z3420⟩,⟨(R (R Z810 u76 76) u96 96),(R u101 Z1933 101),Z2766,Z3704⟩,⟨(R Z1100 u150 150),(R (R Z2191 u44 44) u171 171),Z2896,(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4103,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1473 u157 157),Z2395,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z647 u69 69) u73 73),Z1799,Z2606,Z3495⟩,⟨(R (R Z889 u2 2) u26 26),(R u101 (R u71 Z2000 71) 101),Z2788,Z3821⟩,⟨(R u7 Z1132 7),Z2260,(R u57 Z2926 57),(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4119,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1555,Z2437,Z3304⟩,⟨(R u7 Z707 7),Z1861,Z2674,Z3599⟩,⟨(R (R Z991 u28 28) u148 148),Z2054,Z2811,Z3921⟩,⟨(R u71 Z1172 71),(R u101 Z2310 101),(R u57 Z3011 57),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4012,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1183,(R u101 Z2320 101),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z366 71),Z4124,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1568,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3316 u96 96) u124 124)⟩,⟨(R u7 Z719 7),Z1870,(R (R Z2697 u84 84) u124 124),Z3608⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u57 Z2067 57),Z2824,(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4062 u124 124),Z141,Z141⟩,Z1205,Z2358,(R u121 Z3138 121)⟩,⟨⟨(R u66 Z484 66),Z4140,(R u66 Z484 66),(R u66 Z484 66)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3373⟩,⟨Z775,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 Z2745 101),Z3663⟩,⟨Z1076,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2875,(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4079,(R u66 Z291 66),(R u66 Z291 66)⟩,Z1447,Z2377,Z3198⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4156,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u66 Z1751 66),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3441⟩,⟨(R u1 Z823 1),(R u101 Z1939 101),Z2771,Z3749⟩,⟨Z1112,Z2209,Z2907,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4108,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1496 u89 89) u94 94),Z2409,Z3253⟩,⟨Z685,Z1819,(R (R Z2618 u52 52) u179 179),Z3505⟩,⟨Z917,Z2026,Z2794,Z3866⟩,⟨(R u7 Z1143 7),Z2276,(R u121 Z2936 121),(R Z3993 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4016,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1189,Z2330,(R u57 Z3106 57)⟩,⟨⟨Z386,Z4128,Z386,Z386⟩,(R u91 Z1590 91),Z2464,Z3321⟩,⟨(R u71 Z733 71),(R u37 Z1876 37),(R u37 Z2703 37),Z3612⟩,⟨Z1030,(R u57 Z2080 57),Z2833,(R (R Z3940 u76 76) u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4067 u96 96),Z161,Z161⟩,(R (R Z1229 u84 84) u96 96),Z2365,(R u121 Z3149 121)⟩,⟨⟨Z494,(R Z4144 u124 124),Z494,Z494⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57),Z3384⟩,⟨(R Z780 u14 14),(R u37 Z1908 37),Z2755,Z3670⟩,⟨Z1089,Z2144,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4089,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1451,Z2383,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z599,Z4161,Z599,Z599⟩,(R u66 Z1757 66),Z2586,Z3449⟩,⟨(R Z833 u145 145),(R u37 (R u7 Z1962 7) 37),Z2776,Z3757⟩,⟨(R Z1123 u94 94),Z2219,(R u57 Z2919 57),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4112,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1504,Z2420,Z3260⟩,⟨Z696,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2639,Z3524⟩,⟨(R Z938 u27 27),Z2030,Z2799,(R Z3899 u84 84)⟩,⟨(R u7 Z1149 7),(R u37 Z2285 37),(R u121 Z2942 121),(R Z3997 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4054,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1195,Z2341,(R u57 Z3116 57)⟩,⟨⟨(R u1 Z401 1),Z4132,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1595,Z2473,Z3325⟩,⟨(R u71 Z742 71),(R u37 Z1885 37),(R u37 Z2716 37),Z3635⟩,⟨(R Z1046 u5 5),(R u121 Z2102 121),Z2843,(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4071 u96 96),Z247,Z247⟩,(R u57 Z1253 57),Z2369,Z3167⟩,⟨⟨(R Z518 u27 27),Z4148,(R Z518 u27 27),(R Z518 u27 27)⟩,Z1712,(R u121 Z2519 121),Z3390⟩,⟨(R (R Z805 u76 76) u96 96),(R u37 Z1912 37),Z2762,Z3694⟩,⟨(R Z1097 u150 150),(R Z2168 u122 122),Z2891,(R (R Z3965 u14 14) u96 96)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4097 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1470 u157 157),Z2389,Z3226⟩,⟨⟨Z628,(R Z4165 u124 124),Z628,Z628⟩,Z1787,(R Z2592 u122 122),Z3488⟩,⟨Z871,(R u101 (R u71 Z1988 71) 101),Z2781,Z3811⟩,⟨(R Z1127 u94 94),Z2250,(R u57 Z2923 57),(R (R Z3984 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4116,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1525 u14 14) u26 26),Z2433,Z3292⟩,⟨(R Z703 u94 94),Z1845,Z2644,Z3555⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2035,Z2806,Z3911⟩,⟨(R u71 Z1167 71),(R Z2299 u173 173),(R u57 Z3001 57),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4058,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1199,(R Z2353 u14 14),(R u57 Z3124 57)⟩,⟨⟨Z440,Z4136,Z440,Z440⟩,Z1609,Z2484,Z3352⟩,⟨Z758,(R u101 Z1892 101),(R u101 Z2734 101),Z3645⟩,⟨Z1058,Z2124,Z2859,(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R u66 Z285 66),(R Z4075 u96 96),(R u66 Z285 66),(R u66 Z285 66)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2373,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z547,Z4152,Z547,Z547⟩,Z1729,Z2547,Z3424⟩,⟨(R u1 Z814 1),(R u101 Z1934 101),Z2767,Z3742⟩,⟨(R Z1101 u150 150),(R (R Z2193 u44 44) u171 171),Z2899,(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4104,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1487,Z2401,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z651 u69 69) u73 73),(R (R Z1813 u67 67) u97 97),Z2607,Z3496⟩,⟨(R u90 (R u66 Z907 66) 90),Z2011,Z2790,Z3823⟩,⟨(R u7 Z1135 7),(R (R Z2272 u76 76) u124 124),(R u57 Z2927 57),(R Z3989 u84 84)⟩⟩,⟨⟨⟨(R Z360 u136 136),Z4120,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1556,Z2439,(R Z3311 u124 124)⟩,⟨(R u7 Z710 7),Z1865,Z2676,Z3601⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2055,Z2813,Z3923⟩,⟨(R u71 Z1174 71),(R u101 Z2311 101),(R u57 Z3013 57),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4013,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1184,(R u101 Z2322 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u71 Z368 71),Z4125,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1569,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3317⟩,⟨(R u7 Z722 7),(R u37 Z1873 37),(R (R Z2698 u84 84) u124 124),Z3609⟩,⟨Z1023,(R u57 Z2070 57),Z2829,Z3935⟩⟩,⟨⟨⟨Z158,Z4063,Z158,Z158⟩,Z1206,Z2359,(R u121 Z3142 121)⟩,⟨⟨(R u90 Z485 90),Z4141,(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R Z1630 u64 64) u160 160),(R u57 Z2493 57),Z3376⟩,⟨Z776,Z1905,Z2748,Z3665⟩,⟨Z1080,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z3956 u76 76)⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4082,(R u66 Z292 66),(R u66 Z292 66)⟩,Z1448,Z2378,(R Z3205 u122 122)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4157,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1752,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3443⟩,⟨(R u1 Z825 1),(R u101 Z1941 101),Z2772,Z3752⟩,⟨Z1114,Z2214,Z2908,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4109,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R Z1498 u89 89) u94 94),Z2411,Z3257⟩,⟨Z687,Z1822,(R (R Z2619 u52 52) u179 179),Z3506⟩,⟨Z918,Z2027,Z2795,Z3868⟩,⟨(R u7 Z1145 7),(R u37 Z2278 37),(R u121 Z2937 121),(R Z3994 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z4050 u96 96),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1191,Z2332,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z389 1),Z4129,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u91 Z1591 91),Z2468,Z3322⟩,⟨(R u71 Z736 71),(R u37 Z1879 37),(R u37 Z2706 37),Z3613⟩,⟨Z1032,Z2086,Z2834,(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z4068 u96 96),(R Z163 u2 2),(R Z163 u2 2)⟩,(R (R Z1230 u84 84) u96 96),Z2366,(R u121 Z3150 121)⟩,⟨⟨Z497,Z4145,Z497,Z497⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2506 57),Z3385⟩,⟨(R Z782 u14 14),(R u37 Z1909 37),Z2757,Z3689⟩,⟨Z1091,(R Z2164 u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R Z3960 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4091,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1462,Z2385,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z618,(R Z4162 u124 124),Z618,Z618⟩,(R u66 Z1758 66),(R Z2588 u122 122),Z3469⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),Z2777,Z3767⟩,⟨(R Z1124 u94 94),Z2220,(R u57 Z2920 57),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4113,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1509,Z2427,Z3261⟩,⟨(R Z699 u94 94),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2641,Z3525⟩,⟨(R Z942 u27 27),Z2031,Z2800,Z3901⟩,⟨(R Z1151 u151 151),(R u37 Z2287 37),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z3998 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4055,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1196,Z2343,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z402 1),Z4133,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u91 Z1597 91),Z2480,Z3327⟩,⟨(R u71 Z745 71),(R u37 (R Z1888 u5 5) 37),(R u37 Z2719 37),Z3639⟩,⟨(R Z1047 u5 5),(R (R Z2112 u73 73) u97 97),Z2855,(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),(R Z4072 u96 96),(R (R (R Z269 u2 2) u5 5) u14 14),(R (R (R Z269 u2 2) u5 5) u14 14)⟩,(R u57 Z1254 57),Z2370,Z3168⟩,⟨⟨(R Z519 u27 27),Z4149,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1723,(R u121 Z2525 121),Z3412⟩,⟨(R (R Z807 u76 76) u96 96),(R u37 Z1913 37),Z2764,Z3696⟩,⟨(R Z1098 u150 150),(R Z2169 u122 122),Z2893,(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4099,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1471 u157 157),Z2392,Z3231⟩,⟨⟨Z635,(R Z4166 u124 124),Z635,Z635⟩,Z1788,(R Z2593 u122 122),Z3489⟩,⟨Z877,(R u101 (R u71 Z1997 71) 101),Z2783,Z3816⟩,⟨(R Z1128 u94 94),Z2251,(R u57 Z2924 57),(R Z3985 u84 84)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4117,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1526 u14 14) u26 26),Z2434,Z3293⟩,⟨(R Z704 u94 94),Z1846,Z2645,Z3557⟩,⟨Z976,Z2049,Z2808,Z3915⟩,⟨(R u71 Z1169 71),(R u101 Z2304 101),(R u57 Z3002 57),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1200,(R Z2354 u14 14),(R u121 Z3132 121)⟩,⟨⟨Z444,(R Z4137 u124 124),Z444,Z444⟩,Z1614,Z2485,Z3353⟩,⟨Z764,(R u101 Z1895 101),(R u101 Z2736 101),Z3647⟩,⟨Z1064,Z2126,Z2862,(R Z3952 u76 76)⟩⟩,⟨⟨⟨Z287,(R (R Z4076 u96 96) u124 124),Z287,Z287⟩,(R u92 (R u91 Z1372 91) 92),Z2374,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z548,Z4153,Z548,Z548⟩,(R Z1734 u2 2),Z2551,Z3425⟩,⟨(R u1 Z817 1),(R u101 Z1936 101),Z2768,Z3743⟩,⟨(R Z1102 u150 150),(R (R Z2194 u44 44) u171 171),Z2900,(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4105,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1493,Z2404,(R (R Z3235 u64 64) u191 191)⟩,⟨Z679,(R (R Z1814 u67 67) u97 97),Z2613,Z3500⟩,⟨(R u90 Z908 90),Z2022,Z2791,Z3824⟩,⟨(R u7 Z1137 7),(R (R Z2273 u76 76) u124 124),(R u57 Z2928 57),(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4121,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1557,Z2444,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u7 Z713 7),Z1866,Z2679,Z3602⟩,⟨(R (R Z993 u52 52) u148 148),Z2056,Z2815,Z3925⟩,⟨(R u71 Z1175 71),(R u101 Z2313 101),(R u121 Z3036 121),Z4009⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449341 ok2449341)
